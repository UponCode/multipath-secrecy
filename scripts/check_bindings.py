"""Runtime checks of the call boundary. No stores or live key material."""
import ast
import importlib
import inspect
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

import host_table

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "pilot"))
import controller
import core
import oem_pilot
import site_ledger


class Bindings(unittest.TestCase):
    def test_runtime_signatures(self):
        modules = {}
        self.assertEqual(len(host_table.FUNCTIONS), 81)
        for s in host_table.FUNCTIONS:
            with self.subTest(target=s.lean):
                if s.path not in modules:
                    text = (ROOT / s.path).read_text(encoding="utf8")
                    modules[s.path] = (ast.parse(text), importlib.import_module(Path(s.path).stem))
                tree, owner = modules[s.path]
                self.assertEqual(Path(owner.__file__).resolve(), (ROOT / s.path).resolve())
                if s.cls:
                    tree, = (n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == s.cls)
                    owner = getattr(owner, s.cls)
                fn, = (n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == s.name)
                target = inspect.getattr_static(owner, s.name)
                if isinstance(target, (staticmethod, classmethod)):
                    target = target.__func__
                if isinstance(target, property):
                    target = target.fget
                target = inspect.unwrap(target)
                sig = inspect.signature(target, follow_wrapped=False)
                params = fn.args.args + fn.args.kwonlyargs
                self.assertEqual(list(sig.parameters), [a.arg for a in params])
                self.assertEqual(target.__code__.co_argcount, len(fn.args.args))
                self.assertEqual(target.__code__.co_kwonlyargcount, len(fn.args.kwonlyargs))
                values = [object() for _ in params]
                split = len(fn.args.args)
                call = sig.bind(*values[:split], **dict(zip(list(sig.parameters)[split:], values[split:])))
                self.assertEqual(list(call.arguments.values()), values)

    def test_guard_order(self):
        for mode in ("ok", "body", "publish"):
            events = []
            result = object()
            req = SimpleNamespace(serial=17)

            def publish(serial):
                events.append(serial)
                if mode == "publish":
                    raise RuntimeError(mode)

            @controller._guard
            def operation(owner, request, obj):
                events.append(obj)
                if mode == "body":
                    raise RuntimeError(mode)
                return result

            owner = SimpleNamespace(_publish=publish)
            if mode == "ok":
                self.assertIs(operation(owner, req, 5), result)
            else:
                with self.assertRaisesRegex(RuntimeError, mode):
                    operation(owner, req, 5)
            self.assertEqual(events, [5] if mode == "body" else [5, 17])

    def test_context_exit(self):
        for exceptional in (False, True):
            events = []
            endpoint = object.__new__(oem_pilot.Endpoint)
            endpoint.pending = SimpleNamespace(clear=lambda: events.append("clear"))
            endpoint.db = SimpleNamespace(close=lambda: events.append("close"))
            handle = object.__new__(core.Core)
            handle._ep = endpoint
            caught = False
            try:
                with handle as active:
                    self.assertIs(active, handle)
                    events.append("body")
                    if exceptional:
                        raise LookupError
            except LookupError:
                caught = True
            self.assertEqual(caught, exceptional)
            self.assertEqual(events, ["body", "clear", "close"])

    def test_absent_witness(self):
        self.assertIsNone(site_ledger.witness(None, None, 0, 0, ()))


if __name__ == "__main__":
    unittest.main()
