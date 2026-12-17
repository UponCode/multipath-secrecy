"""Reify the exact statement sequence in the registered release method.

Primitive calls have contracts. No attempt is made to parse their internals
here. Unsupported statements, argument changes and new branches are errors.
"""
import ast
import textwrap


def tree(source):
    return ast.dump(ast.parse(textwrap.dedent(source)).body[0])


STEPS = {
    tree("self._authorize(req)"): ".authorize",
    tree("self._select(names)"): ".select",
    tree("issued = self._a.issue_local(len(names))"): ".issue",
    tree('if not self._matches(issued, names): self._fail("unexpected issue, retire pair")'):
        ".checkSender",
    tree("fetched = self._b.fetch_local(issued.request)"): ".fetch",
    tree('if not self._matches(fetched, names): self._fail("unmatched issue, retire pair")'):
        ".checkReceiver",
    tree('if not self._agree(issued, fetched): self._fail("unmatched issue, retire pair")'):
        ".agree",
    tree("self._publish(req.serial, names)"): ".publish",
    tree("return issued"): ".give",
}


def extract(source):
    module = ast.parse(source)
    cls, = (x for x in module.body if isinstance(x, ast.ClassDef) and x.name == "Controller")
    f, = (x for x in cls.body if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef))
          and x.name == "release")
    template = ast.parse("def release(self, req, names): pass").body[0]
    body = f.body
    f.body = template.body
    if ast.dump(f) != ast.dump(template):
        raise ValueError("unexpected release interface")
    if isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and (
            type(body[0].value.value) is str):
        body = body[1:]
    try:
        return [STEPS[ast.dump(statement)] for statement in body]
    except KeyError:
        raise ValueError("unsupported statement in release") from None


def verify(root):
    ops = extract((root / "pilot/controller.py").read_bytes())
    lean = (root / "proofs/StreamReturn.lean").read_text(encoding="utf8")
    before, section = lean.split("-- Parsed release\n")
    body, after = section.split("-- End parsed release\n")
    expected = "def program : List Op :=\n  [" + ", ".join(ops) + "]\n"
    if not before or not after or body != expected:
        raise ValueError("release control flow differs from Lean")
    print("Controller.release matches the parsed Lean program (%d operations)" % len(ops))
