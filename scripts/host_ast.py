"""Translate the registered controller, the stores and the site ledger to Lean.

Control flow is translated structurally. Leaves (one SQL text, one file operation,
one byte comparison) go through the explicit table in host_table.py. Syntax without
a rule is an error. A validation listed as CHECK only raises. It becomes a step
that may refuse, so no meaning is assumed for its condition.
"""
import ast
import hashlib
from collections import namedtuple
import itertools
import textwrap

import host_table as T


class Unsupported(ValueError):
    pass


def expr(text):
    return ast.parse(text, mode="eval").body


def stmts(text):
    return ast.parse(textwrap.dedent(text)).body


def match(p, n, env):
    """Structural comparison. Names _a, _b, ... in the pattern are holes."""
    if isinstance(p, ast.Name) and len(p.id) == 2 and p.id[0] == "_":
        if p.id in env:
            return ast.dump(env[p.id]) == ast.dump(n)
        env[p.id] = n
        return isinstance(n, ast.expr)
    if type(p) is not type(n):
        return False
    if isinstance(p, ast.AST):
        return all(match(getattr(p, f, None), getattr(n, f, None), env)
                   for f in p._fields if f not in ("ctx", "kind", "type_comment"))
    if isinstance(p, list):
        return len(p) == len(n) and all(match(a, b, env) for a, b in zip(p, n))
    return p == n


# How a return is written: value takes a Python result, done an already wrapped one.
Ret = namedtuple("Ret", "value done")


OPS = {ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥", ast.Eq: "=", ast.NotEq: "≠"}
ARITH = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}


def ends(body):
    """Every path through the block leaves the function."""
    if not body:
        return False
    s = body[-1]
    if isinstance(s, (ast.Return, ast.Raise)):
        return True
    if isinstance(s, ast.If):
        return ends(s.body) and ends(s.orelse)
    if isinstance(s, ast.With):
        return ends(s.body)
    if isinstance(s, ast.Try):
        # A handler that falls through continues after the `try`, so the `try` leaves the
        # function only if its body and every handler do (or its `finally` does).
        if s.finalbody and ends(s.finalbody):
            return True
        return ends(s.body) and all(ends(h.body) for h in s.handlers)
    return False


def returns(body):
    return any(isinstance(x, ast.Return) for s in body for x in ast.walk(s)
               if not isinstance(s, ast.FunctionDef))


def written(body):
    """Local names assigned in the block, in order."""
    out = []
    for s in body:
        for x in ast.walk(s):
            if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store) and x.id not in out:
                out.append(x.id)
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and (
                    x.func.attr in ("append", "extend")) and isinstance(x.func.value, ast.Name):
                if x.func.value.id not in out:
                    out.append(x.func.value.id)
    return out


def used(body):
    return {x.id for s in body for x in ast.walk(s) if isinstance(x, ast.Name)}


def indent(lines, n=2):
    return [" " * n + x for x in lines]


class Translator:
    def __init__(self, spec):
        self.spec = spec
        self.tables = [T.LOCAL.get(spec.lean, [])] + [T.TABLES[k] for k in spec.tables]
        self.count = itertools.count(1)
        self.options = set(spec.options)

    def fresh(self):
        return "t%d" % next(self.count)

    # Expressions ----------------------------------------------------------------
    def rule(self, node, kind):
        for table in self.tables:
            for entry in table:
                if entry[2] != kind and not (kind == "e" and entry[2] in "pm"):
                    continue
                env = {}
                if match(entry[3], node, env):
                    return entry, env
        return None, None

    def ex(self, n):
        """Return (lines to run first, Lean text)."""
        entry, env = self.rule(n, "e")
        if entry:
            pre, vals = [], {}
            for k, v in env.items():
                if "{%s}" % k[1] in entry[1]:
                    p, t = self.ex(v)
                    pre += p
                    vals[k[1]] = t
            text = entry[1].format(**vals)
            if entry[2] == "p":
                return pre, "(%s)" % text if " " in text else text
            x = self.fresh()
            return pre + ["let %s ← %s" % (x, text)], x
        if isinstance(n, ast.Name):
            return [], T.RENAME.get(n.id, n.id)
        if isinstance(n, ast.Constant):
            if n.value is True or n.value is False:
                return [], str(n.value).lower()
            if type(n.value) is int and n.value >= 0:
                return [], str(n.value)
            if n.value is None:
                return [], "none"
            if n.value == b"":
                return [], "([] : Bytes)"
        if isinstance(n, ast.BoolOp):
            word = " && " if isinstance(n.op, ast.And) else " || "
            neutral = "true" if isinstance(n.op, ast.And) else "false"
            pre, text = [], neutral
            for v in n.values:
                if not pre and text != neutral and text in ("true", "false"):
                    break
                p, t = self.ex(v)
                if t == neutral and not p:
                    continue
                if text == neutral:
                    pre, text = pre + p, t
                    continue
                if p:
                    x = self.fresh()
                    run = ["do"] + indent(p + ["pure %s" % t], 4)
                    stop = "pure false" if isinstance(n.op, ast.And) else "pure true"
                    if isinstance(n.op, ast.And):
                        pre = pre + ["let %s ← (if %s then" % (x, text)] + indent(run) + [
                            "  else %s)" % stop]
                    else:
                        pre = pre + ["let %s ← (if %s then %s else" % (x, text, stop)] + indent(run)
                        pre[-1] += ")"
                    text = x
                else:
                    text = "(%s%s%s)" % (text, word, t)
            return pre, text
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            p, t = self.ex(n.operand)
            return p, {"true": "false", "false": "true"}.get(t, "(!%s)" % t)
        if isinstance(n, ast.Compare):
            pre, left = self.ex(n.left)
            parts = []
            for op, right in zip(n.ops, n.comparators):
                if type(op) not in OPS:
                    raise Unsupported(ast.dump(n))
                p, t = self.ex(right)
                pre += p
                parts.append("decide (%s %s %s)" % (left, OPS[type(op)], t))
                left = t
            return pre, parts[0] and ("(%s)" % " && ".join(parts))
        if isinstance(n, ast.BinOp) and type(n.op) in ARITH:
            p, a = self.ex(n.left)
            q, b = self.ex(n.right)
            return p + q, "(%s %s %s)" % (a, ARITH[type(n.op)], b)
        if isinstance(n, (ast.Tuple, ast.List)):
            pre, parts = [], []
            for x in n.elts:
                p, t = self.ex(x)
                pre += p
                parts.append(t)
            # An empty or one-element tuple is only used as a sequence.
            as_list = isinstance(n, ast.List) or len(n.elts) < 2
            return pre, ("[%s]" if as_list else "(%s)") % ", ".join(parts)
        if isinstance(n, ast.IfExp):
            q, c = self.ex(n.test)
            p1, a = self.ex(n.body)
            p2, b = self.ex(n.orelse)
            if p1 or p2:
                x = self.fresh()
                return q + ["let %s ← (if %s then do" % (x, c)] + indent(p1 + ["pure %s" % a], 4) + [
                    "  else do"] + indent(p2 + ["pure %s)" % b], 4), x
            return q, "(if %s then %s else %s)" % (c, a, b)
        if isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Slice):
            p, v = self.ex(n.value)
            lo = ([], "0") if n.slice.lower is None else self.ex(n.slice.lower)
            if n.slice.upper is None:
                return p + lo[0], "(List.drop %s %s)" % (lo[1], v)
            hi = self.ex(n.slice.upper)
            return p + lo[0] + hi[0], "(slice %s %s %s)" % (v, lo[1], hi[1])
        if isinstance(n, (ast.ListComp, ast.GeneratorExp)) and len(n.generators) == 1 and (
                not n.generators[0].ifs):
            g = n.generators[0]
            p, xs = self.ex(g.iter)
            q, body = self.ex(n.elt)
            var = self.target(g.target)
            if not q:
                return p, "(List.map (fun %s => %s) %s)" % (var, body, xs)
            x = self.fresh()
            return p + ["let %s ← mapEach (fun %s => do" % (x, var)] + indent(
                q + ["pure %s) %s" % (body, xs)], 4), x
        if isinstance(n, ast.Dict) and self.spec.lean in T.RECORDS:
            maker, fields = T.RECORDS[self.spec.lean]
            pre, parts = [], []
            for k, v in zip(n.keys, n.values):
                if k.value in fields:
                    if isinstance(v, ast.Name):
                        p, t = [], v.id
                    else:
                        p, t = self.ex(v)
                    pre += p
                    parts.append("%s := %s" % (fields[k.value], t))
            if len(parts) != len(fields):
                raise Unsupported("record fields")
            return pre, "{ %s : %s }" % (", ".join(parts), maker)
        raise Unsupported(ast.dump(n))

    def target(self, t):
        if isinstance(t, ast.Name):
            return T.RENAME.get(t.id, t.id)
        if isinstance(t, ast.Tuple):
            xs = [self.target(x) for x in t.elts]
            return xs[0] if len(xs) == 1 else "(%s)" % ", ".join(xs)
        raise Unsupported(ast.dump(t))

    def constant(self, test):
        try:
            pre, text = self.ex(test)
        except Unsupported:
            return None
        return text if not pre and text in ("true", "false") else None

    def fold(self, body):
        """Drop branches that the fixed profile decides and code after a final statement."""
        out = []
        for s in body:
            if isinstance(s, ast.If):
                c = self.constant(s.test)
                if c:
                    out += self.fold(s.body if c == "true" else s.orelse)
                else:
                    out.append(ast.If(s.test, self.fold(s.body), self.fold(s.orelse)))
            elif isinstance(s, ast.With):
                out.append(ast.With(s.items, self.fold(s.body)))
            elif isinstance(s, ast.Try):
                out.append(ast.Try(self.fold(s.body), [
                    ast.ExceptHandler(h.type, h.name, self.fold(h.body)) for h in s.handlers],
                    s.orelse, s.finalbody))
            elif isinstance(s, ast.Return) and isinstance(s.value, ast.Dict) and (
                    self.spec.lean in T.RECORDS):
                keep = T.RECORDS[self.spec.lean][1]
                pairs = [(k, v) for k, v in zip(s.value.keys, s.value.values) if k.value in keep]
                out.append(ast.Return(ast.Dict([k for k, _ in pairs], [v for _, v in pairs])))
            else:
                out.append(s)
            if ends(out[-1:]):
                break
        return out

    # Statements -----------------------------------------------------------------
    def pack(self, names):
        names = [T.RENAME.get(x, x) for x in names]
        return "()" if not names else names[0] if len(names) == 1 else "(%s)" % ", ".join(names)

    def option_test(self, test):
        """(name, rest, positive) for `x is None [or rest]` and `x is not None`."""
        first, rest = test, None
        if self.rule(test, "e")[0]:
            return None
        if isinstance(test, ast.BoolOp) and isinstance(test.op, ast.Or):
            first = test.values[0]
            rest = test.values[1] if len(test.values) == 2 else ast.BoolOp(ast.Or(), test.values[1:])
        if isinstance(first, ast.Compare) and len(first.ops) == 1 and isinstance(first.left, ast.Name) and (
                isinstance(first.comparators[0], ast.Constant) and first.comparators[0].value is None):
            if isinstance(first.ops[0], ast.Is):
                return first.left.id, rest, False
            if isinstance(first.ops[0], ast.IsNot) and rest is None:
                return first.left.id, None, True
        if isinstance(first, ast.UnaryOp) and isinstance(first.op, ast.Not) and (
                isinstance(first.operand, ast.Name) and first.operand.id in self.options):
            return first.operand.id, rest, False
        if isinstance(test, ast.Name) and test.id in self.options:
            return test.id, None, True
        return None

    def block(self, body, ret, fall, live):
        """Translate statements. `ret` renders a return, `fall` ends a block that
        falls through, `live` are the names read later."""
        if not body:
            return [fall]
        s, rest = body[0], body[1:]
        go = lambda xs: self.block(xs, ret, fall, live)
        for table in self.tables:
            for entry in table:
                if entry[2] not in "sc":
                    continue
                pattern = entry[3]
                env = {}
                if len(body) >= len(pattern) and match(pattern, body[:len(pattern)], env):
                    pre, vals = [], {}
                    for k, v in env.items():
                        if "{%s}" % k[1] in entry[1]:
                            p, t = self.ex(v)
                            pre += p
                            vals[k[1]] = t
                    if entry[2] == "c":
                        return ["mayRefuse"] + go(body[len(pattern):])
                    lines = [x for x in entry[1].format(**vals).split("\n") if x]
                    if ends(pattern):
                        return pre + lines
                    return pre + lines + go(body[len(pattern):])
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and type(s.value.value) is str:
            return go(rest)
        if isinstance(s, ast.Pass):
            return go(rest)
        if isinstance(s, ast.Raise):
            return ["raise"]
        if isinstance(s, ast.Return):
            nothing = "none" if self.spec.lean in T.WRAP else "()"
            p, t = ([], nothing) if s.value is None else self.ex(s.value)
            if p and ret.value(t) == "pure %s" % t and p[-1].startswith("let %s ← " % t):
                return p[:-1] + [p[-1][len("let %s ← " % t):]]
            return p + [ret.value(t)]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Yield):
            return ["let out ← body"] + go(rest)
        if isinstance(s, ast.Expr):
            p, t = self.ex(s.value)
            if p and p[-1].startswith("let %s ← " % t):
                p[-1] = "let _ ← " + p[-1][len("let %s ← " % t):]
                return p + go(rest)
            raise Unsupported("value without effect: " + ast.dump(s))
        if isinstance(s, ast.Assign):
            p, t = self.ex(s.value)
            out = list(p)
            for target in s.targets:
                if isinstance(target, ast.Attribute):
                    entry, env = self.rule(target, "a")
                    if not entry:
                        raise Unsupported("assignment to " + ast.dump(target))
                    q, r = self.ex(env["_s"]) if "_s" in env else ([], "")
                    out += q + [entry[1].format(s=r, v=t)]
                    continue
                if p and p[-1].startswith("let %s ← " % t) and len(s.targets) == 1:
                    out[-1] = "let %s ← %s" % (self.target(target), p[-1][len("let %s ← " % t):])
                else:
                    out.append("let %s := %s" % (self.target(target), t))
            return out + go(rest)
        if isinstance(s, ast.AugAssign) and isinstance(s.op, ast.Sub):
            p, t = self.ex(s.value)
            x = self.target(s.target)
            return p + ["let %s := %s - %s" % (x, x, t)] + go(rest)
        if isinstance(s, ast.If):
            opt = self.option_test(s.test)
            if opt:
                name, other, positive = opt
                name = T.RENAME.get(name, name)
                if positive:
                    if not ends(s.body) or s.orelse:
                        raise Unsupported("optional value falls through")
                    return (["match %s with" % name, "| some %s => do" % name] + indent(go(s.body))
                            + ["| none => do"] + indent(go(rest)))
                if not ends(s.body) or s.orelse:
                    raise Unsupported("optional value falls through")
                bad = go(s.body)
                if other is None:
                    good = go(rest)
                else:
                    good = self.block([ast.If(other, s.body, [])] + rest, ret, fall, live)
                return (["match %s with" % name, "| none => do"] + indent(bad)
                        + ["| some %s => do" % name] + indent(good))
            p, c = self.ex(s.test)
            if c in ("true", "false") and not p:
                return go(list(s.body if c == "true" else s.orelse) + rest)
            if ends(s.body):
                return (p + ["if %s then do" % c] + indent(go(s.body)) + ["else do"]
                        + indent(go(list(s.orelse) + rest)))
            if s.orelse and ends(s.orelse):
                return (p + ["if %s then do" % c] + indent(go(list(s.body) + rest)) + ["else do"]
                        + indent(go(s.orelse)))
            if returns(s.body) or returns(s.orelse):
                return (p + ["if %s then do" % c] + indent(go(list(s.body) + rest)) + ["else do"]
                        + indent(go(list(s.orelse) + rest)))
            after = used(rest) | live
            names = [x for x in written(s.body + s.orelse) if x in after]
            tail = "pure %s" % self.pack(names)
            return (p + ["let %s ← (if %s then do" % (self.pack(names), c)]
                    + indent(self.block(s.body, ret, tail, after), 4) + ["  else do"]
                    + indent(self.block(s.orelse, ret, tail, after), 4)[:-1]
                    + [indent(self.block(s.orelse, ret, tail, after), 4)[-1] + ")"] + go(rest))
        if isinstance(s, ast.With):
            if len(s.items) > 1:
                inner = ast.With([s.items[1]] if len(s.items) == 2 else s.items[1:], s.body)
                s = ast.With([s.items[0]], [inner])
            item = s.items[0]
            entry, env = self.rule(item.context_expr, "w")
            if not entry:
                raise Unsupported("context manager " + ast.dump(item.context_expr))
            pre, vals = [], {}
            for k, v in env.items():
                if "{%s}" % k[1] in entry[1]:
                    p, t = self.ex(v)
                    pre += p
                    vals[k[1]] = t
            if item.optional_vars is not None:
                vals["as"] = self.target(item.optional_vars)
            opening = entry[1].format(**vals)
            return self.scope(pre, opening, s.body, rest, ret, fall, live)
        if isinstance(s, ast.For):
            if s.orelse or returns(s.body):
                raise Unsupported("loop form")
            p, xs = self.ex(s.iter)
            after = used(rest) | live
            names = [x for x in written(s.body) if x in after]
            names = [x for x in names if x not in written([ast.Assign([s.target], s.iter)])]
            state = self.pack(names)
            if state == "()":
                state = "(_ : Unit)"
            return (p + ["let %s ← each (fun %s %s => do" % (
                        self.pack(names) if names else "_", state, self.target(s.target))]
                    + indent(self.block(s.body, ret, "pure %s" % self.pack(names),
                                        set(names) | used(s.body)), 4)
                    + ["  ) %s %s" % (self.pack(names), xs)] + go(rest))
        if isinstance(s, ast.Try):
            if s.orelse and not all(isinstance(x, ast.Expr) and self.rule(x.value, "f")[0]
                                    for x in s.orelse):
                raise Unsupported("try else")
            if s.finalbody:
                # Only the closing of a private connection is accepted here.
                if not all(self.rule(x.value, "f")[0] for x in s.finalbody if isinstance(x, ast.Expr)):
                    raise Unsupported("finally")
                if s.handlers:
                    raise Unsupported("finally with handlers")
                return go(list(s.body) + rest)
            h, = s.handlers
            kind = T.HANDLERS.get(ast.dump(h.type)) if h.type is not None else None
            if kind is None:
                raise Unsupported("handler " + (ast.dump(h.type) if h.type is not None else "bare"))
            if len(h.body) == 1 and isinstance(h.body[0], ast.Raise) and h.body[0].exc is not None:
                return go(list(s.body) + rest)       # Another exception type. Still an exception.
            if kind == "all" and isinstance(h.body[-1], ast.Raise) and h.body[-1].exc is None:
                handler = self.block(h.body[:-1], ret, "pure ()", set())
                return self.scope([], "cleanup", s.body, rest, ret, fall, live, handler)
            if kind == "ordinary" and len(h.body) == 1 and isinstance(h.body[0], ast.Assign):
                name = self.target(h.body[0].targets[0])
                if returns(s.body):
                    raise Unsupported("return inside a recorded failure")
                inner = self.block(s.body, ret, "pure ()", set())
                # The local starts as None. Here true means that an exception was recorded.
                return (["let %s ← (do" % name] + indent(["let done ← attempt (do"]
                        + indent(inner) + ["  )", "pure (!done))"], 4) + go(rest))
            raise Unsupported("handler body")
        raise Unsupported(ast.dump(s))

    def scope(self, pre, opening, body, rest, ret, fall, live, handler=None):
        close = [")"] if handler is None else [") (do"] + indent(handler) + [")"]
        if ends(body):
            return pre + ["%s (do" % opening] + indent(self.block(body, ret, fall, live)) + close
        after = used(rest) | live
        names = [x for x in written(body) if x in after]
        if any(isinstance(x, ast.Yield) for s in body for x in ast.walk(s)):
            names.append("out")
        if not returns(body):
            inner = self.block(body, ret, "pure %s" % self.pack(names), after)
            if not rest and fall == "pure %s" % self.pack(names):
                return pre + ["%s (do" % opening] + indent(inner) + close
            return (pre + ["let %s ← %s (do" % (self.pack(names) if names else "_", opening)]
                    + indent(inner, 4) + indent(close) + self.block(rest, ret, fall, live))
        if not rest:
            return pre + ["%s (do" % opening] + indent(self.block(body, ret, fall, live)) + close
        x = self.fresh()
        early = lambda line: "pure (Sum.inl %s)" % line[len("pure "):]
        inside = Ret(lambda v: early(T.wrapped(self.spec.lean, v)), lambda v: early("pure " + v))
        inner = self.block(body, inside, "pure (Sum.inr %s)" % self.pack(names), after)
        return (pre + ["let %s ← %s (do" % (x, opening)] + indent(inner, 4) + indent(close)
                + ["match %s with" % x, "| .inl v => %s" % ret.done("v"),
                   "| .inr %s => do" % (self.pack(names) if names else "_")]
                + indent(self.block(rest, ret, fall, live)))


def harmless(body):
    """A CHECK must be `if condition: raise`, with only reads in the condition."""
    for s in body:
        if not (isinstance(s, ast.If) and not s.orelse and len(s.body) == 1
                and isinstance(s.body[0], ast.Raise)):
            raise ValueError("a check must only raise: " + ast.dump(s))
        for x in ast.walk(s.test):
            if isinstance(x, (ast.NamedExpr, ast.Await, ast.Yield, ast.Lambda)):
                raise ValueError("a check may not act")
            if isinstance(x, ast.Call):
                f = x.func.id if isinstance(x.func, ast.Name) else x.func.attr
                if f not in T.READS:
                    raise ValueError("a check calls " + f)


def compiled():
    for name, table in itertools.chain(T.TABLES.items(), T.LOCAL.items()):
        for i, (src, lean, kind) in enumerate(table):
            table[i] = (src, lean, kind, stmts(src) if kind in "sc" else expr(src.strip()))
            if kind == "c":
                harmless(table[i][3])
    T.HANDLERS = {ast.dump(expr(k)): v for k, v in T.HANDLERS.items()}


def function(tree, spec):
    scope = tree.body
    if spec.cls:
        c, = (x for x in scope if isinstance(x, ast.ClassDef) and x.name == spec.cls)
        scope = c.body
    f, = (x for x in scope if isinstance(x, ast.FunctionDef) and x.name == spec.name)
    return f


def signature(f):
    """Parameters, defaults and decorators are part of the checked interface."""
    blank = ast.parse("def x(): pass").body[0]
    return ast.dump(f.args) + "|" + "|".join(ast.dump(d) for d in f.decorator_list)


def text_of(source, node):
    """Source lines of a definition with its decorators, for the locked list."""
    first = min([node.lineno] + [d.lineno for d in node.decorator_list])
    lines = source.replace("\r\n", "\n").split("\n")[first-1:node.end_lineno]
    return "\n".join(x.rstrip() for x in lines)


def definitions(root):
    out = {}
    for path in T.SOURCES:
        source = (root / path).read_bytes().decode("utf8")
        for n in ast.parse(source).body:
            if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
                out[path, n.name] = text_of(source, n)
            if isinstance(n, ast.ClassDef):
                for m in n.body:
                    if isinstance(m, ast.FunctionDef):
                        out[path, n.name + "." + m.name] = text_of(source, m)
    return out


def canon(n):
    """A syntax tree as text, the same on every version of Python that parses it alike (the format
    of `ast.dump` is not): fields that are absent or empty, contexts and the kinds of string
    literals are left out."""
    if isinstance(n, ast.AST):
        if type(n).__name__ == "Index":  # Python 3.8
            return canon(n.value)
        return "%s(%s)" % (type(n).__name__, ",".join(
            "%s=%s" % (f, canon(v)) for f, v in ast.iter_fields(n)
            if v is not None and v != [] and f not in ("ctx", "kind", "type_comment")))
    if isinstance(n, list):
        return "[%s]" % ",".join(map(canon, n))
    return repr(n)


def skeleton(source):
    """A module without the bodies of its functions and without docstrings, as `canon` writes it: the imports, the constants and other statements of the module, the classes with their
    bases, decorators, fields and method names, and the signatures and decorators of all functions
    defined at module or class level. Of a function body only the `global` statements stay."""
    module = ast.parse(source)

    def strip(body):
        first = body[0] if body else None
        if (isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant)
                and isinstance(first.value.value, str)):
            body = body[1:]
        for n in body:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                n.body = [g for g in ast.walk(n) if isinstance(g, ast.Global)]
            elif isinstance(n, ast.ClassDef):
                n.body = strip(n.body)
        return body
    module.body = strip(module.body)
    return canon(module)


def skeletons(root):
    """What a name in a translated or dumped body stands for depends on the text outside the
    bodies: an import, a base class, an overriding method, a field, a constant. The hash of the
    skeleton of every source is compared with `host_table.SKELETONS`."""
    for path in T.SOURCES:
        digest = hashlib.sha256(
            skeleton((root / path).read_bytes().decode("utf8")).encode("utf8")).hexdigest()
        if T.SKELETONS.get(path) != digest:
            raise ValueError("%s: a statement outside the function bodies changed; review what the "
                             "names in the translated bodies stand for, then set its hash in "
                             "host_table.SKELETONS to %s" % (path, digest))


def covered(root, trees):
    """Every project function that a translated method calls must be translated as well,
    or be in LOCKED with an unchanged text, or be in UNUSED with a reason."""
    known = definitions(root)
    for key, (digest, _) in T.LOCKED.items():
        if key not in known or hashlib.sha256(known[key].encode("utf8")).hexdigest() != digest:
            raise ValueError("%s %s: the locked text changed, review its Lean meaning" % key)
    short = lambda name: name.split(".")[-1]
    fine = {s.name for s in T.FUNCTIONS} | {short(n) for _, n in T.LOCKED} | set(T.UNUSED)
    project = {short(n) for (_, n), text in known.items() if not text.lstrip().startswith("class ")
               and "\nclass " not in text.split("def ")[0]}
    for s in T.FUNCTIONS:
        for x in ast.walk(function(trees[s.path], s)):
            if isinstance(x, ast.Call):
                f = x.func
                name = f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else ""
                if name in project and name not in fine:
                    raise ValueError("%s calls %s, which has no checked meaning" % (s.lean, name))


def emit(root):
    compiled()
    trees, out, missing = {}, [], []
    for spec in T.FUNCTIONS:
        if spec.path not in trees:
            trees[spec.path] = ast.parse((root / spec.path).read_bytes())
        f = function(trees[spec.path], spec)
        want = ast.parse("%s\ndef x(%s): pass" % ("\n".join(spec.decorators), spec.python)).body[0]
        if signature(f) != signature(want):
            raise ValueError("%s: the Python interface changed" % spec.lean)
        tr = Translator(spec)
        try:
            ret = Ret(lambda v: T.wrapped(spec.lean, v), lambda v: "pure " + v)
            fall = T.TAIL.get(spec.lean, "out" if spec.manager else
                              "none" if spec.lean in T.WRAP else "()")
            lines = tr.block(tr.fold(f.body), ret, "pure %s" % fall, set())
        except Unsupported as e:
            missing.append("%s: %s" % (spec.lean, e))
            continue
        out.append("/-- %s%s.%s -/" % (spec.path[6:-3], "." + spec.cls if spec.cls else "", spec.name))
        out.append("def %s %s : M %s := do" % (spec.lean, spec.params, spec.result))
        if "@_guard" in spec.decorators:
            lines = ["Controller.guard req (do"] + indent(lines) + [")"]
        out += indent(lines) + [""]
        if T.AFTER.get(spec.lean):
            out += [T.AFTER[spec.lean], ""]
    skeletons(root)
    covered(root, trees)
    if missing:
        raise SystemExit("\n".join(missing))
    return "\n".join(out)


HEAD = """import HostStore

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Generated by scripts/host_ast.py from the Python sources named above each
definition. Do not edit. The build translates the sources again and compares.
-/

"""


def verify(root, write):
    path = root / "proofs/HostSource.lean"
    text = HEAD + emit(root) + "\nend Retry.Renewal.Onward.Lifetime.Transition.Stream.Host\n"
    if write:
        path.write_bytes(text.encode("utf8"))
    elif path.read_bytes().replace(b"\r\n", b"\n") != text.encode("utf8"):
        raise ValueError("the translated Python methods differ from HostSource.lean")
    print("%d Python methods match HostSource.lean" % len(T.FUNCTIONS))
