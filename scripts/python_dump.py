"""Dump Python functions of the controller as terms of the Lean semantics of a Python subset
(`proofs/Python/Sem.lean`), into `proofs/Python/Ast.lean`.

Structure (statements, operators, comparisons, calls, loops, `with`, `try`) is written out as
syntax. A subtree that matches an entry of the leaf tables of `scripts/host_table.py` becomes a
leaf whose meaning is the Lean text of that entry, as in the translation of `scripts/host_ast.py`.
A call of another dumped function stays a call: the callee runs as Python, by its Lean name.

Usage: python scripts/python_dump.py [--write]. Without `--write` the file is compared with the
dump of the current sources, as step 4 of `scripts/check.sh` does.
"""
import ast
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import host_table as T  # noqa: E402
import host_ast as H  # noqa: E402

GENS = {"Endpoint.step": "oem_pilot.Endpoint._step"}


HINTS = {("Core.start", "i"): "Status", ("Endpoint.start", "x", "sample"): "Bytes"}
# Types of Python locals that the Lean text of a leaf does not determine.
LOCAL_TYPES = {("Endpoint.start", "shares"): "List Bytes", ("Endpoint.start", "parts"): "List Bytes",
               ("Endpoint.start", "prefix"): "Bytes", ("Endpoint.start", "share"): "Bytes",
               ("Endpoint.start", "part"): "Bytes", ("Core.status", "options"): "Device",
               ("Core.status", "pending"): "Option Spot", ("Core.status", "width"): "Nat",
               ("Core.status", "starts"): "Nat",
               ("witness", "row"): "SiteRow", ("witness", "low"): "Nat",
               ("witness", "eligible"): "Nat"}
SRC = open(os.path.join(REPO, "proofs", "HostSource.lean"), encoding="utf-8").read()


def ptypes(lean):
    m = re.search(r"^def %s (?:\{[^}]*\} )?(.*?) : M " % re.escape(lean), SRC, re.M)
    out = {}
    if m:
        for xs, t in re.findall(r"\(([\w ]+?) : ((?:[^()]|\([^()]*\))*)\)", m.group(1)):
            for x in xs.split():
                out[x] = t
    return out


def fill(text, names):
    """Substitute holes as str.format does in the translator, braces included."""
    out = text
    for k in names:
        out = out.replace("{%s}" % k, "h_" + k)
    return out.replace("{{", "{").replace("}}", "}")


# Python values the translation has no counterpart for; each is named in the dump.
OPAQUE = {("Controller.authorize", "self._registry"):
          ("(.const (.obj .other))", "self._registry is a configured registry path, not None")}

FIXED_TEXTS = {x[0] for x in T.FIXED}
# Entries that represent a Python value by another one: named in the dump.
REPRESENTATIONS = {'RoundFrames(b"", _r)', "tuple(_x)"}

# Calls to these translated functions are dumped as calls (set by --calls).
# The call tree of `Controller.start`, callees first. A call of one of these is dumped as a call.
TREE = ["wireId", "children", "fromRaw", "Endpoint.kept", "Endpoint.live", "Endpoint.anchored",
        "Endpoint.writeAnchor", "Endpoint.step", "Endpoint.spendStart", "Endpoint.takeMask",
        "Endpoint.nextParent", "Endpoint.start", "Core.side", "Core.transition", "Core.status",
        "Core.start", "identities", "Controller.floor", "witness", "Controller.authorize",
        "Controller.start"]
CALLS_TO = set(TREE)
CALL_TEXT = re.compile(r"\s*\(?\s*([A-Za-z][\w.]*)((?:\s+(?:\{\w+\}|[A-Za-z_]\w*))*)\s*\)?\s*")

PROP_LEAVES = []


def is_prop(text):
    """A Lean text that is a proposition at its top level: a connective or relation outside
    every parenthesis (Bool texts of the table use decide, !, &&, || and ==)."""
    t = text.strip()
    while t.startswith("(") and t.endswith(")"):
        depth, ok = 0, True
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(t) - 1:
                ok = False
                break
        if not ok:
            break
        t = t[1:-1].strip()
    depth, top = 0, []
    for ch in t:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0:
            top.append(ch)
    top = "".join(top)
    return bool(re.search(r"[≠∨∧¬≤≥↔→]| = | < | > ", top))


class Unsupported(Exception):
    pass


def qual(spec):
    mod = os.path.splitext(os.path.basename(spec.path))[0]
    return mod + "." + (spec.cls + "." if spec.cls else "") + spec.name


class Dumper:
    def __init__(self, spec, tree):
        self.spec = spec
        self.tr = H.Translator(spec)
        self.locals = ({"self"} | {a.arg for a in tree.args.args}
                       | {a.arg for a in tree.args.kwonlyargs})
        self.calls = set()
        self.notes = set()
        self.types = ptypes(spec.lean)
        for n in ast.walk(tree):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                self.locals.add(n.id)
            if isinstance(n, ast.arg):
                self.locals.add(n.arg)

    # Leaves --------------------------------------------------------------------------
    def pyname(self, lean):
        inv = {v: k for k, v in T.RENAME.items()}
        x = inv.get(lean, lean)
        return x if x in self.locals else None

    def analyze(self, text, exclude):
        """Python locals read before any binding in the text, and Python locals the text binds."""
        reads, writes, bound = [], [], set()
        ident = r"(?<![\w.'])([A-Za-z_]\w*)(?![\w'?!])(?!\s*:=)"
        for line in [x for x in text.split("\n") if x.strip()]:
            m = re.match(r"\s*let\s+\(?([A-Za-z_]\w*)(?:\s*,\s*([A-Za-z_]\w*))?\)?\s*(?::=|←)\s*(.*)$", line)
            rhs = m.group(3) if m else line
            inner = set(re.findall(r"\b(?:let|fun)\s+\(?([A-Za-z_]\w*)", rhs))
            for x in re.findall(ident, rhs):
                if x in exclude or x in bound or x in inner or x in reads:
                    continue
                if self.pyname(x):
                    reads.append(x)
            if m:
                for x in (m.group(1), m.group(2)):
                    if x and self.pyname(x):
                        bound.add(x)
                        if x not in writes:
                            writes.append(x)
        return reads, writes

    def free(self, text, exclude):
        bound = set(re.findall(r"\b(?:let|fun)\s+\(?([A-Za-z_]\w*)", text))
        return sorted(x for x in set(re.findall(r"(?<![\w.'])([A-Za-z_]\w*)(?![\w'?!])(?!\s*:=)", text))
                      if x in self.locals and x not in exclude and x not in bound)

    def decode(self, p, hole=None):
        t = None
        if hole is not None:
            t = HINTS.get((self.spec.lean, hole[0], ast.unparse(hole[1]))) or HINTS.get((self.spec.lean, hole[0]))
            if t is None and isinstance(hole[1], ast.Name):
                t = self.types.get(hole[1].id) or LOCAL_TYPES.get((self.spec.lean, hole[1].id))
        else:
            t = self.types.get(p) or LOCAL_TYPES.get((self.spec.lean, self.pyname(p) or p))
        return "let %s ← (decM %s : M (%s)); " % (p, p, t) if t else "let %s ← decM %s; " % (p, p)

    def leaf(self, text, holes, kind):
        """A Lean function on values for the Lean text of a table entry."""
        names = list(holes)
        if kind == "p" and len(names) == 1 and text.strip() == "{%s}" % names[0]:
            return "(.leaf (fun vs => match vs with | [v] => pure v | _ => raise) [%s])" % self.ex(holes[names[0]])
        if kind == "p" and not names and text.strip() in self.locals:
            return "(.name %s)" % q(text.strip())
        free, _ = self.analyze(fill(text, names), set("h_" + k for k in names))
        args = [self.ex(holes[k]) for k in names] + ["(.name %s)" % q(self.pyname(x)) for x in free]
        params = ["h_" + k for k in names] + free
        body = fill(text, names)
        pat = "[" + ", ".join(params) + "]"
        dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names) + "".join(
            self.decode(x) for x in free)
        if kind == "p" and is_prop(body):
            # The table writes a proposition (as the translation's `if` does); Python tests a
            # bool, so the leaf yields its decision.
            PROP_LEAVES.append(body)
            run = "pure (enc (decide (%s)))" % body
        elif kind == "p":
            run = "pure (enc (%s))" % body
        else:
            run = "let r ← (%s); pure (enc r)" % body
        fun = "(fun vs => match vs with | %s => do %s%s | _ => raise)" % (pat, dec, run)
        return "(.leaf %s [%s])" % (fun, ", ".join(args))

    def note_unused(self, entry, env, text):
        """An entry whose Lean text does not use a hole of its Python pattern: the leaf has the
        same meaning whatever that subexpression is, which the dump names."""
        if entry[2] == "c":
            return  # a refusal; its message is not modelled, as no exception carries one
        unused = [(k[1], v) for k, v in env.items()
                  if "{%s}" % k[1] not in entry[1] and k[1] != "s" and isinstance(v, ast.AST)
                  and not (isinstance(v, ast.Constant) and isinstance(v.value, str))]
        if unused:
            self.notes.add("`%s` is `%s` whatever %s" % (
                text.split("\n")[0][:60], " ".join(entry[1].split())[:60],
                " and ".join("`%s`" % ast.unparse(v)[:40] for _, v in unused)
                + (" is" if len(unused) == 1 else " are")))

    def rule(self, node, kind):
        entry, env = self.tr.rule(node, kind)
        if not entry:
            return None
        self.note_unused(entry, env, ast.unparse(node))
        holes = {k[1]: v for k, v in env.items() if "{%s}" % k[1] in entry[1]}
        return entry, holes

    # Expressions -----------------------------------------------------------------
    def call_of(self, n, entry, holes):
        """A call of a translated function in PY_CALLS: the call runs as Python, and the method
        table names the callee by its Lean name."""
        lean = self.callee(n)
        if not lean:
            return None
        self.calls.add(lean)
        return "(.call %s [%s])" % (q(lean), ", ".join(self.bind(n, lean)))

    def callee(self, n):
        """The Lean name of the translated function that a call node calls, if it is in
        PY_CALLS: by the table entry of the call, else by the name of the function."""
        if not isinstance(n, ast.Call):
            return None
        r = self.rule(n, "e")
        if r:
            m = CALL_TEXT.fullmatch(r[0][1])
            if m and m.group(1) in CALLS_TO:
                return m.group(1)
        f = n.func
        for sp in T.FUNCTIONS:
            if sp.lean not in CALLS_TO:
                continue
            mod = os.path.splitext(os.path.basename(sp.path))[0]
            if isinstance(f, ast.Name) and f.id == sp.name and not sp.cls and sp.path == self.spec.path:
                return sp.lean
            if (isinstance(f, ast.Attribute) and f.attr == sp.name and isinstance(f.value, ast.Name)
                    and f.value.id == mod and not sp.cls):
                return sp.lean
            if (isinstance(f, ast.Attribute) and f.attr == sp.name and isinstance(f.value, ast.Name)
                    and f.value.id == "self" and sp.cls == self.spec.cls and sp.path == self.spec.path):
                return sp.lean
        return None

    def bind(self, n, lean):
        """The arguments of a call as CPython binds them: the receiver of a method, the
        positional arguments, the keyword arguments in parameter order, and the constant
        defaults. A class method gets its class from the method table; a default that is not
        a constant is left to the method table."""
        sp = next(x for x in T.FUNCTIONS if x.lean == lean)
        tree = ast.parse(open(os.path.join(REPO, sp.path), encoding="utf-8").read())
        scope = tree.body
        if sp.cls:
            scope = next(x for x in scope if isinstance(x, ast.ClassDef) and x.name == sp.cls).body
        fd = next(x for x in scope if isinstance(x, ast.FunctionDef) and x.name == sp.name)
        cm = any(isinstance(d, ast.Name) and d.id == "classmethod" for d in fd.decorator_list)
        names = [a.arg for a in fd.args.args][1 if cm else 0:]
        kwonly = [a.arg for a in fd.args.kwonlyargs]
        dflt = dict(zip([a.arg for a in fd.args.args][len(fd.args.args) - len(fd.args.defaults):],
                        fd.args.defaults))
        dflt.update({a.arg: d for a, d in zip(fd.args.kwonlyargs, fd.args.kw_defaults) if d})
        recv = []
        f = n.func
        if isinstance(f, ast.Attribute) and not cm and not (
                isinstance(f.value, ast.Name) and f.value.id not in self.locals):
            recv = [self.ex(f.value)]
        pos = recv + [self.ex(a) for a in n.args]
        if len(pos) > len(names) or any(isinstance(a, ast.Starred) for a in n.args):
            raise Unsupported("positional arguments beyond the parameters: " + ast.unparse(n))
        bound = dict(zip(names, pos))
        order = names + kwonly
        given = [k.arg for k in n.keywords]
        if (any(k is None or k not in order or k in bound for k in given)
                or given != sorted(given, key=order.index)):
            # CPython evaluates arguments in source order; the call evaluates them in parameter
            # order, so the two must agree.
            raise Unsupported("keyword arguments out of parameter order: " + ast.unparse(n))
        for k in n.keywords:
            bound[k.arg] = self.ex(k.value)
        out = []
        for i, x in enumerate(order):
            if x in bound:
                out.append(bound[x])
            elif x in dflt and isinstance(dflt[x], (ast.Constant, ast.Tuple)) and all(
                    isinstance(c, (ast.Constant, ast.Tuple, ast.Load)) for c in ast.walk(dflt[x])):
                out.append(self.ex(dflt[x]))
            elif x in dflt:
                # The method table binds this default and the ones after it.
                if any(y in bound for y in order[i:]):
                    raise Unsupported("argument after a default that is not a constant: "
                                      + ast.unparse(n))
                break
            else:
                raise Unsupported("missing argument %s of %s" % (x, lean))
        return out

    def compare(self, n):
        ops = {ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge", ast.Eq: "eq",
               ast.NotEq: "ne", ast.Is: "is_", ast.IsNot: "isNot"}
        if any(type(o) not in ops for o in n.ops):
            raise Unsupported(ast.dump(n))
        return "(.cmp %s [%s] [%s])" % (self.ex(n.left), ", ".join("." + ops[type(o)] for o in n.ops),
                                        ", ".join(self.ex(c) for c in n.comparators))

    def is_call(self, n):
        return bool(self.callee(n))

    def ex(self, n):
        # `ep.start(name).routes`: the call runs as Python; RoundFrames(b"", routes) is
        # represented by its routes (table entry RoundFrames(b"", _r)), so the attribute is the
        # value itself, and on None it raises (AttributeError).
        if (isinstance(n, ast.Attribute) and n.attr == "routes" and isinstance(n.value, ast.Call)
                and isinstance(n.value.func, ast.Attribute) and n.value.func.attr == "start"
                and not n.value.keywords and "Endpoint.start" in CALLS_TO):
            self.calls.add("Endpoint.start")
            self.notes.add("`.routes` of the value of `ep.start(name)` is that value, which"
                           " represents RoundFrames(b\"\", routes), and raises on None")
            c = "(.call \"Endpoint.start\" [%s])" % ", ".join(
                self.bind(n.value, "Endpoint.start"))
            return ("(.leaf (fun vs => match vs with | [.none] => raise | [v] => pure v"
                    " | _ => raise) [%s])" % c)
        key = (self.spec.lean, ast.unparse(n))
        if key in OPAQUE:
            self.opaque = getattr(self, "opaque", []) + [OPAQUE[key][1]]
            return OPAQUE[key][0]
        if isinstance(n, ast.Compare) and self.callee(n.left):
            return self.compare(n)
        if isinstance(n, ast.Call) and self.callee(n) and not self.rule(n, "e"):
            return self.call_of(n, None, None)
        # A local variable means its value; a table entry for the same text (written for a
        # Lean context such as truthiness) is not applied to it.
        if isinstance(n, ast.Name) and n.id in self.locals:
            return "(.name %s)" % q(n.id)
        r = self.rule(n, "e")
        if r:
            entry, holes = r
            c = self.call_of(n, entry, holes)
            if c:
                return c
            if entry[0] in FIXED_TEXTS:
                self.notes.add("the profile fact `%s` is `%s`" % (entry[0], entry[1]))
            if entry[0] in REPRESENTATIONS:
                self.notes.add("`%s` is represented by `%s`" % (
                    entry[0], entry[1].replace("{", "").replace("}", "")))
            text = entry[1].replace("{{", "{").replace("}}", "}")
            return self.leaf(text, holes, entry[2])
        if isinstance(n, ast.Name):
            if n.id in T.RENAME and T.RENAME[n.id].isdigit():
                return "(.const (enc (%s : Nat)))" % T.RENAME[n.id]
            if n.id in T.RENAME and n.id not in self.locals:
                return "(.const (enc %s))" % T.RENAME[n.id]
            return "(.name %s)" % q(n.id)
        if isinstance(n, ast.Constant):
            v = n.value
            if v is None:
                return "(.const .none)"
            if v is True or v is False:
                return "(.const (.bool %s))" % str(v).lower()
            if type(v) is int and v >= 0:
                return "(.const (enc (%d : Nat)))" % v
            if type(v) is int:
                return "(.const (.int %d))" % v
            if type(v) is bytes:
                return "(.const (.bytes %s))" % ("[" + ", ".join(str(b) for b in v) + "]")
            if type(v) is str:
                return "(.const (.str %s))" % q(v)
        if isinstance(n, ast.BoolOp):
            k = "and_" if isinstance(n.op, ast.And) else "or_"
            return "(.%s [%s])" % (k, ", ".join(self.ex(v) for v in n.values))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return "(.not_ %s)" % self.ex(n.operand)
        if isinstance(n, ast.Compare):
            return self.compare(n)
        if isinstance(n, ast.BinOp):
            ops = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
            if type(n.op) not in ops:
                raise Unsupported(ast.dump(n))
            return "(.bin .%s %s %s)" % (ops[type(n.op)], self.ex(n.left), self.ex(n.right))
        if isinstance(n, (ast.Tuple, ast.List)):
            k = "tuple" if isinstance(n, ast.Tuple) else "list"
            return "(.%s [%s])" % (k, ", ".join(self.ex(x) for x in n.elts))
        if isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Slice) and n.slice.step is None:
            lo = "(.const .none)" if n.slice.lower is None else self.ex(n.slice.lower)
            hi = "(.const .none)" if n.slice.upper is None else self.ex(n.slice.upper)
            return "(.slice %s %s %s)" % (self.ex(n.value), lo, hi)
        if isinstance(n, (ast.ListComp, ast.GeneratorExp)) and len(n.generators) == 1 and not (
                n.generators[0].ifs or n.generators[0].is_async):
            g = n.generators[0]
            return "(.comp [%s] %s %s)" % (", ".join(q(x) for x in self.names(g.target)),
                                           self.ex(g.iter), self.ex(n.elt))
        if isinstance(n, ast.IfExp):
            return "(.ifexp %s %s %s)" % (self.ex(n.test), self.ex(n.body), self.ex(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(
                n.func.value, ast.Name) and n.func.value.id == "self" and not n.keywords:
            return "(.call %s [%s])" % (q(self.method(n.func.attr)), ", ".join(
                ["(.name \"self\")"] + [self.ex(a) for a in n.args]))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            return "(.call %s [%s])" % (q(self.function(n.func.id)), ", ".join(self.ex(a) for a in n.args))
        raise Unsupported(ast.dump(n)[:200])

    def names(self, t):
        if isinstance(t, ast.Name):
            return [t.id]
        if isinstance(t, ast.Tuple) and all(isinstance(x, ast.Name) for x in t.elts):
            return [x.id for x in t.elts]
        raise Unsupported(ast.dump(t))

    def method(self, name):
        cls, mod = self.spec.cls, os.path.splitext(os.path.basename(self.spec.path))[0]
        return "%s.%s.%s" % (mod, cls, name)

    def function(self, name):
        return "%s.%s" % (os.path.splitext(os.path.basename(self.spec.path))[0], name)

    # Statements ------------------------------------------------------------------
    def block(self, body):
        out = []
        i = 0
        while i < len(body):
            st = body[i]
            if isinstance(st, ast.Expr) and self.callee(st.value):
                # A call of a translated function as a statement: the call runs as Python.
                out += self.stmt(st)
                i += 1
                continue
            hit = None
            for table in self.tr.tables:
                for entry in table:
                    if entry[2] not in "sc":
                        continue
                    pat, env = entry[3], {}
                    if len(body) - i >= len(pat) and H.match(pat, body[i:i + len(pat)], env):
                        hit = (entry, env, len(pat))
                        break
                if hit:
                    break
            if hit:
                entry, env, k = hit
                stmts = body[i:i + k]
                self.note_unused(entry, env, "\n".join(ast.unparse(x) for x in stmts))
                if entry[2] == "c":
                    self.notes.add("`%s` is a refusal that the environment may choose"
                                   % ast.unparse(stmts[0]).split("\n")[0][:60])
                    out.append("(.leafS [] [] (fun _ => do mayRefuse; pure []))")
                elif not entry[1].strip():
                    # The translator drops these statements. The semantics runs those it can;
                    # the others (reads whose values feed only dropped keys) are skipped and named.
                    for st in stmts:
                        try:
                            out += self.stmt(st)
                        except Unsupported:
                            self.skipped = getattr(self, "skipped", []) + [ast.unparse(st).split("\n")[0][:60]]
                elif all(isinstance(st, ast.Assign) and all(isinstance(t, (ast.Name, ast.Tuple))
                         for t in st.targets) and isinstance(st.value, (ast.Constant, ast.Tuple))
                         and all(isinstance(c, ast.Constant) for c in ast.walk(st.value)
                                 if not isinstance(c, (ast.Tuple, ast.Load))) for st in stmts):
                    # Constants assigned to locals: the entry gives their Lean representation
                    # (for example 0 for None); the semantics assigns the Python values.
                    for st in stmts:
                        out += self.stmt(st)
                elif (len(stmts) == 1 and isinstance(stmts[0], ast.Assign)
                      and len(stmts[0].targets) == 1 and isinstance(stmts[0].targets[0], ast.Name)
                      and self.is_call(stmts[0].value)):
                    # `x = <call of a translated function>`: the call runs as Python.
                    out += self.stmt(stmts[0])
                else:
                    out.append(self.stmt_leaf(entry, env, stmts))
                i += k
                if H.ends(stmts):
                    break
                continue
            s = body[i]
            i += 1
            out += self.stmt(s)
            if H.ends([s]):
                break
        return "[" + ",\n  ".join(out) + "]"

    def stmt_leaf(self, entry, env, stmts):
        holes = {k[1]: v for k, v in env.items() if "{%s}" % k[1] in entry[1]}
        names = list(holes)
        text = fill(entry[1], names)
        free, writes = self.analyze(text, set("h_" + k for k in names))
        for st in stmts:
            for n in ast.walk(st):
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                    lean = T.RENAME.get(n.id, n.id)
                    if lean not in writes and not re.search(r"\b%s\b" % re.escape(lean), text):
                        # Assigned in Python, not computed by the leaf: left unset, named.
                        self.unset = getattr(self, "unset", []) + [n.id]
        params = ["h_" + k for k in names] + free
        args = [self.ex(holes[k]) for k in names] + ["(.name %s)" % q(self.pyname(x)) for x in free]
        dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names) + "".join(
            self.decode(x) for x in free)
        lines = [x for x in text.split("\n") if x]
        if H.ends(stmts):
            raise Unsupported("statement leaf that returns")
        body = "; ".join(lines)
        res = "[" + ", ".join("enc %s" % w for w in writes) + "]"
        fun = "(fun vs => match vs with | [%s] => do %s%s; pure %s | _ => raise)" % (
            ", ".join(params), dec, body, res)
        return "(.leafS [%s] [%s] %s)" % (", ".join(args), ", ".join(q(self.pyname(w) or w) for w in writes), fun)

    def stmt(self, s):
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and type(s.value.value) is str:
            return []
        if isinstance(s, ast.Pass):
            return [".pass"]
        if isinstance(s, ast.Raise):
            return [".raise_"]
        if isinstance(s, ast.Return) and isinstance(s.value, ast.Dict) and self.spec.lean in T.RECORDS:
            # A status dict is a record of the listed keys; the other keys are not evaluated
            # (a model assumption, named in the dump).
            maker, fields = T.RECORDS[self.spec.lean]
            # Values are evaluated in dict order; the dict is represented by the tuple of the
            # kept keys in the order of the record. Nothing is decoded, so no key can fail.
            kept = [(k.value, v) for k, v in zip(s.value.keys, s.value.values) if k.value in fields]
            self.dropped = [k.value for k in s.value.keys if k.value not in fields]
            idx = {k: i for i, (k, _) in enumerate(kept)}
            ps = ["f%d" % i for i in range(len(kept))]
            tup = ", ".join(ps[idx[k]] for k in fields)
            fun = "(fun vs => match vs with | [%s] => pure (.tuple [%s]) | _ => raise)" % (
                ", ".join(ps), tup)
            def value(v):
                # A conditional value is dumped as Python's conditional expression: a table
                # entry for the whole of it gives the translation's representation instead
                # (for example a number where Python has None).
                if isinstance(v, ast.IfExp):
                    return "(.ifexp %s %s %s)" % (self.ex(v.test), self.ex(v.body), self.ex(v.orelse))
                return self.ex(v)
            return ["(.ret (.leaf %s [%s]))" % (fun, ", ".join(value(v) for _, v in kept))]
        if isinstance(s, ast.Return):
            return ["(.ret %s)" % ("(.const .none)" if s.value is None else self.ex(s.value))]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Yield):
            return [".yield_"]
        if isinstance(s, ast.Expr):
            return ["(.expr %s)" % self.ex(s.value)]
        if isinstance(s, ast.Assign) and len(s.targets) == 1:
            t = s.targets[0]
            if isinstance(t, ast.Name):
                return ["(.assign [%s] %s)" % (q(t.id), self.ex(s.value))]
            if isinstance(t, ast.Tuple) and len(t.elts) == 1 and isinstance(t.elts[0], ast.Name):
                # `x, = e`: only for a leaf e, whose table text yields the element.
                value = self.ex(s.value)
                if not value.startswith("(.leaf"):
                    raise Unsupported("one-element unpacking of " + ast.unparse(s.value))
                self.notes.add("`%s` is the assignment of the element that the leaf yields"
                               % ast.unparse(s).split("\n")[0][:60])
                return ["(.assign [%s] %s)" % (q(t.elts[0].id), value)]
            if isinstance(t, ast.Tuple) and all(isinstance(x, ast.Name) for x in t.elts):
                return ["(.assign [%s] %s)" % (", ".join(q(x.id) for x in t.elts), self.ex(s.value))]
        if isinstance(s, ast.If):
            return ["(.if_ %s %s %s)" % (self.ex(s.test), self.block(s.body), self.block(s.orelse))]
        if isinstance(s, ast.Try) and not s.orelse and not s.finalbody and len(s.handlers) == 1:
            h = s.handlers[0]
            kind = T.HANDLERS.get(ast.dump(h.type))
            if kind and len(h.body) == 1 and isinstance(h.body[0], ast.Raise) and h.body[0].exc is not None:
                # `except X: raise Y`: an exception stays an exception; the model carries no type.
                return self.block(s.body)[1:-1].split(",\n  ") if s.body else []
            if kind == "all" and isinstance(h.body[-1], ast.Raise) and h.body[-1].exc is None:
                return ["(.cleanup %s %s)" % (self.block(s.body), self.block(h.body[:-1]))]
            raise Unsupported("handler " + ast.dump(h)[:120])
        if isinstance(s, ast.For) and not s.orelse:
            return ["(.for_ [%s] %s %s)" % (", ".join(q(x) for x in self.names(s.target)), self.ex(s.iter),
                                            self.block(s.body))]
        if isinstance(s, ast.With) and len(s.items) > 1:
            return self.stmt(ast.With([s.items[0]], [ast.With(s.items[1:], s.body)]))
        if isinstance(s, ast.With) and len(s.items) == 1 and isinstance(s.items[0].optional_vars, ast.Name):
            # The connection object of `as` has no meaning of its own: the leaves that use it
            # carry their meaning without it. It is bound to an opaque object.
            name = s.items[0].optional_vars.id
            inner = ast.With([ast.withitem(s.items[0].context_expr, None)], s.body)
            self.notes.add("`%s` is bound to the placeholder `.obj .other`" % name)
            return ["(.assign [%s] (.const (.obj .other)))" % q(name)] + self.stmt(inner)
        if isinstance(s, ast.With) and len(s.items) == 1 and s.items[0].optional_vars is None:
            r = self.rule(s.items[0].context_expr, "w")
            if not r:
                raise Unsupported("with " + ast.dump(s.items[0].context_expr)[:120])
            entry, holes = r
            text = entry[1]
            if text.split()[0] in GENS:
                return ["(.withGen %s [%s] %s)" % (q(GENS[text.split()[0]]),
                        ", ".join(self.ex(holes[k]) for k in holes), self.block(s.body))]
            names = list(holes)
            text = fill(text, names)
            dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names)
            wrap = "(fun vs m => match vs with | [%s] => do %s%s m | _ => raise)" % (
                ", ".join("h_" + k for k in names), dec, text)
            return ["(.withLeaf [%s] %s %s)" % (", ".join(self.ex(holes[k]) for k in names), wrap,
                                                 self.block(s.body))]
        raise Unsupported(ast.dump(s)[:200])


def q(s):
    return '"%s"' % s.replace("\\", "\\\\").replace('"', '\\"')


def source(spec):
    tree = ast.parse(open(os.path.join(REPO, spec.path), encoding="utf-8").read())
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef) and node.name == spec.cls or spec.cls is None and node is tree:
            for f in node.body:
                if isinstance(f, ast.FunctionDef) and f.name == spec.name:
                    return f
    raise KeyError(spec.name)


def compiled():
    """Compile the leaf tables once: `host_ast.compiled` rewrites them in place, and
    `check_rules.py` runs the translator's own check first."""
    if len(T.PURE[0]) == 3:
        H.compiled()


def dump():
    compiled()
    out = ["import Python.Rows", "set_option autoImplicit false", "",
           "/-! Generated by `scripts/python_dump.py` from the Python sources: do not edit. -/", "",
           "namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host", "namespace Py", ""]
    specs = {s.lean: s for s in T.FUNCTIONS}
    for name in TREE:
        spec = specs[name]
        f = source(spec)
        d = Dumper(spec, f)
        params = [a.arg for a in f.args.args]
        kwonly = [a.arg for a in f.args.kwonlyargs]
        body = d.block(f.body)
        ident = name.replace(".", "_") + "Ast"
        note = ""
        if kwonly:
            note += " Keyword-only parameters: %s." % ", ".join(kwonly)
        if f.decorator_list:
            note += " Decorators, not part of this body: %s." % ", ".join(
                ast.unparse(x) for x in f.decorator_list)
        if PROP_LEAVES:
            note += " Leaves whose table text is a proposition yield its decision: %s." % "; ".join(
                "`%s`" % x for x in PROP_LEAVES)
            del PROP_LEAVES[:]
        if d.notes:
            note += " Notes: %s." % "; ".join(sorted(d.notes))
        if getattr(d, "opaque", None):
            note += " Model facts: %s." % "; ".join(sorted(set(d.opaque)))
        if getattr(d, "unset", None):
            note += " Assigned but not computed (read only by dropped keys): %s." % ", ".join(d.unset)
        if getattr(d, "skipped", None):
            note += " Skipped as in the translation: %s." % "; ".join(d.skipped)
        if getattr(d, "dropped", None):
            note += (" The returned dict is the tuple of its listed keys; not evaluated: %s."
                     % ", ".join(d.dropped))
        crypto = "C" if re.search(r"\bC\b", body) else "_C"
        out.append("/-- %s, as CPython parses it. Parameters: %s.%s -/" % (
            qual(spec), ", ".join(params), note))
        out.append("def %s (%s : Crypto) : List Stmt :=\n  %s\n" % (ident, crypto, body))
    out.append("end Py\nend Retry.Renewal.Onward.Lifetime.Transition.Stream.Host\n")
    return "\n".join(out)


def regressions():
    """Calls that CPython binds against the signature of `Endpoint.start(self, name,
    random_bytes=...)`: the special case `ep.start(...).routes` must bind them as every other
    call does, and refuse the two that CPython refuses."""
    spec = next(x for x in T.FUNCTIONS if x.lean == "Core.start")
    d = Dumper(spec, source(spec))
    for form, accepted in (("ep.start(name).routes", True), ("ep.start().routes", False),
                           ("ep.start(name, name, name).routes", False)):
        try:
            d.ex(ast.parse(form, mode="eval").body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("argument binding of %s: %s, expected %s" % (
                form, "accepted" if got else "refused", "accepted" if accepted else "refused"))


def verify(root, write=False):
    compiled()
    regressions()
    path = os.path.join(root, "proofs", "Python", "Ast.lean")
    text = dump()
    if write:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    with open(path, encoding="utf-8") as f:
        if f.read().replace("\r\n", "\n") != text:
            raise SystemExit("proofs/Python/Ast.lean differs from the dump of the Python sources")
    print("Python dump matches the sources:", len(TREE), "functions")


if __name__ == "__main__":
    verify(REPO, sys.argv[1:] == ["--write"])
