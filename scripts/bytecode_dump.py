"""The raw trees and the captured code objects of the listed functions as Lean definitions.

  bytecode_dump.py                   fail unless proofs/PyBC/Gen holds what would be written now
  bytecode_dump.py --write [names]   write trees, code objects, certificates, theorems, and the constants of the modules

Every AST node class and every field is handled by name; anything else raises Refuse. The code
objects are the ones that the running interpreter made when it imported the modules, and the trees
are parsed from the same files, those of this copy of the project. CPython 3.13.14 is required.
The kernel checks the generated theorems when the project is built.

The function `guarded`, which `_guard` of pilot/controller.py returns, is captured without a tree: it
takes `*args` and `**kwargs`, which the trees do not have. The run of its code object is the subject of
proofs/BCRun/Guard.lean.
"""
import ast, builtins, contextlib, dis, hashlib, importlib, inspect, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
GEN = ROOT / 'proofs/PyBC/Gen'
JOBS = 8
sys.dont_write_bytecode = True


class Refuse(Exception):
    pass


def need(b, why):
    if not b:
        raise Refuse(why)


def number(b):
    return int.from_bytes(b'\x01' + b, 'big')


def text(s):
    if all(' ' <= c <= '~' for c in s):
        return 'n!"%s"' % s.replace('\\', '\\\\').replace('"', '\\"')
    return '(%d : Nat)' % number(s.encode('utf-8'))


def const(v, ids=None):
    if v is None:
        return '.none'
    if type(v) is bool:
        return '(.bool %s)' % str(v).lower()
    if type(v) is int:
        need(v >= 0, 'negative literal')
        return '(.int %d)' % v
    if type(v) is str:
        return '(.str %s)' % text(v)
    if type(v) is bytes:
        return '(.bytes %d)' % number(v)
    if type(v) is tuple:
        return '(.tuple %s)' % chain([const(x, ids) for x in v])
    if inspect.iscode(v) and ids is not None:
        return '(.code %d)' % ids[v]
    raise Refuse('constant ' + type(v).__name__)


def chain(xs):
    out = '.nil'
    for x in reversed(xs):
        out = '(.cons %s %s)' % (x, out)
    return out


BIN = dict(Add='add', BitAnd='and', FloorDiv='floordiv', LShift='lshift', MatMult='matmul',
           Mult='mult', Mod='mod', BitOr='or', Pow='pow', RShift='rshift', Sub='sub', Div='div',
           BitXor='xor')
CMP = dict(Lt='lt', LtE='le', Eq='eq', NotEq='ne', Gt='gt', GtE='ge', Is='is', IsNot='isNot',
           In='isIn', NotIn='notIn')


class Scope:
    """One function scope: numbers its nested functions and emits their parts as definitions."""

    def __init__(self, name, out):
        self.name, self.out, self.nested = name, out, []

    def fields(self, n, *names):
        need(set(n._fields) == set(names), 'fields of ' + type(n).__name__)
        return [getattr(n, k) for k in names]

    def opt(self, n, ctx=ast.Load):
        return '.absent' if n is None else self.expr(n, ctx)

    def exprs(self, ns, ctx=ast.Load, star=False):
        return chain([self.expr(n, ctx, star) for n in ns])

    def expr(self, n, ctx=ast.Load, star=False):
        t = type(n)
        if 'ctx' in t._fields:
            need(type(n.ctx) is ctx, 'context of ' + t.__name__)
        else:
            need(ctx is ast.Load, 'store to ' + t.__name__)
        f = getattr(self, 'e_' + t.__name__, None)
        need(f is not None, 'expression ' + t.__name__)
        need(t is not ast.Starred or star, 'starred')
        return '(%s)' % f(n, ctx)

    def e_Constant(self, n, _):
        v, _kind = self.fields(n, 'value', 'kind')
        return '.const ' + const(v)

    def e_Name(self, n, _):
        x, _c = self.fields(n, 'id', 'ctx')
        return '.name ' + text(x)

    def e_Attribute(self, n, _):
        v, a, _c = self.fields(n, 'value', 'attr', 'ctx')
        return '.attr %s %s' % (self.expr(v), text(a))

    def e_Subscript(self, n, _):
        v, s, _c = self.fields(n, 'value', 'slice', 'ctx')
        if type(s) is ast.Slice:
            lo, hi, step = self.fields(s, 'lower', 'upper', 'step')
            need(step is None, 'slice with a step')
            return '.subscript %s (.slice %s %s)' % (self.expr(v), self.opt(lo), self.opt(hi))
        return '.subscript %s %s' % (self.expr(v), self.expr(s))

    def e_BinOp(self, n, _):
        a, o, b = self.fields(n, 'left', 'op', 'right')
        return '.binop .%s %s %s' % (BIN[type(o).__name__], self.expr(a), self.expr(b))

    def e_UnaryOp(self, n, _):
        o, a = self.fields(n, 'op', 'operand')
        need(type(o) is ast.Not, 'operator ' + type(o).__name__)
        return '.not ' + self.expr(a)

    def e_BoolOp(self, n, _):
        o, vs = self.fields(n, 'op', 'values')
        return '.boolop %s %s' % (str(type(o) is ast.Or).lower(), self.exprs(vs))

    def e_Compare(self, n, _):
        a, ops, cs = self.fields(n, 'left', 'ops', 'comparators')
        ops = ', '.join('.' + CMP[type(o).__name__] for o in ops)
        return '.compare %s [%s] %s' % (self.expr(a), ops, self.exprs(cs))

    def e_Call(self, n, _):
        f, args, kws = self.fields(n, 'func', 'args', 'keywords')
        need(all(k.arg is not None for k in kws), 'double starred argument')
        return '.call %s %s [%s] %s' % (
            self.expr(f), self.exprs(args, star=True), ', '.join(text(k.arg) for k in kws),
            self.exprs([k.value for k in kws]))

    def e_IfExp(self, n, _):
        c, a, b = self.fields(n, 'test', 'body', 'orelse')
        return '.ifExp %s %s %s' % (self.expr(c), self.expr(a), self.expr(b))

    def e_Tuple(self, n, ctx):
        es, _c = self.fields(n, 'elts', 'ctx')
        return '.tuple ' + self.exprs(es, ctx, True)

    def e_List(self, n, ctx):
        es, _c = self.fields(n, 'elts', 'ctx')
        need(ctx is ast.Load, 'list as target')
        return '.list ' + self.exprs(es, ctx, True)

    def e_Set(self, n, _):
        es, = self.fields(n, 'elts')
        return '.set ' + self.exprs(es, star=True)

    def e_Dict(self, n, _):
        ks, vs = self.fields(n, 'keys', 'values')
        need(all(k is not None for k in ks), 'double star in a dictionary')
        return '.dict ' + self.exprs([x for kv in zip(ks, vs) for x in kv])

    def e_Starred(self, n, ctx):
        v, _c = self.fields(n, 'value', 'ctx')
        return '.starred ' + self.expr(v, ctx)

    def e_JoinedStr(self, n, _):
        vs, = self.fields(n, 'values')
        return '.joined ' + self.exprs(vs)

    def e_FormattedValue(self, n, _):
        v, conv, spec = self.fields(n, 'value', 'conversion', 'format_spec')
        need(conv == -1, 'conversion')
        return '.formatted %s %s' % (self.expr(v), self.opt(spec))

    def gens(self, gs):
        out = '.nil'
        for g in reversed(gs):
            t, it, ifs, asy = self.fields(g, 'target', 'iter', 'ifs', 'is_async')
            need(not asy, 'async')
            out = '(.cons %s %s %s %s)' % (self.expr(t, ast.Store), self.expr(it),
                                          self.exprs(ifs), out)
        return out

    def e_ListComp(self, n, _):
        elt, gs = self.fields(n, 'elt', 'generators')
        return '.comp .list %s %s' % (self.expr(elt), self.gens(gs))

    def e_SetComp(self, n, _):
        elt, gs = self.fields(n, 'elt', 'generators')
        return '.comp .set %s %s' % (self.expr(elt), self.gens(gs))

    def e_GeneratorExp(self, n, _):
        # the outermost iterable belongs to the enclosing scope, but the tree is kept whole
        elt, gs = self.fields(n, 'elt', 'generators')
        i = len(self.nested)
        name = '%s_%d' % (self.name, i)
        self.nested.append((n, name, None))
        inner = Scope(name, self.out)
        # nested functions in the first iterable are numbered by the enclosing scope
        need(not any(isinstance(x, (ast.GeneratorExp, ast.Lambda)) for g in gs
                     for x in ast.walk(g.iter)) and
             not any(isinstance(x, (ast.GeneratorExp, ast.Lambda)) for x in ast.walk(elt)),
             'function nested in a generator expression')
        self.out.append('def %s_elt : Expr :=\n  %s' % (name, inner.expr(elt)))
        self.out.append('def %s_gens : Gens :=\n  %s' % (name, inner.gens(gs)))
        self.out.append('def %s_src : Src := .genexp %s_elt %s_gens' % (name, name, name))
        return '.genexp %d %s_elt %s_gens' % (i, name, name)

    def e_Yield(self, n, _):
        v, = self.fields(n, 'value')
        return '.yield ' + self.opt(v)

    def stmts(self, ns, ind):
        out = '.nil'
        for n in reversed(ns):
            f = getattr(self, 's_' + type(n).__name__, None)
            need(f is not None, 'statement ' + type(n).__name__)
        parts = [getattr(self, 's_' + type(n).__name__)(n, ind + 1) for n in ns]
        for p in reversed(parts):
            out = '(.cons (%s)\n%s%s)' % (p, ' ' * ind, out)
        return out

    def s_Expr(self, n, _):
        v, = self.fields(n, 'value')
        return '.expr ' + self.expr(v)

    def s_Assign(self, n, _):
        ts, v, tc = self.fields(n, 'targets', 'value', 'type_comment')
        return '.assign %s %s' % (self.exprs(ts, ast.Store), self.expr(v))

    def s_AugAssign(self, n, _):
        t, o, v = self.fields(n, 'target', 'op', 'value')
        return '.aug %s .%s %s' % (self.expr(t, ast.Store), BIN[type(o).__name__], self.expr(v))

    def s_If(self, n, i):
        c, a, b = self.fields(n, 'test', 'body', 'orelse')
        return '.ite %s\n%s%s\n%s%s' % (self.expr(c), ' ' * i, self.stmts(a, i), ' ' * i,
                                        self.stmts(b, i))

    def s_For(self, n, i):
        t, it, b, e, tc = self.fields(n, 'target', 'iter', 'body', 'orelse', 'type_comment')
        need(not e, 'for with else')
        return '.forIn %s %s\n%s%s' % (self.expr(t, ast.Store), self.expr(it), ' ' * i,
                                       self.stmts(b, i))

    def s_With(self, n, i):
        items, b, tc = self.fields(n, 'items', 'body', 'type_comment')
        out = '.nil'
        for it in reversed(items):
            c, v = self.fields(it, 'context_expr', 'optional_vars')
            out = '(.cons %s %s %s)' % (self.expr(c), self.opt(v, ast.Store), out)
        return '.with_ %s\n%s%s' % (out, ' ' * i, self.stmts(b, i))

    def s_Try(self, n, i):
        b, hs, e, fin = self.fields(n, 'body', 'handlers', 'orelse', 'finalbody')
        body = self.stmts(b, i)
        hh = []
        for h in hs:
            t, x, hb = self.fields(h, 'type', 'name', 'body')
            hh.append((self.opt(t), 'none' if x is None else '(some %s)' % text(x),
                       self.stmts(hb, i)))
        out = '.nil'
        for t, x, hb in reversed(hh):
            out = '(.cons %s %s\n%s%s %s)' % (t, x, ' ' * i, hb, out)
        return '.try_ %s\n%s%s\n%s%s\n%s%s' % (body, ' ' * i, out, ' ' * i, self.stmts(e, i),
                                               ' ' * i, self.stmts(fin, i))

    def s_Raise(self, n, _):
        e, c = self.fields(n, 'exc', 'cause')
        return '.raise %s %s' % (self.opt(e), self.opt(c))

    def s_Return(self, n, _):
        v, = self.fields(n, 'value')
        return '.ret ' + self.opt(v)

    def s_Pass(self, n, _):
        return '.pass'

    def s_FunctionDef(self, n, i):
        need(not n.decorator_list and n.returns is None and not n.type_params, 'nested def')
        ps = params(n)
        need(not n.args.kwonlyargs and all(a.annotation is None for a in n.args.args),
             'parameters of a nested def')
        ds = self.exprs(n.args.defaults)
        k = len(self.nested)
        name = '%s_%d' % (self.name, k)
        self.nested.append((n, name, n.name))
        inner = Scope(name, self.out)
        body = inner.stmts(n.body, 2)
        need(not inner.nested, 'function nested twice')
        self.out.append('def %s_body : Stmts :=\n  %s' % (name, body))
        self.out.append('def %s_src : Src := .fn [%s] %s_body' % (
            name, ', '.join(map(text, ps)), name))
        return '.def_ %d %s [%s] %s %s_body' % (k, text(n.name), ', '.join(map(text, ps)), ds,
                                                name)


def params(n):
    a = n.args
    need(set(a._fields) == {'posonlyargs', 'args', 'vararg', 'kwonlyargs', 'kw_defaults', 'kwarg',
                            'defaults'}, 'arguments')
    need(not a.posonlyargs and a.vararg is None and a.kwarg is None, 'star parameters')
    return [x.arg for x in a.args + a.kwonlyargs]


def exits(*_):
    pass


def code(name, c, ids, out, stars=False):
    """A code object as raw numbers. With `stars` the function takes `*args` and `**kwargs`; the frame has them
    in the two slots after the other parameters."""
    need(c.co_flags & 0x0c == (0x0c if stars else 0), 'star parameters')
    need(len(c.co_code) % 2 == 0, 'odd code')
    ns = len(set(c.co_varnames) | set(c.co_cellvars)) + len(c.co_freevars)
    slots = [c._varname_from_oparg(i) for i in range(ns)]
    need(slots[ns - len(c.co_freevars):] == list(c.co_freevars) and
         tuple(slots[:len(c.co_varnames)]) == c.co_varnames, 'slots')
    out.append('''def %s_code : Code where
  units := 0x%x
  size := %d
  etab := 0x%x
  etabLen := %d
  consts := [%s]
  names := [%s]
  slots := [%s]
  nfree := %d
  nargs := %d''' % (name, int.from_bytes(c.co_code, 'little'), len(c.co_code) // 2,
                    int.from_bytes(c.co_exceptiontable, 'little'), len(c.co_exceptiontable),
                    ', '.join(const(k, ids) for k in c.co_consts),
                    ', '.join(map(text, c.co_names)), ', '.join(map(text, slots)),
                    len(c.co_freevars), c.co_argcount + c.co_kwonlyargcount + 2 * stars))


def match_nested(c, scope):
    """Which nested code object belongs to which nested function: by source position."""
    ids, objs = {}, {}
    for i in dis.get_instructions(c, adaptive=False):
        if inspect.iscode(i.argval):
            need(i.argval not in ids, 'code object loaded twice')
            hits = [k for k, (n, _, nm) in enumerate(scope.nested)
                    if (nm is None and i.argval.co_name == '<genexpr>' and
                        (n.lineno, n.end_lineno, n.col_offset, n.end_col_offset) == tuple(i.positions))
                    or (nm is not None and nm == i.argval.co_name)]
            need(len(hits) == 1, 'nested code object')
            ids[i.argval], objs[hits[0]] = hits[0], i.argval
    need(set(objs) == set(range(len(scope.nested))), 'nested functions')
    return ids, objs


def function(name, node, c):
    """All definitions for one function and its nested ones: [(definition name, outer or None)],
    text. `guarded` has no tree: only its code object is written."""
    out = []
    if name == 'guarded':
        code(name, c, {}, out, stars=True)
        return [(name, None, c)], '\n\n'.join(out)
    s = Scope(name, out)
    body = s.stmts(node.body, 2)
    out.append('def %s_body : Stmts :=\n  %s' % (name, body))
    out.append('def %s_src : Src := .fn [%s] %s_body' % (
        name, ', '.join(map(text, params(node))), name))
    ids, objs = match_nested(c, s)
    code(name, c, ids, out)
    names = [(name, None, c)]
    for k in range(len(s.nested)):
        need(not any(inspect.iscode(x) for x in objs[k].co_consts), 'nested twice')
        code(s.nested[k][1], objs[k], {}, out)
        names.append((s.nested[k][1], name, objs[k]))
    return names, '\n\n'.join(out)


def imports(tree):
    """Names bound by import statements at module level (the compiler looks at exactly these)."""
    out = []

    def go(ns):
        for n in ns:
            if isinstance(n, (ast.Import, ast.ImportFrom)):
                out.extend(a.asname or a.name.split('.')[0] for a in n.names)
            elif not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                for f in ('body', 'orelse', 'finalbody', 'handlers'):
                    go(getattr(n, f, []) or [])
    go(tree.body)
    return sorted(set(out))


def raw_function(ob):
    ob = getattr(ob, '__func__', ob)
    ob = getattr(ob, 'fget', ob)
    return inspect.unwrap(ob)


def listed():
    """(Lean name, AST node, function object) for every listed function."""
    sys.path[:0] = [p for p in (str(ROOT / 'pilot'), str(ROOT / 'scripts')) if p not in sys.path]
    import host_table
    trees = {}
    for s in host_table.FUNCTIONS:
        m = importlib.import_module(Path(s.path).stem)
        need(Path(m.__file__).resolve() == (ROOT / s.path).resolve(), 'module file')
        ob = raw_function(inspect.getattr_static(getattr(m, s.cls) if s.cls else m, s.name))
        t = trees.setdefault(s.path, ast.parse((ROOT / s.path).read_bytes()))
        body = t.body if not s.cls else next(
            n for n in t.body if isinstance(n, ast.ClassDef) and n.name == s.cls).body
        fs = [n for n in body if isinstance(n, ast.FunctionDef) and n.name == s.name]
        need(len(fs) == 1 and fs[0].lineno in (ob.__code__.co_firstlineno,
             ob.__code__.co_firstlineno + len(fs[0].decorator_list)), 'function node')
        identity_tests(ob.__code__, ob)
        yield s.lean.replace('.', '_'), fs[0], ob, s, imports(t)
    s = host_table.fn('pilot/controller.py', None, 'guarded', 'guarded', '', '', '', '')
    outer = next(n for n in trees[s.path].body if isinstance(n, ast.FunctionDef) and n.name == '_guard')
    inner, = (n for n in outer.body if isinstance(n, ast.FunctionDef))
    ob = vars(sys.modules['controller'].Controller)['start']
    need(inner.name == ob.__code__.co_name == 'guarded', 'the function that `_guard` returns')
    identity_tests(ob.__code__, ob)
    yield 'guarded', inner, ob, s, imports(trees[s.path])


def check_interpreter():
    need(sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 14),
         'the code objects belong to CPython 3.13.14')


def sources():
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
            for p in ('pilot/oem_pilot.py', 'pilot/core.py', 'pilot/controller.py',
                      'pilot/site_ledger.py', 'scripts/host_table.py')}


def around(parent, imp):
    imps = '[%s]' % ', '.join(map(text, imp))
    return '⟨[], %s⟩' % imps if parent is None else '⟨(%s_src.scope ⟨[], []⟩).all, %s⟩' % (parent, imps)


def lean(path, env, out=None):
    r = subprocess.run(['lean', '-DwarningAsError=true'] + (['-o', str(out)] if out else []) + [str(path)],
                       cwd=ROOT, env=env, capture_output=True, text=True, encoding='utf8')
    return r.returncode, r.stdout + r.stderr


def generate(x, tmp, env):
    """The text of one generated file. The certificate is searched by scripts/BytecodeCert.lean and
    is not trusted: the theorem holds only if the kernel accepts it."""
    name, node, ob, s, imp = x
    names, txt = function(name, node, ob.__code__)
    if name == 'guarded':
        return name, '\n\n'.join([
            '/- Generated by scripts/bytecode_dump.py from the code object of the function `guarded`, which `_guard` of\n'
            '   pilot/controller.py returns, in CPython %s. Do not edit. -/\nimport PyBC.Main' % sys.version.split()[0],
            'set_option autoImplicit false', 'namespace PyBC.Gen', txt, 'end PyBC.Gen\n'])
    head = ('/- Generated by scripts/bytecode_dump.py from %s, function %s, and from its code object in\n'
            '   CPython %s. Do not edit. -/\n' % (
                s.path, (s.cls + '.' if s.cls else '') + s.name, sys.version.split()[0]))
    trial = tmp / (name + '.lean')
    lines = ['import BytecodeCert', 'set_option maxRecDepth 100000', 'namespace PyBC.Gen',
             'open PyBC.Cert', txt]
    for nm, parent, c in names:
        lines.append('#eval report "%s" %s_src %s %s_code' % (nm, nm, around(parent, imp), nm))
    trial.write_text('\n\n'.join(lines), encoding='utf8')
    _, out = lean(trial, env)
    segs = dict(re.findall(r'^SEGS (\S+) (\[.*\])$', out, re.M))
    missing = [nm for nm, _, _ in names if nm not in segs]
    need(not missing, 'no certificate for %s: %s' % (missing, out[:300]))
    lines = [head + 'import PyBC.Main', 'set_option autoImplicit false',
             'set_option maxRecDepth 100000', 'namespace PyBC.Gen', txt]
    for nm, parent, c in names:
        lines.append('def %s_around : Around := %s' % (nm, around(parent, imp)))
        lines.append('def %s_segs : List Seg := [%s]' % (nm, ', '.join(
            '⟨%s⟩' % t for t in re.findall(r'\[(\d+, \d+, \d+, \d+)\]', segs[nm]))))
        lines.append('theorem %s_same : SameRuns %s_src %s_around %s_code :=\n'
                     '  check_sound (segs := %s_segs) (by decide +kernel)' % ((nm,) * 5))
    lines.append('end PyBC.Gen\n')
    return name, '\n\n'.join(lines)


def table(fs):
    """The table of the captured functions: names, parameters, defaults, decorators."""
    owner = {}
    for name, node, ob, s, imp in fs:
        for x in sorted(global_names(ob.__code__)):
            if x in ob.__globals__:
                need(owner.setdefault(x, ob.__globals__[x]) is ob.__globals__[x],
                     'the global name %s denotes two objects' % x)
    out = ['/- Generated by scripts/bytecode_dump.py from the function objects of CPython %s.\n'
           '   Do not edit. -/' % sys.version.split()[0]]
    out += ['import PyBC.Gen.%s' % f[0] for f in fs]
    out += ['set_option autoImplicit false', 'namespace PyBC.Gen', '']
    out += ['/-- The captured functions. -/', 'inductive Fn where']
    out += ['  | %s' % f[0] for f in fs]
    out += ['deriving DecidableEq, Repr', '',
            '/-- A default value: a constant, or the object that a global expression names. -/',
            'inductive Dflt where', '  | const (c : Const)', '  | glob (x : Name)', '',
            '/-- What the name of a function denotes. `guard`: the function `guarded` with this function in its closure cell.\n'
            '`star`: the function `guarded` itself, whose last two parameters are `*args` and `**kwargs`; no name denotes it\n'
            'alone. `classmethod` passes the class first. -/',
            'inductive Deco where', '  | plain | guard | star | manager | classmethod | staticmethod | init', '',
            '/-- What the function object says besides its code: the parameters, how many of them are\n'
            'positional, the defaults, the decorator, and the nested code objects by number. -/',
            'structure Meta where', '  code : Code', '  params : List Name', '  npos : Nat',
            '  defaults : List (Name × Dflt)', '  deco : Deco', '  nested : List Code', '']
    out += ['def Fn.info : Fn → Meta']
    for name, node, ob, s, imp in fs:
        c = ob.__code__
        ps = c.co_varnames[:c.co_argcount + c.co_kwonlyargcount]
        ds = dict(zip(ps[c.co_argcount - len(ob.__defaults__ or ()):c.co_argcount], ob.__defaults__ or ()))
        ds.update(ob.__kwdefaults__ or {})
        k = len([x for x in c.co_consts if inspect.iscode(x)])
        out.append('  | .%s => ⟨%s_code, [%s], %d, [%s], .%s, [%s]⟩' % (
            name, name, ', '.join(map(text, ps)), c.co_argcount,
            ', '.join('(%s, %s)' % (text(p), default(ds[p], ob)) for p in ps if p in ds),
            decorator(name, node, ob, s), ', '.join('%s_%d_code' % (name, i) for i in range(k))))
    out += ['', '/-- Number of a function in the list, only for reports. -/',
            'def Fn.all : List (Fn × String) := [',
            ',\n'.join('  (.%s, "%s")' % (f[0], f[0]) for f in fs) + ']', '', 'end PyBC.Gen', '']
    return 'Table', '\n'.join(out)


def values(fs):
    """The constants of the running modules that the captured code reads."""
    P = sys.modules['oem_pilot']

    def held(v):
        if isinstance(v, P.Profile):
            return '.pilot6' if v is P.PILOT_6 else '.profile'
        need(type(v) in (bool, int, str, bytes), 'a constant of the type %s' % type(v))
        return '.const ' + const(v)

    found, attrs = {'PILOT_1': P.PILOT_1}, set()
    for name, node, ob, s, imp in fs:
        found.update((x, ob.__globals__[x]) for x in global_names(ob.__code__) if x in ob.__globals__)
        attrs |= attribute_names(ob.__code__)
    plain = {x: v for x, v in found.items() if not (
        inspect.isfunction(v) or inspect.isclass(v) or inspect.ismodule(v))}
    dicts = {x: v for x, v in plain.items() if type(v) is dict}
    own = {x: getattr(P.PILOT_6, x) for x in attrs if hasattr(P.PILOT_6, x)}
    own = {x: v for x, v in own.items() if not inspect.ismethod(v)}

    def rows(d, f=held, keep=False):
        return '[' + ',\n   '.join('(%s, %s)' % (text(x), f(d[x])) for x in (d if keep else sorted(d))) + ']'
    out = ['/- Generated by scripts/bytecode_dump.py from the modules that CPython %s has imported.\n'
           '   Do not edit. -/' % sys.version.split()[0],
           'import PyBC.Syntax', 'set_option autoImplicit false', 'namespace PyBC.Gen', '',
           '/-- What a name of a module holds: a constant, the object `PILOT_6`, or another instance of `Profile`. -/',
           'inductive Held where', '  | const (c : Const)', '  | pilot6', '  | profile', '',
           '/-- The global names that a captured code object loads, or that stand for a default value, and that hold a number,\n'
           'a text, bytes or a profile. All others hold functions, classes, modules or the dictionaries below. -/',
           'def heldNames : List (Name × Held) :=',
           '  ' + rows({x: v for x, v in plain.items() if x not in dicts}), '',
           '/-- The dictionaries that a captured code object loads by a global name, with their entries in order. -/',
           'def heldDicts : List (Name × List (Name × Held)) :=',
           '  ' + rows(dicts, lambda d: rows(d, keep=True)), '',
           '/-- `PILOT_6.x` for every name `x` that a captured code object reads as an attribute of any object, if `PILOT_6` has\n'
           'that attribute and it is not a method. -/',
           'def heldProfile : List (Name × Held) :=', '  ' + rows(own), '', 'end PyBC.Gen', '']
    return 'Values', '\n'.join(out)


def attribute_names(c):
    out = {i.argval for i in dis.get_instructions(c) if i.opname == 'LOAD_ATTR'}
    for k in c.co_consts:
        if inspect.iscode(k):
            out |= attribute_names(k)
    return out


def global_names(c):
    out = {i.argval for i in dis.get_instructions(c) if i.opname == 'LOAD_GLOBAL'}
    for k in c.co_consts:
        if inspect.iscode(k):
            out |= global_names(k)
    return out


def default(v, ob):
    m = sys.modules
    if v is m['secrets'].token_bytes:
        return '.glob n!"secrets.token_bytes"'
    if v is m['oem_pilot'].PILOT_1:
        return '.glob n!"PILOT_1"'
    return '.const ' + const(v)


def decorator(name, node, raw, s):
    """What the module or class holds under the name of the function `raw`: read off the object, and compared with the
    decorators in the text."""
    m = sys.modules[Path(s.path).stem]
    inner = {k: [c for c in f.__code__.co_consts if inspect.iscode(c)]
             for k, f in (('guard', sys.modules['controller']._guard), ('manager', contextlib.contextmanager))}
    need([len(x) for x in inner.values()] == [1, 1], 'wrappers')
    ds = [ast.unparse(d) for d in node.decorator_list]
    if name == 'guarded':
        need(raw.__code__ is inner['guard'][0] and ds == ['wraps(operation)'] and raw.__defaults__ is None and
             raw.__kwdefaults__ is None, 'the function that `_guard` returns')
        return 'star'
    ob = inspect.getattr_static(getattr(m, s.cls) if s.cls else m, s.name)
    if isinstance(ob, (classmethod, staticmethod)):
        found, f = type(ob).__name__, ob.__func__
    else:
        found, f = 'plain', ob
    need(inspect.isfunction(f), 'not a function')
    if f is not raw:
        kinds = [k for k, x in inner.items() if f.__code__ is x[0]]
        need(found == 'plain' and len(kinds) == 1 and f.__wrapped__ is raw and len(f.__closure__) == 1 and
             f.__closure__[0].cell_contents is raw and f.__defaults__ is None and f.__kwdefaults__ is None,
             'the wrapper of %s' % name)
        found = kinds[0]
    text_of = {'guard': ['_guard'], 'manager': ['contextmanager'], 'plain': []}
    need(ds == text_of.get(found, [found]), 'decorators of %s' % name)
    return 'init' if found == 'plain' and s.name == '__init__' else found


def identity_tests(c, ob):
    """`is` is asked only of None, True, False and classes: `sameV` in proofs/BCRun/Prim.lean knows no more."""
    last = None
    for i in dis.get_instructions(c):
        if i.opname == 'IS_OP':
            const = last.opname == 'LOAD_CONST' and last.argval in (None, True, False)
            known = last.opname == 'LOAD_GLOBAL' and last.argval not in ob.__globals__
            v = getattr(builtins, last.argval, None) if known else ob.__globals__.get(last.argval)
            need(const or last.opname == 'LOAD_GLOBAL' and isinstance(v, type),
                 'identity test in %s, line %s' % (c.co_qualname, i.positions.lineno))
        last = i
    for k in c.co_consts:
        if inspect.iscode(k):
            identity_tests(k, ob)


def verify(write, only=()):
    check_interpreter()
    fs = list(listed())
    need(len(fs) == 82, '81 functions and `guarded`')
    bad = []
    with TemporaryDirectory(dir=ROOT / '.lake') as folder:
        tmp = Path(folder)
        show = 'import os; print(os.environ["LEAN_PATH"])'
        path = subprocess.run(['lake', 'env', sys.executable, '-c', show], cwd=ROOT, check=True,
                              capture_output=True, text=True).stdout.strip()
        env = dict(os.environ, LEAN_PATH=path)
        rc, out = lean(ROOT / 'scripts/BytecodeCert.lean', env, tmp / 'BytecodeCert.olean')
        need(rc == 0, 'BytecodeCert.lean: ' + out[:300])
        env['LEAN_PATH'] = os.pathsep.join([str(tmp), path])
        with ThreadPoolExecutor(JOBS) as ex:
            files = list(ex.map(lambda x: generate(x, tmp, env), [f for f in fs if not only or f[0] in only]))
        files += [table(fs), values(fs)]
    GEN.mkdir(exist_ok=True)
    for name, new in files:
        p = GEN / (name + '.lean')
        if p.exists() and p.read_bytes().replace(b'\r\n', b'\n') == new.encode('utf8'):
            continue
        if write:
            p.write_bytes(new.encode('utf8'))
        else:
            bad.append('%s is not up to date' % p.name)
    extra = {p.stem for p in GEN.glob('*.lean')} - {f[0] for f in fs} - {'Table', 'Values'}
    bad += ['extra file ' + x for x in sorted(extra)]
    if bad:
        raise SystemExit('\n'.join(bad))
    n = sum(len(re.findall(r'^def \w+ : Code where', t, re.M)) for _, t in files)
    print('%d functions with `guarded`, %d code objects of CPython %s match proofs/PyBC/Gen' % (
        len(files) - 2, n, sys.version.split()[0]))
    for p, h in sources().items():
        print('  %s %s' % (h[:16], p))


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf8')
    verify(sys.argv[1:2] == ['--write'], sys.argv[2:])
