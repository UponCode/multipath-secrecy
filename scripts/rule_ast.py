"""Translate the restricted return expressions actually parsed by Python to Lean."""
import ast


RULES = [
    ("receive_action", "receiveDecisionTree"),
    ("answer_action", "answerDecisionTree"),
    ("fence_floor", "fenceDecisionTree"),
    ("at_least", "progressDecisionTree"),
    ("batch_ok", "batchDecision"),
    ("may_publish", "publishDecision"),
]


def operand(x):
    if isinstance(x, ast.Name) and x.id in tuple("abcde"):
        return "." + x.id
    if isinstance(x, ast.Constant) and type(x.value) is int and x.value >= 0:
        return "(.lit %d)" % x.value
    raise ValueError("unrecognized operand")


def translate(x, indent=2):
    if isinstance(x, ast.IfExp):
        t = x.test
        if not (isinstance(t, ast.Compare) and len(t.ops) == 1 and isinstance(t.ops[0], ast.Lt)):
            raise ValueError("unrecognized conditional")
        pad = "\n" + " " * (indent + 2)
        return "(.cond%s%s %s %s%s%s)" % (
            pad, translate(x.body, indent+2), operand(t.left), operand(t.comparators[0]),
            pad, translate(x.orelse, indent+2))
    return "(.atom %s)" % operand(x)


def bindings(root):
    tree = ast.parse((root / "pilot/stream_rules.py").read_bytes())
    if len(tree.body) != len(RULES):
        raise ValueError("unexpected statement count")
    rows = []
    for f, (name, spec) in zip(tree.body, RULES):
        template = ast.parse("def %s(a,b,c=0,d=0,e=0): return 0" % name).body[0]
        if not (isinstance(f, ast.FunctionDef) and len(f.body) == 1
                and isinstance(f.body[0], ast.Return)):
            raise ValueError("unexpected statement")
        expr = translate(f.body[0].value)
        f.body = template.body
        if ast.dump(f) != ast.dump(template):
            raise ValueError("unexpected function interface")
        rows.append("def %s : Expr :=\n  %s\n" % (name, expr))
        rows.append("theorem %s_exact (v : Inputs) (n : Nat) :\n"
                    "    Executes v %s n ↔ n = run v %s :=\n"
                    "  exact_rules v %s n\n" % (name, name, spec, spec))
    return "\n".join(rows)


def verify(root, write):
    path = root / "proofs/RuleSemantics.lean"
    header, marker, tail = path.read_text(encoding="utf-8").partition("-- Parsed rules\n")
    if not marker:
        raise ValueError("missing AST marker")
    expected = bindings(root) + "\nend Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.Parsed\n"
    if write:
        path.write_bytes((header + marker + expected).encode())
    elif tail != expected:
        raise ValueError("Python AST and Lean declarations differ")
