"""Control mutations: small errors in the program or in a primitive, and what notices each of them.

  check_mutations.py              all mutations, two at a time
  check_mutations.py NAME ...     only these
  check_mutations.py --full NAME  one mutation of the program and a complete `lake build` in the copy (long)

Every mutation is made in its own temporary copy of the sources. The built modules are hard links to those of
this tree, and a module that is compiled again replaces its link, so this tree does not change. For a mutation
of the Python program the script asks, one after the other:

* the runs: `pilot/check_bytecode.py` runs the changed program beside the unchanged bytecode in Lean;
* the text: `scripts/bytecode_dump.py` compares the generated file with the changed program;
* the code: the generated file with the new code object and the old source tree does not pass `f_same`;
* the proof: with the new code object and the new source tree `f_same` passes, and the theorem about the run
  fails. `guarded` has no tree and no `f_same`; a constant has the generated file Values.lean. Between the
  generated file and this theorem are modules that only name the function; they are not compiled again. `--full`
  compiles all modules and prints those that fail.

For a mutation of a primitive all modules between it and a theorem that uses it are compiled again until one fails.
The script fails if a mutation passes a stage that has to notice it (`stages`). `wrong-class` passes the proof: the
theorems about the runs do not say which exception is raised.
"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import bytecode_dump as dump
from bytecode_dump import ROOT, need

BUILT = '.lake/build/lib/lean'
RUNS = ['--count', '1', '--length', '20']


class Mutation:
    """`function`: the generated file that changes; `theorem`: the module with the theorem about the run, or about the constants."""

    def __init__(self, name, path, old, new, function=None, theorem=None, stages=('runs', 'text', 'code', 'proof')):
        self.name, self.path, self.old, self.new = name, path, old, new
        self.function, self.theorem, self.stages = function, theorem, stages


MUTATIONS = (
    Mutation('wrong-result', 'pilot/oem_pilot.py', 'return 2 * name, 2 * name + 1', 'return 2 * name, 2 * name + 2',
             'children', 'BCRun.Raw.children'),
    Mutation('wrong-write', 'pilot/controller.py', '(self._stamp, pending))\n        return pending',
             '(pending, pending))\n        return pending', 'Controller_stage', 'BCRun.Raw.stage'),
    Mutation('dropped-call', 'pilot/oem_pilot.py', 'self.mark += 1\n            self._write_anchor()\n',
             'self.mark += 1\n', 'Endpoint_step', 'BCRun.Step'),
    Mutation('changed-order', 'pilot/controller.py', '''        site_ledger.witness(self._registry, self._pair, epoch, serial, marks,
                            publish=True, owner=self._owner, expected=(self._stamp,),
                            successor=pending, names=names,
                            label=self._label if names else None)
        self._stamp = pending
''', '''        self._stamp = pending
        site_ledger.witness(self._registry, self._pair, epoch, serial, marks,
                            publish=True, owner=self._owner, expected=(self._stamp,),
                            successor=pending, names=names,
                            label=self._label if names else None)
''', 'Controller_commit', 'BCRun.Raw.commit'),
    Mutation('guard', 'pilot/controller.py', 'self._publish(req.serial)\n        return result',
             'self._publish(req.serial + 1)\n        return result', 'guarded', 'BCRun.Guard', ('runs', 'text', 'proof')),
    Mutation('constant', 'pilot/oem_pilot.py', 'RECEIPT_ATTEMPTS = 8 ', 'RECEIPT_ATTEMPTS = 9 ', 'Values', 'BCRun.Constants',
             ('runs', 'text', 'proof')),
    Mutation('wrong-class', 'pilot/controller.py', 'raise ValueError("invalid block selection")',
             'raise PermissionError("invalid block selection")', 'Controller_select', 'BCRun.Raw.select',
             ('runs', 'text', 'code')),
    Mutation('primitive', 'proofs/BCRun/Sql.lean', '''  (on n!"DELETE FROM masks WHERE name=?" fun
    | [v], s => int v fun i =>
        .done (hits s.dev.masks i) {s with dev := {s.dev with masks := dictPop s.dev.masks i}}
''', '''  (on n!"DELETE FROM masks WHERE name=?" fun
    | [v], s => int v fun i =>
        .done (hits s.dev.masks i) s
''', theorem='BCRun.Raw.takeMask', stages=('runs', 'proof')),
)


def copy(folder, links):
    """The sources, and links to the built modules. Lake writes into its files, so it needs copies."""
    for x in ('proofs', 'scripts', 'pilot'):
        shutil.copytree(ROOT / x, folder / x, ignore=shutil.ignore_patterns('__pycache__'))
    for x in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
        if (ROOT / x).exists():
            shutil.copy(ROOT / x, folder / x)
    if not links:
        shutil.copytree(ROOT / '.lake/build', folder / '.lake/build')
        return
    for p in (ROOT / BUILT).rglob('*.olean'):
        q = folder / BUILT / p.relative_to(ROOT / BUILT)
        q.parent.mkdir(parents=True, exist_ok=True)
        os.link(p, q)


class Copy:
    def __init__(self, folder, links=True):
        self.root = folder
        copy(folder, links)

    def python(self, *args):
        """None if the script passes, or what it says."""
        r = subprocess.run([sys.executable, '-B', *args], cwd=self.root, capture_output=True, text=True, encoding='utf8')
        return None if r.returncode == 0 else (r.stdout + r.stderr).strip()

    def path(self, module):
        return self.root / 'proofs' / (module.replace('.', '/') + '.lean')

    def compile(self, module):
        """None, or the first theorem that fails with its message. The new module replaces the link."""
        path = self.path(module)
        out = self.root / BUILT / path.relative_to(self.root / 'proofs').with_suffix('.olean')
        new = out.with_suffix('.new')
        r = subprocess.run(['lean', '-DwarningAsError=true', '-o', str(new), str(path)], cwd=self.root,
                           env={**os.environ, 'LEAN_PATH': str(self.root / BUILT)},
                           capture_output=True, text=True, encoding='utf8')
        if r.returncode == 0:
            out.unlink()
            new.rename(out)
            return None
        m = re.search(r'\.lean:(\d+):\d+: error(?:\([^)]*\))?: ((?:.*\n?){1,3})', r.stdout)
        need(m, 'lean on %s: %s' % (module, (r.stdout + r.stderr)[:300]))
        above = path.read_text(encoding='utf8').split('\n')[:int(m.group(1))]
        found = [re.match(r'(?:@\[.*\] )?(?:private )?(?:theorem|def|example|instance|abbrev) ?(\S*)', x) for x in above]
        return '%s in %s: %s' % ([x for x in found if x][-1].group(1), module, ' '.join(m.group(2).split())[:170])

    def between(self, changed, theorem):
        """The modules from `changed` to `theorem` that import `changed`, in the order of a build."""
        order, uses = [], {}

        def visit(m):
            if m not in uses:
                uses[m] = m == changed
                text = self.path(m).read_text(encoding='utf8')
                for x in re.findall(r'^import (\S+)', text, re.M):
                    if self.path(x).exists():
                        uses[m] |= visit(x)
                if uses[m]:
                    order.append(m)
            return uses[m]
        need(visit(theorem), '%s does not use %s' % (theorem, changed))
        return order


def change(c, x):
    p = c.root / x.path
    text = p.read_bytes().decode('utf8').replace('\r\n', '\n')
    need(text.count(x.old) == 1, '%s: the text to change is %d times in %s' % (x.name, text.count(x.old), x.path))
    p.write_bytes(text.replace(x.old, x.new).encode('utf8'))


def mutate(x):
    """For every stage: what it has said, or None if it has noticed nothing."""
    said = {}
    with TemporaryDirectory(dir=ROOT / '.lake', ignore_cleanup_errors=True) as tmp:
        c = Copy(Path(tmp))
        change(c, x)
        if x.path.endswith('.lean'):
            for m in c.between(x.path[len('proofs/'):-len('.lean')].replace('/', '.'), x.theorem):
                bad = c.compile(m)
                if bad:
                    said['proof'] = bad
                    break
            said['runs'] = runs(c)
            return said
        said['runs'] = runs(c)
        module = 'PyBC.Gen.' + x.function
        said['text'] = c.python('scripts/bytecode_dump.py', '--only', x.function)
        old = c.path(module).read_text(encoding='utf8')
        bad = c.python('scripts/bytecode_dump.py', '--write', x.function)
        need(bad is None, '%s: %s' % (x.name, bad))
        new = c.path(module).read_text(encoding='utf8')
        if '_same' in new:
            block = r'^def (\w+_code) : Code where\n(?:  .*\n)+'
            codes = {m.group(1): m.group(0) for m in re.finditer(block, new, re.M)}
            c.path(module).write_bytes(re.sub(block, lambda m: codes[m.group(1)], old, flags=re.M).encode('utf8'))
            said['code'] = c.compile(module)
            c.path(module).write_bytes(new.encode('utf8'))
        bad = c.compile(module)
        need(bad is None, '%s: the generated file: %s' % (x.name, bad))
        said['proof'] = c.compile(x.theorem)
    return said


def full(x):
    """The modules at which a complete build stops, and the first theorem of each."""
    need(x.function, '%s: only for a mutation of the program' % x.name)
    with TemporaryDirectory(dir=ROOT / '.lake', ignore_cleanup_errors=True) as tmp:
        c = Copy(Path(tmp), links=False)
        change(c, x)
        bad = c.python('scripts/bytecode_dump.py', '--write', x.function)
        need(bad is None, '%s: %s' % (x.name, bad))
        r = subprocess.run(['lake', 'build'], cwd=c.root, env={**os.environ, 'LEAN_NUM_THREADS': '4'}, capture_output=True,
                           text=True, encoding='utf8')
        out = r.stdout + r.stderr
        need(r.returncode, '%s: the build has passed' % x.name)
        built = len(re.findall(r'^. \[\d+/\d+\] Built ', out, re.M))
        print('%s: %d modules compiled again, then these fail' % (x.name, built))
        for m in dict.fromkeys(re.findall(r'^- (\S+)', out, re.M)):
            print('  ' + (c.compile(m) or m + ': passes alone'))


def runs(c):
    bad = c.python('pilot/check_bytecode.py', *RUNS)
    if bad is None:
        return None
    lines = bad.split('\n')
    if len(lines) != 3:
        return ('the changed program stopped the script: ' if 'Traceback' in bad else '') + lines[-1]
    a, b = (x.split('...', 1)[1] for x in lines[1:])
    at = len(os.path.commonprefix([a, b]))
    return '%s: python "%s", lean "%s"' % (lines[0], *(x[max(0, at-20):at+20] for x in (a, b)))


def main(names):
    dump.check_interpreter()
    if names[:1] == ['--full']:
        need(len(names) == 2 and names[1] in [x.name for x in MUTATIONS], 'one of ' + ', '.join(x.name for x in MUTATIONS))
        return full(next(x for x in MUTATIONS if x.name == names[1]))
    todo = [x for x in MUTATIONS if not names or x.name in names]
    need(todo and len(todo) >= len(names), 'the mutations are: ' + ', '.join(x.name for x in MUTATIONS))
    missed = []
    with ThreadPoolExecutor(2) as ex:
        for x, said in zip(todo, ex.map(mutate, todo)):
            print('%s (%s)' % (x.name, x.function or x.path))
            for stage, what in sorted(said.items(), key=lambda e: ('runs', 'text', 'code', 'proof').index(e[0])):
                print('  %-5s %s' % (stage, what.split('\n')[0] if what else 'nothing noticed'))
            missed += ['%s: %s' % (x.name, s) for s in x.stages if not said.get(s)]
            sys.stdout.flush()
    need(not missed, 'not noticed: ' + ', '.join(missed))
    print('%d mutations, every one noticed' % len(todo))


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf8')
    try:
        main(sys.argv[1:])
    except dump.Refuse as e:
        raise SystemExit('check_mutations.py: %s' % e)
