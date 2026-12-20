import Python.Tree

/-!
# The Python controller and its Lean translation: the call tree of `Controller.start`

`HostSource.lean` is a translation of the Python controller into Lean. This library compares a
model of the parsed Python bodies with the translated program for the call tree of
`Controller.start`: twenty Python functions and the generator context manager
`Endpoint._step`. Both sides use the same hand-written leaves; correspondence with CPython and
the concrete effects of the leaves remain trusted.

* `Python.Sem` is a Lean semantics of the Python subset that these functions use: values,
  `not` and Python's short-circuit `and`/`or`, conditional expressions, chained comparisons,
  `is None`, and `==` as in CPython on these values (narrower on other objects), slices of byte
  strings, comprehensions evaluated eagerly, assignment with unpacking, `if`, `for`, `return`,
  `raise`, `with`, `try`/`except` that re-raises, and calls. Section 3.30 of `SOUNDNESS.md`
  lists the limits.
* `Python.Ast` is the syntax of each function as CPython parses it, written by
  `scripts/python_dump.py` and compared with the sources by step 4 of `scripts/check.sh`. A
  subtree that matches an entry of the leaf tables of the translator (`scripts/host_table.py`)
  is a leaf whose meaning is the Lean text of that entry, the same meaning the translation uses.
  Both sides of every theorem use the same leaf, so the leaves are not checked here.
* `Python.Enc` maps Lean values to Python values: numbers to `int`, byte strings to `bytes`,
  roles to the strings `"alice"` and `"bob"`, pairs and the status dict to tuples, handles to
  object references. Two table entries represent a value by another one: `RoundFrames(b"", r)`
  by `r` and `tuple(x)` by `x`, so `Endpoint.start` returns the list of its routes.

The main results are in the namespace `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Py`.
`EqOn P p q` says that `p` and `q` give the same outcome, environment and world from every
environment and every world that satisfies `P`. `startProg C n` is the Python program of the
tree in which every call runs the body of the callee as Python, at most `n` calls deep.

* `controller_start_composed` (`Python.Tree`): with calls at least five deep allowed,
  `Controller.start` run as Python gives the encoded result of the translation from every world in
  which the start counter of the controller's first handle is within its start cap
  (`StartsWithinCap`). The decorator `_guard` is a frozen leaf.
* `core_start_composed` and `endpoint_start_composed` (`Python.Tree`): the same for the subtrees
  of `Core.start` (the same condition on its handle) and `Endpoint.start` (no condition).
* `Core_status_sem` and `Core_status_bob` (`Python.Status`, `Python.StatusBob`): `status()` on a
  handle of Alice whose start counter is within its cap, and on a handle of Bob. Python subtracts
  integers where the translation subtracts naturals, so the condition cannot be dropped for Alice;
  for Bob, Python's dict has `None` where the translation has numbers, and the only call on Bob's
  handle in the tree discards the result.
* Each function of the tree also has its own theorem with the specifications of its callees as
  hypotheses (`Python.Leaves` and the other modules).

What these theorems rest on and do not cover is listed in section 3.30 of `SOUNDNESS.md`: the
CPython parser and this semantics against CPython, the meaning of each leaf (some of which hold
only while a counter is within its limit), the Python that the translation leaves out, the frozen
functions, the placeholders for values with no Lean counterpart, and the rest of the controller.
-/
