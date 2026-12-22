import Python.Tree

/-!
# The Python controller and its Lean translation

`HostSource.lean` is a translation of the Python controller into Lean. This library compares a
model of the parsed Python bodies with the translated program: first for the call tree of
`Controller.start` (twenty Python functions and the generator context manager `Endpoint._step`),
then for all 81 translated functions (80 with a theorem of their own in
`Python.Methods`, and `Controller.release` with `Program.controller_release_composed`), then for
whole histories of all eleven commands (`Python.Joined`): closing ends the process without a call,
every other command is one call of its entry in the program.
Trusted are: the leaves of the dump, the correspondence of the
semantics with CPython, the hand-written syntax `guardAst` of `_guard`, and the test
`if path is None` of `witnessPathAst`, whose agreement with the Python text is checked by
reading. Both sides of every theorem use the same leaves.

* `Python.Sem` is a Lean semantics of the Python subset that these functions use: values,
  `not` and Python's short-circuit `and`/`or`, conditional expressions, chained comparisons,
  `is None`, and `==` as in CPython on these values (narrower on other objects), slices of byte
  strings, tuples and lists, comprehensions evaluated eagerly, assignment with unpacking, `if`, `for`, `return`,
  `raise`, `with`, `try`/`except` that re-raises, a catching `try`/`except Exception` (which
  catches every exception: the model has no exception types), and calls. Section 3.30 of `SOUNDNESS.md`
  lists the limits.
* `Python.Ast` is the syntax of each function as CPython parses it, written by
  `scripts/python_dump.py` and compared with the sources by step 4 of `scripts/check.sh`. A
  subtree that matches an entry of the leaf tables of the translator (`scripts/host_table.py`)
  is a leaf whose meaning is the Lean text of that entry, the same meaning the translation uses.
  Both sides of every theorem use the same leaf, so the leaves are not checked here.
* `Python.Enc` maps Lean values to Python values: numbers to `int`, byte strings to `bytes`,
  roles to the strings `"alice"` and `"bob"`, pairs and the status dict to tuples, handles to
  object references; the owner of a pair in the site ledger is an `OwnerId` (`Python.Rows`): the
  number 0 is `None`, as Python's default `owner=None` and the `NULL` column. `status()[key]` reads
  one component of the tuple (`statusKey`). Two table entries represent a value by another one: `RoundFrames(b"", r)`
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
* `Python.Program` puts all 81 functions in one table, each through its dumped body
  (`witness` with its first test replaced), and proves the call trees of `receive`, `finish`, `recover_prefix`, `settle`
  (both branches, the retirement included), `revoke`, `_fail`, `__init__`, `_select` and
  `provision_pair`, with their conditions listed there. In that table the decorator `_guard` runs
  as Python (`Python.Guard`), and `start` is proved there again with it.
* `Python.CommandTrees` proves the call trees of the other three commands in that table:
  `controller_offer_composed`, `controller_release_composed` and `controller_rotate_composed`,
  from every world; `offer` and `release` with the dumped `_publish` after the body. The policy
  row that `_publish` reads agrees after the bodies (`Python.CommandKeep`).
* `Python.ReachBound` and `Python.Reachable`: in every world that the translated controller
  reaches, every store's counters are within its caps and every opened handle that is fresh for
  its store has its start counter within the handle's cap (`CapFits`). With `StatusAt` for the
  other trees, the composed theorems hold there with no condition on the world
  (`controller_*_reachable`).
* `Python.Sizes`: in the same worlds the stored keys, blocks, masks, recovery rows and documents have
  the widths that CPython tests (`HostSizes`), at the places where the code reads them; the default of
  a leaf that reads with `getD` is never read (`two_routes`, `named_chunks`).
* `Python.PyHistory`: `python_every_history` carries `every_history` to the Python model over
  any list of covered commands, for a registry other than `None` and `1 ≤ label + sessions`.
* `Python.Joined`: one step for all eleven commands (`Joined.next_eq`), whole histories (`Joined.history_eq`, `Joined.all_histories`), the
  interactive run in the experiment (`Joined.live_eq`, `Joined.experiment_eq`) and the fixed
  client of `n` epochs (`Joined.pointwise`, `Joined.bound`). `Joined.all_histories` and
  `Joined.experiment_eq` assume a registry other than `None` and `1 ≤ label + sessions`,
  `Joined.pointwise` and `Joined.bound` such a registry and an admissible `n`. An invalid position of `settle` is
  represented by `.other` (`Joined.normal`, `Joined.settle_normal`).

What these theorems rest on and do not cover is listed in sections 3.30 and 3.31 of
`SOUNDNESS.md`: the
CPython parser and this semantics against CPython, the meaning of each leaf (some of which hold
only while a counter is within its limit), the Python that the translation leaves out, the frozen
functions, the placeholders for values with no Lean counterpart, and the rest of the controller.
-/
