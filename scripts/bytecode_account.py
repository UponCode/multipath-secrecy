"""An account of the captured bytecode: every function body, nested code object, wrapper and primitive.

  bytecode_account.py            fail unless docs/BYTECODE_ACCOUNT.md holds what would be written now
  bytecode_account.py --write    write it
  bytecode_account.py --facts    only compare the tables of names and the locked texts with the interpreter
  bytecode_account.py --runs DIR keep the measurements in DIR and use those that are already there
  bytecode_account.py --jobs N   at most N Lean processes at once for the runs

Four sources: the function objects of the running CPython 3.13.14, the built Lean modules (through
scripts/BytecodeAccount.lean), the text of proofs/BCRun, and two sets of runs of
pilot/check_bytecode.py, which compare the bytecode in Lean with CPython and count every use of a
primitive. Only the texts in the tables HELPERS, METHODS, OPERATIONS, FIELDS, CLASSES, VALUES, WRAPPERS
and MISSING are written by hand: they say what is trusted. The script fails if one of the 81 bodies or `guarded`, one
of the 28 nested objects or one primitive has no row, if a text belongs to nothing, or if a table of
names in Lean disagrees with the interpreter.
"""
import builtins, dataclasses, dis, hashlib, importlib, inspect, json, os, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory

import bytecode_dump as dump
from bytecode_dump import ROOT, need

OUT = ROOT / 'docs/BYTECODE_ACCOUNT.md'
RUNS = (('plain', ['--count', '6', '--length', '80']),
        ('faults', ['--faults', '--count', '12', '--length', '90']))
JOBS = []               # what `--jobs` adds to these options
THEOREMS = ('BCRun.Final.all_histories', 'BCRun.Final.never_wrong')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

# ---------------------------------------------------------------------------------------------
# Written by hand: what is trusted about each primitive.
# Constructor of `Hlp`: the Python object that it stands for, and its contract in short.

HELPERS = {
    'len': ('builtins.len', 'The number of elements of bytes, text, a tuple, list, set or dictionary.'),
    'any': ('builtins.any', 'Stops at the first true value; a generator is then left at its `yield`.'),
    'all': ('builtins.all', 'Stops at the first false value; a generator is then left at its `yield`.'),
    'isinstance': ('builtins.isinstance', 'The class relation of the table of classes, for one class or a tuple of classes.'),
    'sorted': ('builtins.sorted', 'A new list of nonnegative integers in ascending order. Other elements have no contract.'),
    'min': ('builtins.min', 'The smaller of two integers, the first one if they are equal.'),
    'max': ('builtins.max', 'The larger of two integers, the first one if they are equal.'),
    'range': ('builtins.range', 'The finished sequence of the numbers. Negative arguments have no contract.'),
    'zip': ('builtins.zip', 'The pairs up to the end of the shorter argument. Both are read when `zip` is called.'),
    'closing': ('contextlib.closing', 'The block gets the object; its end calls `close()` and lets an exception pass.'),
    'fromBytes': ('builtins.int.from_bytes', 'Big endian, no sign.'),
    'compareDigest': ('hmac.compare_digest', 'Equality of two byte strings. Its running time is outside the model.'),
    'sha256': ('hashlib.sha256', 'An opaque object. Nothing about SHA-256 is assumed: the digest is stored and never compared.'),
    'tokenHex': ('secrets.token_hex', 'The next token of the surroundings (`Env.tokens`) as a string known by its number, for the lengths 16 and 32 only (`drawn`). No randomness and no freshness is assumed here; without a token left it raises `OSError`.'),
    'tokenBytes': ('secrets.token_bytes', 'The next value of `Env.coins`, for the lengths 2192 and 2272 only (`drawn`). The surroundings decide it, its length included; the probability theorem draws the values. Without a value left it raises `OSError`.'),
    'connect': ('sqlite3.connect', 'A new connection, one decision of the surroundings. A path opens the file or makes it. A URI with `mode=rw` is `sqlite3.OperationalError` if `World` holds nothing for the file; SQLite refuses only a file that does not exist. For the policy file the two differ, see section 12. The arguments are always `isolation_level=None` and, with a URI, `uri=True`.'),
    'abspath': ('os.path.abspath', 'The same place: every path of the program is built from the absolute root.'),
    'transaction': ('oem_pilot.transaction', '`BEGIN IMMEDIATE`, the block, `COMMIT`; `ROLLBACK` on every exception. See the context managers.'),
    'files': ('controller._files', 'The database and the anchor of one role and epoch, as two places. That different roles and epochs have different file names is part of the type `Place`.'),
    'count': ('core._count', 'Refuses with `ValueError` everything but an `int` from 1 to 250.'),
    'ids': ('core._ids', 'The 32 identifiers of every block, `label-name-index` in hexadecimal digits.'),
    'anchorId': ('oem_pilot._anchor_id', 'The identity in the store, one decision. Its check for 32 hexadecimal digits always passes: `World` holds identities by number, and `token_hex(16)` made them.'),
    'anchorText': ('oem_pilot._anchor_text', 'The pair of identity and mark instead of the text `stream1:identity:mark`.'),
    'readMark': ('oem_pilot._read_mark', 'The mark of an anchor file with this identity and a mark below 2^63; everything else is `RuntimeError`. One decision.'),
    'publishMark': ('oem_pilot._publish_mark', 'The anchor holds the new pair afterwards, or the old one if the call raises. That a flushed file and `os.replace` give this on a real disk is trusted. One decision. The temporary file that a lost process leaves is not in `World`.'),
    'writeDurably': ('oem_pilot.write_durably', 'A new file, then its text: two decisions. A file that already exists is refused.'),
    'moveOnce': ('oem_pilot.move_once', 'The file gets its final name, then loses the staging name: two decisions. This is the POSIX branch; the single rename of Windows gives the last state only.'),
    'staged': ('oem_pilot.staged', 'The staging place of a store or an anchor.'),
    'peek': ('oem_pilot.peek', 'Profile, role, session and state of a committed store, one decision. The other fields of its answer are left out; the program does not read them.'),
    'xorBytes': ('oem_pilot.xor_bytes', 'Bytewise exclusive or; different lengths are a `ValueError`.'),
    'receiptCut': ('oem_pilot.receipt_cut', 'The three cuts of 3072 bytes, by the functions `secret`, `receiptKey` and `receiptMasks` of `Crypto`. The theorems hold for every `Crypto`.'),
    'receiptParts': ('oem_pilot.receipt_parts', 'The four parts of a receipt as one object. Wrong lengths are a `ValueError`.'),
    'receiptTags': ('oem_pilot.receipt_tags', 'The tag of the receipt, `Crypto.receipt`. The theorems hold for every `Crypto`; the runs use the byte layout of the profile.'),
    'openSite': ('site_ledger._open', 'A connection to the registry, whose file exists. One decision for the connection and its two pragmas.'),
    'location': ('site_ledger.location', 'The place of the registry; any other place is refused.'),
    'receiveAction': ('stream_rules.receive_action', 'The decision tree that Lean itself has written to `pilot/stream_rules.py` (`scripts/check_rules.py` compares).'),
    'answerAction': ('stream_rules.answer_action', 'As the previous one.'),
    'fenceFloor': ('stream_rules.fence_floor', 'As the previous one.'),
    'atLeast': ('stream_rules.at_least', 'As the previous one.'),
    'batchOk': ('stream_rules.batch_ok', 'As the previous one.'),
    'mayPublish': ('stream_rules.may_publish', 'As the previous one.'),
    'row': ('controller.Controller._row', 'The nine columns of the row of `binding`, one decision.'),
    'record': ('oem_pilot.Endpoint._record', 'The row of `transition` as a dictionary, or `None`. Identifiers and digest are `unknown` values: `World` does not keep them, and any use but passing them on would stick. One decision for its two queries.'),
    'tables': ('oem_pilot.Endpoint._tables', 'The names of all tables. A table that a store may lack is listed and has no row, because `World` does not tell the two apart. One decision.'),
    'whole': ('oem_pilot.Endpoint._whole', 'All blocks in the order of their names for the sender, none for the receiver. One decision.'),
    'heldSecret': ('oem_pilot.Endpoint._held_secret', 'Both keys and the eight root masks as one byte string, or `None` if a mask is missing. One decision for its two queries.'),
    'seedKeys': ('oem_pilot.Endpoint._seed_keys', 'Three blocks, or `ValueError` for the wrong side. The checks of profile, version and direction always pass: every store of `World` has the ones of this profile.'),
    'sends': ('oem_pilot.Endpoint._sends', 'True for the sender: the direction is fixed.'),
    'ticket': ('oem_pilot.Endpoint._ticket', 'The ticket, `Crypto.ticket`, if every field fits, otherwise `ValueError`. (For the name of a block from 2^32 on Python raises `OverflowError`; the callers pass the names 8, 9, 10 and the carrier 11.) The theorems hold for every `Crypto`; the runs use the byte layout of the profile.'),
    'result': ('oem_pilot.Endpoint._result', 'The dictionary of the answer with the fields of the record.'),
    'inventory': ('core._Store.inventory', 'The number of blocks, one decision.'),
    'closeEndpoint': ('oem_pilot.Endpoint.close', 'Drops the pending material and closes the connection.'),
    'closeCore': ('core.Core.close', 'Closes the endpoint.'),
}

# Constructor of `Mth`: the Python methods, and the contract in short.
METHODS = {
    'execute': (['sqlite3.Connection.execute'], 'One statement with its parameters, by its literal text: see the statements. One decision, taken before any effect; a refusal is `sqlite3.OperationalError`.'),
    'executemany': (['sqlite3.Connection.executemany'], 'The rows are made first, then the statement runs for all of them with one decision.'),
    'fetchone': (['sqlite3.Cursor.fetchone'], 'The next row or `None`. The rows are those of the moment of the statement. No decision: see section 12.'),
    'close': (['sqlite3.Connection.close'], 'An open transaction is rolled back. The connection refuses every later statement.'),
    'hex': (['bytes.hex'], 'Two lower case digits for a byte.'),
    'toBytes': (['int.to_bytes'], 'Big endian; `OverflowError` if the number does not fit.'),
    'join': (['str.join', 'bytes.join'], 'All parts must be text, or bytes.'),
    'startswith': (['str.startswith'], 'Asked only of a string known by number, for the prefix `site-`: true for a pair, false for every other string. That tokens and names do not begin so is trusted.'),
    'strip': (['str.strip'], 'Gives the string back. Only its truth value is used, so client and purpose names of spaces alone are outside the model.'),
    'append': (['list.append'], 'As its name says.'),
    'extend': (['list.extend'], 'As its name says; an iterator is used up.'),
    'get': (['dict.get'], 'Keys are compared by `==`.'),
    'pop': (['dict.pop'], 'With one argument: `KeyError` if the key is missing.'),
    'clear': (['dict.clear'], 'As its name says.'),
    'open_': (['pathlib.Path.open'], 'Mode `xb` only: a new empty file, or `FileExistsError`. An empty file under a final name is not recorded in `World`: no other function looks at it before the store is committed.'),
    'exists_': (['pathlib.Path.exists'], 'Is there a file at the place? One decision; a refusal is `OSError`. See section 12.'),
    'unlink': (['pathlib.Path.unlink'], 'The file is gone, or `FileNotFoundError`. One decision.'),
    'mkdir': (['pathlib.Path.mkdir'], 'One decision and no other effect: the directory of the pair does not occur in `World`.'),
    'resolve': (['pathlib.Path.resolve'], 'The same place.'),
    'asUri': (['pathlib.Path.as_uri'], 'The URI of the place.'),
    'samefile': (['pathlib.Path.samefile'], 'Asked only of a staged file and its final name: equal contents in `World` count as the same file. One decision.'),
    'tag': (['oem_pilot.ToeplitzHash.tag'], 'The tag of a round, `Crypto.roundTag`; wrong lengths are a `ValueError`. The theorems hold for every `Crypto`; the runs use the real hash.'),
    'digest': (['_hashlib.HASH.digest'], 'An opaque byte string.'),
}

# Constructors of `Op` and `Test`, and the other fields of `Ops`.
OPERATIONS = {
    'global': ('opM', 'The table `globals`. This script compares every entry with the interpreter. That nobody rebinds a name while the program runs is trusted.'),
    'attr': ('attrV', 'The attribute of an instance, the field of a frozen dataclass, or a name of a module: see the attributes.'),
    'storeAttr': ('storeAttrV', 'Sets the attribute of an instance of an ordinary class.'),
    'subscr': ('subscrV', 'An index from the front, or a key compared by `==`; `IndexError`, `KeyError`, and `TypeError` for `None`.'),
    'slice': ('sliceV', 'Bounds that are missing or not negative, step 1.'),
    'storeSubscr': ('storeSubscrV', 'Sets a key of a dictionary. The keys keep the order of insertion.'),
    'binary': ('binaryV', 'See the operators.'),
    'compare': ('compareV', 'See the operators.'),
    'iter': ('iterV', 'Iterators and cursors are their own iterators; a list is read while the loop runs, everything else when the iterator is made. The rows of a cursor take no decision: see section 12.'),
    'list': ('opM', 'A new list.'),
    'listExtend': ('opM', 'The values are taken first, then the list grows.'),
    'listAppend': ('opM', 'As its name says.'),
    'listToTuple': ('opM', 'As its name says.'),
    'set': ('opM', 'Without repetitions, compared by `==`. The order is not that of CPython; the program only sorts sets, counts them and looks for members, and no run takes the elements in order.'),
    'setAdd': ('opM', 'As `set`.'),
    'dict': ('opM', 'Later keys replace earlier ones; the order is that of insertion.'),
    'mapAdd': ('storeSubscrV', 'As `storeSubscr`.'),
    'dictMerge': ('opM', 'Only the case of a call `f(.., **d)` without other keywords: the entries of the dictionary `d` go into the empty '
                  'dictionary that the call has just made. A key that is there twice would be `TypeError`; this and other cases have no '
                  'meaning here. The evaluator of trees has no such operation: only `guarded` uses it, which has no tree.'),
    'dictUpdate': ('opM', 'As `storeSubscr`, for every entry.'),
    'format': ('opM', 'Text without a format is itself. Other values have no contract.'),
    'formatSpec': ('opM', 'The formats `08x` and `02x` of nonnegative integers.'),
    'joinStr': ('opM', 'Joins text.'),
    'call': ('callV', 'A captured function runs as bytecode (`callFn`); every other callable is a row of this document. A generator expression does not start yet.'),
    'callKw': ('callV', 'As `call`, with keywords; `bindArgs` binds the arguments of a captured function and gives `TypeError` if they do not fit.'),
    'callEx': ('callV', 'As `call`, with arguments from a tuple and a dictionary.'),
    'exitExc': ('exitV', 'The end of a `with` block by an exception: see the context managers.'),
    'mkFun': ('opM', 'A function object of a nested code object.'),
    'setFunAttr': ('opM', 'Closure cells or default values.'),
    'raise': ('opM', 'The exception, or a new one of the class. Cause, context and traceback are not kept.'),
    'unbound': ('opM', '`NameError` for a variable without a value.'),
    'stopIter': ('opM', 'An exception that leaves a generator stays as it is: no `StopIteration` exists in the model, so there is nothing to convert.'),
    'yield': ('opM', 'Hands the value to the consumer of the generator: `collect`, `search`, `enterManager`, `exitManager`.'),
    'truth': ('truthV', 'Zero, empty and `None` are false, other known values true.'),
    'contains': ('containsV', 'Membership by `==`.'),
    'excMatch': ('excMatchV', 'The class relation of the table of classes.'),
    'next': ('nextV', 'The next value, or the end.'),
    'method': ('methodV', 'The table `classMethods` for the classes of the program, `builtinMethods` for other objects. An instance attribute never hides a method.'),
    'enter': ('enterV', 'See the context managers.'),
    'unpack': ('unpackM', '`ValueError` for a wrong number of values, `TypeError` for `None`.'),
    'same': ('sameV', '`is`, if neither side is `None`. `scripts/bytecode_dump.py` checks that the program asks it only for `True`, `False` and classes.'),
    'newCell': ('prims', 'A variable that a nested function shares.'),
    'cellGet': ('prims', 'As the previous one.'),
    'cellSet': ('prims', 'As the previous one.'),
}
OPCODE_OF = {'same': 'IS_OP', 'newCell': 'MAKE_CELL', 'cellGet': 'LOAD_DEREF', 'cellSet': 'STORE_DEREF',
             'unbound': 'LOAD_FAST_CHECK'}

# Classes that the captured code cannot make by a call, and why the model has them.
CLASSES = {
    'other': (None, 'The class of a value of a type that the program does not know (an argument of a wrong type).'),
    'NoneType': ('types.NoneType', 'Of `None`.'),
    'type': ('builtins.type', '`type(x)`: the class of a value.'),
    'int': ('builtins.int', '`int(b)` of an integer or a truth value.'),
    'bool': ('builtins.bool', 'The truth value.'),
    'str': ('builtins.str', 'The text of a path; the text of an exception is an opaque message.'),
    'bytes': ('builtins.bytes', 'Zero bytes, or a copy.'),
    'tuple': ('builtins.tuple', 'The values of an iterable.'),
    'list': ('builtins.list', 'The values of an iterable.'),
    'set': ('builtins.set', 'The values of an iterable without repetitions.'),
    'dict': ('builtins.dict', 'From pairs.'),
    'function': ('types.FunctionType', 'Of functions.'),
    'BaseException': ('builtins.BaseException', ''), 'Exception': ('builtins.Exception', ''),
    'GeneratorExit': ('builtins.GeneratorExit', 'Named here for completeness; nothing raises it.'),
    'ValueError': ('builtins.ValueError', ''), 'TypeError': ('builtins.TypeError', ''),
    'RuntimeError': ('builtins.RuntimeError', ''), 'LookupError': ('builtins.LookupError', ''),
    'IndexError': ('builtins.IndexError', ''), 'KeyError': ('builtins.KeyError', ''),
    'AttributeError': ('builtins.AttributeError', ''), 'OverflowError': ('builtins.OverflowError', ''),
    'NameError': ('builtins.NameError', 'CPython raises its subclass `UnboundLocalError` for a local variable.'),
    'OSError': ('builtins.OSError', ''), 'PermissionError': ('builtins.PermissionError', ''),
    'FileExistsError': ('builtins.FileExistsError', ''),
    'FileNotFoundError': ('builtins.FileNotFoundError', ''),
    'SqlError': ('sqlite3.Error', ''), 'SqlOperational': ('sqlite3.OperationalError', ''),
    'SqlIntegrity': ('sqlite3.IntegrityError', ''), 'SqlProgramming': ('sqlite3.ProgrammingError', ''),
    'SessionLimit': ('oem_pilot.SessionLimit', ''), 'SessionClosed': ('oem_pilot.SessionClosed', ''),
    'NotReady': ('core.NotReady', ''),
    'Profile': ('oem_pilot.Profile', 'Of the profiles. The program makes none.'),
    'Material': ('oem_pilot.Material', ''), 'RoundFrames': ('oem_pilot.RoundFrames', ''),
    'StreamPosition': ('core.StreamPosition', ''), 'Fence': ('core.Fence', ''),
    'LocalRequest': ('core.LocalRequest', ''), 'LocalBatch': ('core.LocalBatch', ''),
    'Request': ('controller.Request', ''),
    'Core': ('core.Core', '`object.__new__`, then the captured `__init__`.'),
    'Store': ('core._Store', '`object.__new__`, then the captured `Endpoint.__init__`.'),
    'Controller': ('controller.Controller', '`object.__new__`, then the captured `__init__`. The dispatcher makes it.'),
    'ToeplitzHash': ('oem_pilot.ToeplitzHash', 'Keeps key and widths; a wrong length of the key is a `ValueError`.'),
    'MatrixHash': ('oem_pilot.MatrixHash', 'Belongs to another profile. No contract.'),
    'Path': ('pathlib.Path', 'The path of a place, from a path or its text.'),
}
KINDS = (('BaseException', 'An exception with its arguments; its text is not kept.'),)
DATACLASS = 'A frozen dataclass without checks: the fields in the order of the class, equality by fields.'

# Values that stand for something else than themselves.
VALUES = {
    'raw': 'A function under `@_guard` itself, as the closure cell `operation` of `guarded` holds it. The global name or method denotes `guarded`.',
    'fixed': 'A closure cell that was made when the module was imported, with its value: the cell `operation`. No captured instruction sets it.',
    'foreign': 'Any argument of a type that the program does not know. Every use but `type`, `isinstance` and `is` would stick.',
    'named': 'A string known by its number in the numbering that `World` and the tokens use. Two are equal if the numbers are; that different tokens are different strings is not assumed.',
    'pathStr': 'The text of a path. The place of the root directory is not specified.',
    'message': 'Text that depends on a library or on the root directory. Only exceptions carry it.',
    'uri': 'The URI of a place, with or without `?mode=rw`.',
    'anchorText': 'The text of an anchor as the pair of identity and mark.',
    'hash': '`ToeplitzHash(key, size, width)`.',
    'pilot6': 'The profile `IC-PILOT-6`. This script compares its attributes with the interpreter.',
    'profile': 'Every other profile. The program only asks that it is not `PILOT_6`.',
    'digest': '`hashlib.sha256(x)` and its digest, not computed.',
    'parts': 'The four parts of a receipt before the tag.',
    'unknown': 'A field that `World` does not keep: identifiers and digest of a transition.',
    'halt': 'What a primitive gives after the end of the process. No program step sees it: the frame ends.',
}
PLAIN = set('''neg cls mod hlp mth fn bound inner gen manager txn closing newFile inst exc ref path exitTxn
exitClosing exitCore exitFile exitManager'''.split())

# Attributes that are no instance attributes, dataclass fields, profile fields or module names.
SPECIAL_ATTRS = {
    'total_changes': ('ref:conn', 'The rows changed since the connection was opened. That SQLite counts as `Sql.lean` does is trusted.'),
    'rowcount': ('ref:cursor', 'The rows changed by the statement; -1 for a query.'),
    'session': ('ref:Core', 'The property `Core.session`: the label of the endpoint.'),
    '_batch_only': ('ref:Store', 'The class attribute of `_Store`: true.'),
    'routes': ('none', 'Of `None`, after `Endpoint.start` has returned nothing: `AttributeError`.'),
}

GUARD = (
    'CPython runs the code object `guarded(self, req, *args, **kwargs)`, the inner function of `_guard`, for these five commands. It is '
    'captured, and the machine runs it: `callGuarded` in Call.lean. By hand, and trusted: the binding of the arguments (`bindStar`: `self` '
    'and `req` by position or by name, the other positional arguments as `*args`, the other keyword arguments as `**kwargs`, `TypeError` if '
    '`self` or `req` is missing or given twice), and that the closure cell `operation` holds the function under the decorator, which '
    '`scripts/bytecode_dump.py` reads off the objects. `guarded` has no source tree, because the trees have no `*args`, so there is no '
    '`guarded_same`: `guarded_run` goes along its instructions for every function, all arguments and every dictionary of keyword '
    'arguments, and `guard_call` compares a guarded command with the translation. The runs compare both errors of `bindStar` with CPython, '
    'and calls with the request or the last argument as a keyword argument; `check_bytecode.py --faults` fails if it does not reach the errors.')
WRAPPERS = {
    'transaction': ('txn', '`beginTxn`, `commitTxn`, `rollback` in Prim.lean', 'frozen text, `@contextmanager`',
                    '`BEGIN IMMEDIATE` is refused inside a transaction of the same connection and otherwise takes one '
                    'decision. The end of the block commits with one decision; if that raises before the effect, or if '
                    'the block raised, the database is as it was at the beginning. An exception is never swallowed.'),
    'contextlib.closing': ('closing', '`closeConn` in Prim.lean', 'standard library',
                           'The end of the block closes the connection in every case.'),
    'Core.__enter__, Core.__exit__': ('ref:Core', '`closeCoreV` in Call.lean', 'frozen text',
                                      'The block gets the object; its end closes the endpoint. An exception is never swallowed.'),
    'Path.open("xb")': ('newFile', '`exitV` in Call.lean', 'standard library', 'The end of the block does nothing.'),
    'Endpoint._step': ('manager', '`enterManager`, `exitManager` in Call.lean', 'captured, `@contextmanager`',
                       'The body is captured bytecode. The machinery of `contextlib` is trusted: the code runs to its '
                       '`yield` when the block is entered; at the end of the block the code runs again from the state in '
                       'which it was entered, and its `yield` gives the state after the block, with the exception of the '
                       'block if there is one.'),
}
EXITS = {'txn': 'exitTxn', 'closing': 'exitClosing', 'ref:Core': 'exitCore', 'newFile': 'exitFile',
         'manager': 'exitManager'}
# Frozen functions and classes that are not functions of the type `Hlp`: where they are.
FROZEN = {
    'Core.session': 'attribute, section 9', 'Core.__enter__': 'context manager, section 3', 'Core.__exit__': 'context manager, section 3',
    'ToeplitzHash': 'class, section 8, and method `tag`, section 7', 'Profile': 'the attributes of `PILOT_6`, compared by this script',
    'control_block': 'called by `_ticket`: inside `Crypto.ticket`', 'receipt_shape': 'called by the receipt functions: sizes inside `Crypto`',
    '_guard': None,
}
SPARE = {
    'raw_kept': '`Endpoint._kept` with the weaker conclusion `Post`, a corollary of `raw_keptSame`. The only caller, `Endpoint._live`, needs the '
                'stronger one: nothing has changed.',
    'raw_anchored': '`Endpoint._anchored` of an endpoint that is open. The only call that is no part of `Endpoint._step` is in `Endpoint.open`, on an object '
                    'that is not complete yet (`raw_anchored_new`); for `_step` there is a lemma in `proofs/BCRun/Step.lean`.',
    'raw_spendStart': '`Endpoint._spend_start` with the weaker conclusion `Post`, a corollary of `raw_spendStartMore`. The only caller, '
                      '`Endpoint.start`, needs that the store is still the same open one.',
    'raw_fence': '`Core.fence` with the free decision about the change count, as the translation has it: the case `Host.choice` of `raw_fenceAs`. '
                 'The only caller, `Controller.settle`, is proved for any program in the place of that decision (`raw_ctlSettleAs`), because '
                 '`step_counted` needs the program that always says "yes".',
}
DECORATORS = {
    'guard': ('`@_guard`', None),
    'manager': ('`@contextmanager`', '`callFn` gives an object that has not started; see the context managers.'),
    'classmethod': ('`@classmethod`', '`methodV` passes the class as the first argument.'),
    'staticmethod': ('`@staticmethod`', '`methodV` and `attrV` pass no first argument.'),
    'init': ('`__init__`', '`construct` puts a new object without attributes on the heap and runs the captured body with it.'),
}

# What the machine does itself, without a primitive (`PyBC.Ops`, Eval.lean).
MACHINE = {
    'opc': 'Sum, product and power of two integers that are not negative. In-place operators go to the primitive.',
    'truthOf': 'The truth value of `None`, `True` and `False`.',
    'is_': '`is` if one side is `None`.',
    'unpackOf': 'Unpacking a tuple of the right length without a star.',
}

# Definitions that the run of the bytecode shares with the runtime of the translation. What they say
# holds on both sides by definition: no theorem would notice a mistake in them.
SHARED = {
    'Env.fault': 'The next decision of the surroundings is the head of the list, `none` if the list is empty.',
    'Part.restore': 'What a rollback puts back: the whole database of the transaction, nothing of the others.',
    'put': 'A new value at one place of a family.',
    'New.blank': 'The store after `CREATE TABLE config`: every field zero or empty until a statement writes it.',
    'Handle.blank': 'The empty memory in the field `World.handle`; the run of the bytecode does not read it.',
    'dictGet': 'The row of a table with a given key.',
    'dictPop': 'A table without the row of a given key.',
    'long': 'Eight bytes of a label, big endian.',
    'number': 'A number from bytes, big endian.',
    'xorBytes': 'Bytewise exclusive or, up to the shorter argument; `helper` refuses different lengths before.',
    'Bytes': 'Lists of bytes.', 'Table': 'Lists of pairs of a name and bytes.', 'KeyId': 'Three numbers.',
    'Call': 'A command with its surroundings.',
}
SHARED_TYPES = """Batch Boot Command Control Crypto Device Env Fault Handle Handover Loose Material Opening Part Policy
Position Recovered Ref Request Role Shown SiteRow Store World""".split()

# What `World` does not contain: the thing, and why the program does not notice.
WORLD = (
    ('A policy file whose tables are not committed',
     '`provision_pair` makes `policy.sqlite` and fills it in one transaction. If it stops in between (operations %(first)d to %(last)d of the %(boot)d '
     'that the model counts from 0), the file is there without a table. `World.policy` is `none`, as without a file. Only '
     '`Controller.__init__` looks at it, and there the difference can be seen: the first row of the last table of this section. No command repairs such a pair, in the program and in the model.'),
    ('The columns `identifiers` and `digest` of `transition`',
     'They come back as `unknown` values, and any use of such a value but passing it on would end in `wrong`; '
     '`never_wrong` excludes that.'),
    ('The column `new_anchor` of `transition` and of `intent`',
     'The contract takes a row only if its anchor belongs to its store, otherwise it has no meaning; `never_wrong` excludes that.'),
    ('The options `anchor`, `strict`, `status`, `control`, `whole_batches`, the name of the profile, the direction',
     'They are constants of the contract. A statement that writes another value has no meaning; `never_wrong` excludes that.'),
    ('The tables `outbox`, `inbox`, `supplied`, `grants`, `stream_repairs`',
     'No statement of a captured function but their `CREATE TABLE` names them (checked by this script).'),
    ('The columns `consumed`, `published` and `digest` of `config`',
     '`provision` writes 0, 0 and NULL. The methods for records and blocks use them; no captured function calls one of these, and no statement of a '
     'captured function but the `CREATE TABLE` names the columns (checked by this script). `INSERT INTO config` gives its values by position.'),
    ('The difference between a missing and an empty table',
     'Three tables of a store can be missing (checked by this script): `intent` and `transition` are made after it, and `opening` is made with it, but '
     'only in the new store of the sender, which waits for a receipt. The model lists all three, and one that is missing has no row there. '
     '`_sweep` and the frozen `_record` return if their table is missing; in the model the next statement finds no row, and they return the '
     'same. The frozen functions are one operation all the same. `_sweep` of a store without `intent` takes two decisions more in the model, for the row and for '
     '`_record`: the constructor of a new pair takes %(construct)s decisions, in the model %(model)d. So a real run corresponds to a run of the '
     'model with two decisions `none` more at this place; the runs with the real `_tables` check this. `open_with_receipt` and the frozen '
     '`peek` ask for `opening`: `Controller.rotate` calls `open_with_receipt` only on the new store of the sender, which has the table, and `peek` '
     'gives the same answer in one operation. The other statements on `intent` and `transition` come after their `CREATE TABLE IF NOT '
     'EXISTS`. That these are all places was read, not proved.'),
    ('A final store file whose transaction was not committed (`createFile`, `unlinkFile`)',
     'Only `provision_pair` makes a store under a final name. The directory was new, the row of `binding` is written last, and '
     '`Controller.__init__` reads it before it opens a store. So nobody looks at such a file. This was read, not proved.'),
    ('The directory of the pair, its rights, other files in it',
     '`mkdir` is one decision without another effect. No history has a second `provision_pair`, which would fail there. `_publish_mark` writes '
     'a temporary file with a random name first (`delete=False`). If the process is lost before `os.replace`, or this call fails, the file stays; it holds '
     'an identity and a mark, and nobody reads or deletes it.'),
    ('Other pairs in the registry',
     'Not covered: `Option SiteRow` holds one pair, and every history starts with an empty registry. Python refuses a second pair '
     'whose labels overlap.'),
    ('Two hard links as one file',
     'Between the two steps of `move_once` the final and the staging name are one file; the model has two equal copies. They '
     'could differ only if somebody wrote through one name. `Controller.rotate` opens the new stores after `_finish` has returned '
     'for both, and then no staging name is left. This was read, not proved.'),
    ('A failure of `ROLLBACK`, of `close()`, and of a query after its first row',
     'They take no decision. A query takes one, at `execute`; at `fetchone` and in a loop over a cursor CPython steps the statement again, and the '
     'model does not. That these do not fail is trusted; for a real failure nothing is known.'),
)

# The column of a table (or the option) and the field that keeps it, or why there is none.
KEY, CONST = 'the key of the only row', 'constant of the contract'
LEFT = 'not in `World`, see above'
COLUMNS = {
    ('store', 'config'): {
        'id': KEY, 'profile': CONST, 'role': 'Store.role', 'direction': CONST, 'generation': 'Store.generation', 'round_key': 'Device.roundKey',
        'data_key': 'Device.dataKey', 'session': 'Device.label', 'consumed': LEFT, 'published': LEFT, 'digest': LEFT},
    ('store', 'options'): {
        'anchor': CONST, 'mark': 'Store.mark', 'strict': CONST, 'status': CONST, 'closed': 'Device.closed', 'locked': 'Device.locked',
        'abandoned': 'Device.abandoned', 'control': CONST, 'depth': 'Device.depth', 'released': 'Device.released', 'whole_batches': CONST,
        'stream_phase': 'Device.phase', 'outstanding': 'Device.outstanding', 'session_cap': 'Device.sessionCap',
        'last_accepted': 'Device.floor', 'max_starts': 'Device.startCap', 'starts': 'Device.starts'},
    ('store', 'limits'): {'id': KEY, 'max_checks': 'Device.checkCap', 'max_answers': 'Device.answerCap', 'checks': 'Device.checks',
                          'answers': 'Device.answers'},
    ('store', 'masks'): dict.fromkeys(('name', 'value'), 'Device.masks'),
    ('store', 'chunks'): dict.fromkeys(('name', 'value'), 'Device.chunks'),
    ('store', 'recovery'): dict.fromkeys(('name', 'first', 'second'), 'Device.recovery'),
    ('store', 'stream_identity'): {'id': KEY, 'identity': 'Store.identity'},
    ('store', 'opening'): {'id': KEY, 'key': 'Opening.key', 'masks': 'Opening.masks', 'old_session': 'Opening.old', 'attempts_left': 'Opening.left'},
    ('store', 'intent'): {'id': KEY, 'new_store': 'Store.intent', 'new_anchor': LEFT},
    ('store', 'transition'): {
        'id': KEY, 'role': 'Handover.issuer', 'new_session': 'Handover.next', 'identifiers': LEFT, 'document': 'Handover.document', 'digest': LEFT,
        'new_store': 'Handover.place', 'new_anchor': LEFT},
    ('store', 'outbox'): dict.fromkeys(('seq', 'last', 'frame'), LEFT),
    ('store', 'inbox'): dict.fromkeys(('seq', 'last', 'body'), LEFT),
    ('store', 'supplied'): dict.fromkeys(('name', 'part', 'value'), LEFT),
    ('store', 'grants'): dict.fromkeys(('name', 'frame'), LEFT),
    ('store', 'stream_repairs'): dict.fromkeys(('seq', 'target'), LEFT),
    ('policy', 'binding'): {
        'id': KEY, 'pair': 'Policy.pair', 'client': 'Policy.client', 'purpose': 'Policy.purpose', 'epoch': 'Policy.epoch', 'serial': 'Policy.serial',
        'revoked': 'Policy.revoked', 'label': 'Policy.label', 'sender': 'Policy.left', 'receiver': 'Policy.right'},
    ('policy', 'checkpoint'): {'id': KEY, 'sender': 'Policy.sender', 'receiver': 'Policy.receiver'},
    ('policy', 'history'): {'id': KEY, 'prior': 'Policy.prior', 'pending': 'Policy.pending'},
    ('site', 'ranges'): {
        'pair': 'SiteRow.pair', 'low': 'SiteRow.low', 'high': 'SiteRow.high', 'epoch': 'SiteRow.epoch', 'serial': 'SiteRow.serial',
        'sender': 'SiteRow.sender', 'receiver': 'SiteRow.receiver', 'revoked': 'SiteRow.revoked', 'owner': 'SiteRow.owner', 'stamp': 'SiteRow.stamp'},
    ('site', 'spent'): {'pair': 'SiteRow.pair', 'epoch': 'SiteRow.spent', 'name': 'SiteRow.spent'},
}
# Fields that hold a whole record or a file, and those that the bytecode does not use.
WHOLE = {'Device.opening': '`opening`', 'Device.record': '`transition`', 'Store.dev': 'the store',
         'World.store': 'final stores', 'World.anchor': 'final anchor files, as identity and mark', 'World.staged': 'stores under staging names',
         'World.stagedAnchor': 'anchor files under staging names', 'World.policy': 'the policy file', 'World.site': 'the registry',
         'World.handle': 'not used by the bytecode', 'World.ctl': 'not used by the bytecode'}

# The last run of `check_bytecode.py --sweep`, copied by hand: the date, the lost processes, the constructors run once more with the
# decisions of the program, and for every command its operations without a failure, the failures, scripts and commands.
SWEEP = ('2026-12-22', 1423, 20, (
    ('provision', 152, 344, 344, 688),
    ('construct', 83, 188, 16, 994),
    ('start', 79, 178, 22, 998),
    ('receive', 90, 200, 70, 1968),
    ('receive again', 83, 186, 186, 2503),
    ('recover', 74, 166, 55, 1691),
    ('recover again', 67, 150, 150, 2325),
    ('finish', 61, 138, 115, 1667),
    ('release', 118, 264, 28, 1730),
    ('settle', 102, 230, 132, 4338),
    ('revoke', 8, 20, 20, 120),
    ('offer', 169, 384, 196, 8734),
    ('rotate', 327, 742, 387, 16617),))

# Contracts that answer where CPython or SQLite does something else: the case, there, here, why it does not happen or what follows.
DEVIATIONS = (
    ('`sqlite3.connect` with `mode=rw` on a policy file whose tables are not committed',
     'opens it; the constructor runs its two pragmas and fails in `_row` with "no such table": four decisions',
     '`sqlite3.OperationalError` at once: one decision',
     'It happens, see the first row of this section. If none of the four operations fails, both end alike, with an exception and without a change. If '
     'the second, third or fourth one fails or loses the process, the program ends with that, and the model has ended before. Still, for every run of the program '
     'there is one of the model with the same ends, results and files: this decision hits the first operation of the constructor instead, '
     'that is, the decisions `none` before it are left out of the list. The theorems speak about all lists of decisions. A history without a failure does '
     'not come here. The runs check both: with the same decisions %(bare)d constructors differ exactly in this way, and '
     'with the shifted list nothing differs.'),
    ('A second `INSERT` with `id=1` into `config`, `limits`, `opening`, `history`, `stream_identity`',
     '`sqlite3.IntegrityError`', 'the new row replaces the old one',
     'Only `provision` and `provision_pair` contain these statements (checked by this script), each once in the first transaction '
     'on a new file.'),
    ('A second `CREATE TABLE` without `IF NOT EXISTS`', '`sqlite3.OperationalError`', 'no effect', 'As the previous one.'),
    ('`rowcount` after `CREATE TABLE`', '-1', '0',
     'No function that reads `rowcount` contains a `CREATE TABLE` (checked by this script).'),
    ('`Path.samefile` of two files with equal contents', 'false', 'true',
     'See the hard links above. The runs have reached this line %(same)d times, always with one file under two names.'),
    ('`Path.exists` after an error that CPython takes for "no such file" (`ENOTDIR`, `EBADF`, `ELOOP`, on Windows also 21, 123 and 1921)', 'false',
     '`OSError`, or the true answer', 'Not excluded: for a file that is there and cannot be looked at for one of these reasons nothing is known. Every other error '
     'raises `OSError` in both.'),
    ('`strip` of a client or purpose of blanks alone', 'an empty string, so `provision_pair` raises `ValueError`',
     'the string itself, which counts as true',
     'Not excluded: such a name is outside the model. The numbers from 1 on stand for names that are not blank.'),
    ('`secrets.token_bytes(n)`', '`n` bytes', 'the next coin of the surroundings with any length',
     '`Endpoint.start` checks the length and refuses; `provision_pair` passes the seed on to `provision`, which checks it. So the model '
     'has more behaviours, not fewer.'),
    ('`secrets.token_hex(n)`', '`2n` digits', 'the next token; no meaning if `n` is not 16 or 32',
     'The program asks for these two lengths only, and it only compares and stores tokens.'),
    ('`is` between two objects neither of which is `None`', 'identity', 'true for equal `True`, `False` and classes, otherwise false, never `wrong`',
     'The right side is `None`, `True`, `False` or a class at every `IS_OP` (`identity_tests` in `scripts/bytecode_dump.py`).'),
    ('The first rows of an `executemany` that fails later', 'they stay until the rollback', 'none of them is there',
     'The exception leaves the transaction, and `transaction` rolls back.'),
    ('`commit()` without a transaction', 'no effect', 'no meaning', 'Stricter than Python; `never_wrong` excludes it.'),
    ('The unlink of an uncommitted final store', 'the file is gone', 'nothing changes', 'See the uncommitted final file above.'),
)

MISSING = [
    'Arguments of other types than those that a command takes, except as one opaque object (`foreign`). In particular a list '
    'of frames for `receive`, which Python accepts like a tuple, and subclasses of `bytes` and `tuple`.',
    'Everything inside a primitive: the C code of CPython and of its built-in types, `sqlite3` and SQLite, the file '
    'system. A row of this document is a contract, not a proof about that code.',
    'That the instruction semantics of `PyBC.Machine` is the one of CPython 3.13.14. It is a definition; the runs '
    'compare its results with the interpreter.',
    'Specialized and instrumented instructions, tracing, profiling, signals, `KeyboardInterrupt`, `MemoryError`, the '
    'recursion limit, threads, reference counts and finalizers. A process can be lost at a decision of the '
    'surroundings, not between two instructions; between two decisions nothing changes in the files that `World` holds.',
    'The text of exceptions, their cause, context and traceback.',
    'Another program that opens the same files while a command runs, and files changed between two commands.',
    'Running time, and everything that an observer of the machine sees besides results and files.',
    'The physical durability of a committed transaction, of a flushed file and of a new directory entry.',
]


# ---------------------------------------------------------------------------------------------
# Facts

def facts():
    r = subprocess.run(['lake', 'env', 'lean', 'scripts/BytecodeAccount.lean'], cwd=ROOT, capture_output=True,
                       text=True, encoding='utf8')
    need(r.returncode == 0, 'BytecodeAccount.lean: ' + (r.stdout + r.stderr)[-600:])
    out = defaultdict(list)
    for line in r.stdout.splitlines():
        kind, *rest = line.split('\t')
        out[kind].append(rest)
    return out


def measure(folder):
    """The sets of runs; each one also compares every result and file with CPython."""
    if folder is None:
        return []
    out = []
    for name, options in RUNS:
        path = folder / (name + '.json')
        if not path.exists():
            r = subprocess.run([sys.executable, '-B', 'pilot/check_bytecode.py', '--uses', str(path), *options, *JOBS],
                               cwd=ROOT, capture_output=True, text=True, encoding='utf8')
            need(r.returncode == 0, 'check_bytecode.py: ' + (r.stdout + r.stderr)[-600:])
            print(r.stdout, end='')
        out.append(json.loads(path.read_text(encoding='ascii')))
    return out


def plus(ns):
    return ' + '.join(map(str, ns))


def resolve(path):
    parts = path.split('.')
    for k in range(len(parts), 0, -1):
        try:
            ob = importlib.import_module('.'.join(parts[:k]))
        except ImportError:
            continue
        for x in parts[k:]:
            ob = inspect.getattr_static(ob, x) if inspect.isclass(ob) else getattr(ob, x)
        return ob
    ob = builtins
    for x in parts:
        ob = getattr(ob, x)
    return ob


def bare(ob):
    return getattr(ob, '__func__', ob)


class Account:
    def __init__(self, folder):
        dump.check_interpreter()
        self.listed = list(dump.listed())
        need([x[0] for x in self.listed if x[2].__code__.co_name == 'guarded'] == ['guarded'] and len(self.listed) == 82,
             '81 functions and `guarded`')
        self.fact = facts()
        self.runs = measure(folder)
        self.lines = []
        self.idle = []          # primitives that no run exercises
        self.checks = []        # comparisons with the interpreter
        self.source = {p.name: p.read_text(encoding='utf8') for p in (ROOT / 'proofs/BCRun').glob('*.lean')}
        self.ctor = defaultdict(list)
        for kind, name in self.fact['CTOR']:
            self.ctor[kind].append(name)
        self.uses = [self.parse(r['uses']) for r in self.runs]
        # code objects: (name, parent, code), by function
        self.objects = {}
        for name, node, ob, s, imp in self.listed:
            self.objects[name] = dump.function(name, node, ob.__code__)[0]
        self.codes = [c for xs in self.objects.values() for _, _, c in xs]
        need(len(self.codes) == 110, '110 code objects')

    @staticmethod
    def parse(uses):
        out = defaultdict(Counter)
        for key, n in uses.items():
            name, args, outcome = key.split('\t')
            out[name][args, outcome] += n
        return out

    # -- text

    def say(self, *xs):
        self.lines += xs

    def table(self, head, rows):
        self.say('', '| ' + ' | '.join(head) + ' |', '|' + ' --- |' * len(head))
        self.say(*('| ' + ' | '.join(str(x).replace('|', '\\|') for x in r) + ' |' for r in rows), '')

    def total(self, names):
        """Uses, sorts of arguments and outcomes of the primitives with these names, in every set of runs."""
        both = [Counter() for _ in RUNS]
        for i, u in enumerate(self.uses):
            for name in names:
                both[i].update(u.get(name, {}))
        return both

    def used(self, what, names, arms=(), note=''):
        """The cell that says how the runs exercise a primitive."""
        both = self.total(names)
        ns = [sum(x.values()) for x in both]
        if not any(ns):
            self.idle.append((what, note))
            return '**not exercised**'
        out = Counter()
        for x in both:
            for (_, o), n in x.items():
                out[o] += n
        text = plus(ns)
        odd = {o: n for o, n in out.items() if o not in ('ok', 'true', 'false', 'end')}
        if odd:
            text += '; ' + ', '.join('%s %d' % (o.replace('raises ', '').replace('lost', 'process lost'), n)
                                     for o, n in sorted(odd.items()))
        idle = [p for p, hit in self.reached(arms, both) if not hit]
        if idle:
            self.idle.append((what, 'only the case ' + ', '.join('`%s`' % p for p in idle)))
            text += '; never with ' + ', '.join('`%s`' % p for p in idle)
        return text

    @staticmethod
    def reached(arms, both):
        """Which cases of a contract the arguments of the runs have met."""
        shapes = {args for x in both for args, _ in x}
        left, out = set(shapes), []
        for text, rx in arms:
            hit = {s for s in left if re.fullmatch(rx, s)}
            left -= hit
            out.append((text, bool(hit)))
        return out

    # -- cases of a definition

    def body(self, name, file=None):
        """The text of a definition, up to the next one."""
        for f, t in self.source.items():
            if file in (None, f):
                m = re.search(r'^(?:partial )?def %s\b.*?(?=^(?:/--|def|theorem|partial def|section|end|variable|abbrev|namespace)\b|^/-|\Z)' % re.escape(name),
                              t, re.M | re.S)
                if m:
                    return f, m.group()
        raise dump.Refuse('no definition ' + name)

    def arms(self, name, file, indent, key):
        """The cases `| .key, pattern => ` of a match, as (pattern, regular expression for the sorts)."""
        _, t = self.body(name, file)
        out = []
        for m in re.finditer(r'^ {%d}\| \.%s, (.+?) =>' % (indent, re.escape(key)), t, re.M):
            out.append((m.group(1), sorts(m.group(1))))
        return out

    # -- the parts of the document

    def bodies(self):
        raw, users, same = defaultdict(list), defaultdict(list), {}
        for name, mod, reach, *fns in self.fact['RAW']:
            for f in fns:
                raw[f].append((name, reach == 'true'))
        for th, kind, name, what, reach in self.fact['USER']:
            users[th[:-5]].append((kind, name, what, reach == 'true'))
        for th, src, code, reach in self.fact['SAME']:
            need((src, code) == (th[:-5] + '_src', th[:-5] + '_code'), 'names of ' + th)
            same[th[:-5]] = reach == 'true'
        names = {nm for xs in self.objects.values() for nm, _, _ in xs}
        need(set(same) == names - {'guarded'}, 'theorems about the code objects: %s' % sorted(set(same) ^ names))
        more = {n: reach == 'true' for n, reach, axioms in self.fact['THEOREM']}
        need(all(set(a.split()) <= AXIOMS for _, _, a in self.fact['THEOREM']), 'axioms')
        need(self.ctor['Fn'] == [x[0] for x in self.listed], 'the type Fn')
        done = [r['executed'] for r in self.runs]

        def run(nm):
            n = done[0][nm][1]
            need(all(d[nm][1] == n for d in done), 'instructions of ' + nm)
            ns = [d[nm][0] for d in done]
            if not any(ns):
                self.idle.append(('code object `%s`' % nm, 'no instruction executed'))
            return n, ', '.join(map(str, ns)) if any(ns) else '**none**'

        def proofs(nm):
            if nm == 'guarded':
                return [(n, more[n]) for n in ('guarded_run', 'guard_call')]
            ths = [(n, r) for n, r in raw[nm]]
            ths += [(n, r) for k, n, w, r in users[nm] if w == 'theorem' and n not in dict(ths)
                    and (not ths or r and not any(x for _, x in ths))]
            return ths

        def cell(ths):
            return ', '.join('`%s`%s' % (n, '' if r else ' (not used)') for n, r in sorted(ths, key=lambda x: (not x[1], x[0])))

        self.say('## 1. The 81 captured functions and `guarded`', '',
                 'For every function `f`: `f_same` (in `proofs/PyBC/Gen/f.lean`) says that the machine on the captured '
                 'code object and the evaluator on the source tree give the same result and state for every meaning of '
                 'the primitives. The theorems of the next column (`proofs/BCRun`) are about the run of this code object '
                 'with the primitives below; %s depends on each of them that is not marked *not used*. Instructions '
                 'are counted without inline caches and without `EXTENDED_ARG`. The last column is how many of them the '
                 'two sets of runs executed.' % ' and '.join('`%s`' % t for t in THEOREMS[:1]))
        rows, total = [], 0
        for name, node, ob, s, imp in self.listed:
            n, r = run(name)
            total += n
            ths = proofs(name)
            need(any(x for _, x in ths), 'no theorem about the run of ' + name)
            need(name == 'guarded' or same[name], '%s_same is not used' % name)
            rows.append((len(rows) + 1, '`%s`' % Path(s.path).stem, '`%s`' % ob.__code__.co_qualname, n,
                         'none: no tree, section 3' if name == 'guarded' else '`%s_same`' % name,
                         cell(ths), r))
        self.table(('', 'Module', 'Function', 'Instructions', 'Same runs', 'Theorems about the run', 'Executed'), rows)
        idle = {n for n, module, reach, *f in self.fact['RAW'] if reach != 'true' and module.startswith('BCRun.')}
        need(idle == set(SPARE), 'theorems that are not used: %s' % sorted(idle))
        self.say('Theorems that `all_histories` does not use, and why they are there:', '', *('* `%s`: %s' % x for x in SPARE.items()), '')
        self.say('## 2. The 28 nested code objects', '',
                 'Generator expressions and one nested `def`. A generator expression is made by `Ops.call` and starts when a '
                 'consumer takes its values: `any` and `all` (`search`), or `tuple`, `join`, `extend` and '
                 '`executemany` (`collect`). Its code object then runs on the machine like a function (`run f (some i)`). The '
                 'column *Run proved in* names the theorems that use the run of this object.')
        rows = []
        lost = []
        for name, xs in self.objects.items():
            for nm, parent, c in xs[1:]:
                n, r = run(nm)
                total += n
                direct = [(x, reach) for k, x, w, reach in users[nm] if w == 'theorem'] + raw[nm]
                direct = sorted(set(direct))
                by = sorted({x for k, x, w, reach in users[nm] if k == 'direct' and w != 'theorem'})
                if not direct:
                    need(not same[nm] and r == '**none**', 'no theorem about the run of ' + nm)
                    lost.append(nm)
                what = 'generator expression' if c.co_name == '<genexpr>' else '`def %s`' % c.co_name
                rows.append((len(rows) + 1, '`%s`' % nm, '`%s`' % parent, what, c.co_firstlineno, n, '`%s_same`' % nm,
                             (cell(direct) + (' (by `%s`)' % '`, `'.join(by) if by else '')) if direct else
                             'none: it never starts, see below', r))
        need(len(rows) == 28, '28 nested code objects')
        need(lost == ['Endpoint_start_1'], 'nested objects without a run: %s' % lost)
        self.table(('', 'Code object', 'Parent', 'What', 'Line', 'Instructions', 'Same runs', 'Run proved in', 'Executed'), rows)
        self.say('`Endpoint_start_1` belongs to the branch of `Endpoint.start` for profiles that are not `veiled`. '
                 '`raw_start` proves the run of `Endpoint.start` in every state that represents a store, and this proof '
                 'does not need the run of the nested object, because `PILOT_6.veiled` is true.')
        a = [sum(d[nm][0] for nm in names) for d in done]
        self.say('', 'Together %d instructions in 110 code objects; the two sets of runs executed %s of them.' % (
            total, ', '.join(map(str, a))), '')
        self.summary = total, a

    def wrappers(self):
        self.say('## 3. Wrappers', '', '### The five wrappers and the other decorators', '',
                 'Five commands of the controller are wrapped by `@_guard`. ' + self.guard())
        marks = {'guard': 1, 'manager': 2, 'classmethod': 3, 'staticmethod': 4, 'init': 5, 'star': 6}
        deco = {name: next((k for k, v in marks.items() if v == int(n)), None) for name, _, n, _ in self.fact['DECO']}
        self.say('', 'The other decorators and `__init__`, by hand in Call.lean and Prim.lean:', '')
        self.say(*('* %s: %s' % x for k, x in DECORATORS.items() if k != 'guard'))
        rows, seen = [], Counter()
        made = {'Endpoint_open': 'Store', 'Core_open': 'Core'}
        for kind, (py, _) in DECORATORS.items():
            for name, node, ob, s, imp in self.listed:
                if deco[name] != kind:
                    continue
                seen[kind] += 1
                what = 'wrapper of `%s`' % ob.__qualname__
                if kind == 'guard':
                    run = self.commands_of(name)
                elif kind == 'manager':
                    run = plus([sum(k for (a, _), k in u['enter'].items() if a == 'manager') for u in self.uses])
                elif name == 'Controller_open':
                    run = self.kinds('construct')
                else:
                    keys = ['class ' + made[name] + x for x in ('', ' with keywords', ' with an argument tuple')
                            ] if name in made else ['captured ' + name]
                    run = self.used(what, keys)
                rows.append((py, '`%s`' % ob.__qualname__, run))
        need([n for n, d in deco.items() if d == 'star'] == ['guarded'], 'the kind `star`')
        need(seen['guard'] == 5 and sum(seen.values()) == sum(d not in (None, 'star') for d in deco.values()), 'decorators')
        self.table(('Wrapper', 'Function', 'Runs'), rows)
        self.say('### Context managers', '',
                 '`enterV` and `exitV` in Call.lean. The runs count entries, ends without and with an exception of the block.')
        rows = []
        for name, (sort, where, kind, text) in WRAPPERS.items():
            n = [0, 0, 0]
            for u in self.uses:
                n[0] += sum(k for (a, _), k in u['enter'].items() if a == sort)
                n[1] += sum(u['exit ' + EXITS[sort]].values())
                n[2] += sum(k for (a, _), k in u['op exitExc'].items() if a.split(' ')[0] == EXITS[sort])
            for what, k in zip(('entry', 'end without an exception', 'end with an exception'), n):
                if k == 0:
                    self.idle.append(('context manager `%s`' % name, what))
            rows.append(('`%s`' % name, kind, where, text, '%d; %d; %s' % (n[0], n[1], n[2] or '**0**')))
        _, t = self.body('enterV', 'Call.lean')
        sorts_ = {'manager', 'txn', 'closing', 'newFile'}
        need(set(re.findall(r'^  \| \.obj \(?\.(\w+)', t, re.M)) - {'ref'} == sorts_ and
             set(re.findall(r'\.inst \.(\w+)', t)) == {'Core'} and
             sorted(w[0] for w in WRAPPERS.values()) == sorted(sorts_ | {'ref:Core'}), 'the cases of enterV')
        self.table(('Context manager', 'Python', 'Lean', 'What is trusted', 'Runs'), rows)

    def guard(self):
        """The case `.guard` of `callFn` runs the captured code object `guarded` and nothing else."""
        need(re.search(r'\| \.guard => callGuarded run f args kw s\n', self.body('callFn', 'Call.lean')[1]) and
             'run .guarded none noYield' in self.body('callGuarded', 'Call.lean')[1], 'the wrapper `_guard` in Call.lean')
        return GUARD

    def kinds(self, key):
        out = []
        for r in self.runs:
            out.append(', '.join('%s %d' % (k.split(' ')[1], n) for k, n in r['kinds'].items() if k.split(' ')[0] == key))
        need(any(out), 'command ' + key)
        return ' + '.join(x or 'none' for x in out)

    def commands_of(self, name):
        return self.kinds({'Controller_recoverPrefix': 'recover'}.get(name, name.split('_')[1]))

    def instructions(self):
        self.say('## 4. Instructions', '',
                 '`Code.micros` in `proofs/PyBC/Machine.lean` gives the meaning of an instruction. The number is the opcode '
                 'of CPython 3.13. *In the code*: how often the instruction occurs in the 110 code objects; *executed*: how '
                 'many of these places the two sets of runs reached.')
        t = (ROOT / 'proofs/PyBC/Machine.lean').read_text(encoding='utf8')
        t = t[t.index('def Code.micros'):t.index('def Code.decode')]
        known = {int(x) for m in re.finditer(r'^  \| (\d+(?: \| \d+)*) =>', t, re.M) for x in m.group(1).split(' | ')}
        name = {v: k for k, v in dis.opmap.items()}
        need(known <= set(name), 'opcodes')
        count = Counter(i.opname for c in self.codes for i in dis.get_instructions(c, adaptive=False))
        prefix, loops = count.pop('EXTENDED_ARG'), count.pop('END_FOR')
        seen = 0
        for c in self.codes:
            ins = [i for i in dis.get_instructions(c, adaptive=False) if i.opname != 'EXTENDED_ARG']
            at = {i.offset: k for k, i in enumerate(ins)}
            ends = {at[i.argval] for i in ins if i.opname == 'FOR_ITER'}
            need(ends == {k for k, i in enumerate(ins) if i.opname == 'END_FOR'} and all(
                ins[k+1].opname == 'POP_TOP' and ins[k-1].opname in ('JUMP_BACKWARD', 'RETURN_VALUE', 'RETURN_CONST', 'RERAISE',
                                                                     'JUMP_FORWARD', 'RAISE_VARARGS') for k in ends), 'the ends of the loops')
            seen += len(ends)
        need(seen == loops, 'END_FOR')
        need({dis.opmap[x] for x in count} <= known, 'opcode without a meaning: %s' % (
            sorted(x for x in count if dis.opmap[x] not in known)))
        rows = []
        for op in sorted(known, key=lambda op: name[op]):
            nm = name[op]
            e = [r['opcodes'].get(nm, 0) for r in self.runs]
            if not any(e):
                self.idle.append(('instruction `%s`' % nm, 'in the code %d times' % count[nm]))
            rows.append(('`%s`' % nm, op, count[nm], ', '.join(map(str, e)) if any(e) else '**not exercised**'))
        self.table(('Instruction', 'Number', 'In the code', 'Executed'), rows)
        rest = sorted(x for x, v in dis.opmap.items() if v not in known and x not in ('EXTENDED_ARG', 'END_FOR'))
        plain = [x for x in rest if not x.startswith('INSTRUMENTED_') and x in dis.opname and dis.opmap[x] < 256
                 and x not in getattr(dis, '_specialized_opmap', {})]
        self.say('`EXTENDED_ARG` (%d times) is part of the next instruction (`Code.fetch`). `END_FOR` (%d times) and the `POP_TOP` after '
                 'it are never executed: `FOR_ITER` skips both at the end of a loop, in CPython 3.13 as in the machine, and no other '
                 'instruction leads there (checked). The machine gives no meaning to the other '
                 'instructions of this version; a frame that meets one is stuck and the run ends as `diverges`. None of them '
                 'occurs in the captured code: %s, and the specialized and instrumented forms.' % (
                     prefix, loops, ', '.join('`%s`' % x for x in plain)), '')

    def operations(self):
        names = [x for x in self.ctor['Op'] + self.ctor['Test']] + [x for x, in self.fact['OPS'] if x not in ('op', 'test')]
        need(set(names) == set(OPERATIONS), 'rows of the operations: %s' % sorted(set(names) ^ set(OPERATIONS)))
        self.say('## 5. Primitives of the machine', '',
                 'The constructors of `PyBC.Op` and `PyBC.Test` and the other fields of `PyBC.Ops`, with the definitions of '
                 '`prims` (Call.lean, Prim.lean). *Runs*: uses in the two sets of runs; then '
                 'the exceptions and lost processes among the outcomes.')
        every = set().union(*self.uses)
        kw, tup = ' with keywords', ' with an argument tuple'
        call = {k for k in every if k.split(' ')[0] in ('hlp', 'mth', 'class', 'captured', 'raw', 'nested', 'exit', 'sql')}
        group = {'global': 'global ', 'attr': 'attr ', 'storeAttr': 'storeAttr ', 'binary': 'binary ', 'compare': 'compare ',
                 'method': 'method ', 'setFunAttr': 'op setFunAttr ', 'unpack': 'unpack', 'next': 'next', 'enter': 'enter'}
        rows = []
        for x in names:
            where, text = OPERATIONS[x]
            f, _ = self.body(where)
            if x in ('same', 'newCell', 'cellGet', 'cellSet'):
                e = [r['opcodes'].get(OPCODE_OF[x], 0) for r in self.runs]
                need(any(e), x)
                run = '`%s` executed at %s places' % (OPCODE_OF[x], ', '.join(map(str, e)))
            else:
                keys = ([k for k in every if k.startswith(group[x])] if x in group else
                        [k for k in call if k.endswith(kw)] if x == 'callKw' else
                        [k for k in call if k.endswith(tup)] if x == 'callEx' else
                        [k for k in call if not k.endswith((kw, tup))] if x == 'call' else
                        ['test ' + x] if x in self.ctor['Test'] else ['op ' + x])
                run = self.used('operation `%s`' % x, keys)
            rows.append(('`%s`' % x, '`%s` (%s)' % (where, f), text, run))
        self.table(('Primitive', 'Lean', 'What is trusted', 'Runs'), rows)
        self.say('The model does not take the elements of a set in the order of CPython. In the runs a set was an argument only '
                 'of: %s.' % ', '.join('`%s`' % x for x in self.sets()), '')
        ev = (ROOT / 'proofs/PyBC/Eval.lean').read_text(encoding='utf8')
        fields = set(re.findall(r'^  (\w+) :', re.search(r'^structure Ops .*?\n\n', ev, re.M | re.S).group(0), re.M))
        machine = (ROOT / 'proofs/PyBC/Machine.lean').read_text(encoding='utf8')
        need(set(re.findall(r'\bO\.(\w+)', machine)) - fields == set(MACHINE), 'the operations of the machine itself')
        self.say('The machine does some operations itself, without a primitive (Eval.lean):', '')
        self.say(*('* `Ops.%s`: %s' % x for x in MACHINE.items()), '')
        self.operators()

    def sets(self):
        out = sorted({k for u in self.uses for k, c in u.items() for a, _ in c if 'ref:set' in a.split(' ')})
        allowed = {'hlp len', 'hlp sorted', 'op setAdd', 'test contains'}
        need(set(out) <= allowed, 'a set is used by %s' % sorted(set(out) - allowed))
        return out

    def operators(self):
        self.say('### Operators', '', '`binaryV` and `compareV` in Prim.lean. Integers are exact. *Arguments*: the sorts that the runs have used.')
        rows = []
        _, t = self.body('binaryV', 'Prim.lean')
        for kind, ctor in (('binary', 'BinOp'), ('compare', 'CmpOp')):
            for x in self.ctor[ctor]:
                key = '%s %s' % (kind, x)
                sorts_ = sorted({a for u in self.uses for a, _ in u.get(key, {})})
                arms = self.arms('binaryV', 'Prim.lean', 2, x) if kind == 'binary' else []
                has = bool(arms) or kind == 'binary' and re.search(r'^      \| \.%s =>' % x, t, re.M) or (
                    kind == 'compare' and x in ('lt', 'le', 'eq', 'ne', 'gt', 'ge'))
                if not has:
                    need(not sorts_, key)
                    n = sum(self.occurs(kind, x))
                    note = 'no contract: a use would stick. ' + ('Not in the captured code.' if n == 0 else
                                                                 'In the captured code %d times.' % n)
                    if kind == 'compare':
                        note = 'not a rich comparison: `IS_OP` and `CONTAINS_OP` do it (`same`, `contains`)'
                    else:
                        need(n == 0, 'operator %s has no contract' % x)
                    rows.append(('`%s`' % x, kind, note, '', ''))
                    continue
                if kind == 'binary' and re.search(r'^      \| \.%s =>' % x, t, re.M):
                    arms = arms + [('integers', r'(int|bool|neg) (int|bool|neg)')]
                rows.append(('`%s`' % x, kind, ', '.join('`%s`' % a for a, _ in arms) if arms else
                             'by value; `none` differs from everything else' if x in ('eq', 'ne') else
                             'integers' + ('; bytes in lexicographic order' if x == 'gt' else ''),
                             ', '.join('`%s`' % a for a in sorts_), self.used('operator `%s`' % x, [key], arms,
                                                                             'in the captured code %d times%s' % (
                                                                                 sum(self.occurs(kind, x)), '; the machine itself multiplies integers that '
                                                                                 'are not negative' if x == 'mult' else ''))))
        self.table(('Operator', '', 'Cases of the contract', 'Arguments', 'Runs'), rows)

    BINARY = dict(add='+', sub='-', mult='*', floordiv='//', mod='%', div='/', lshift='<<', rshift='>>', matmul='@',
                  pow='**', xor='^', **{'and': '&', 'or': '|'})
    COMPARE = dict(lt='<', le='<=', eq='==', ne='!=', gt='>', ge='>=')

    def occurs(self, kind, x):
        want = self.BINARY[x] if kind == 'binary' else self.COMPARE.get(x)
        for c in self.codes:
            for i in dis.get_instructions(c, adaptive=False):
                if kind == 'binary' and i.opname == 'BINARY_OP' and i.argrepr in (want, want + '='):
                    yield 1
                if kind == 'compare' and i.opname == 'COMPARE_OP' and i.argrepr.replace('bool(', '').strip(')') == want:
                    yield 1

    def loads(self):
        """For every name: the captured functions that load it as a global name, as an attribute, as a method."""
        class Names(dict):
            def __missing__(self, key):
                return set()

            def add(self, key, name):
                self.setdefault(key, set()).add(name)
        out = {k: Names() for k in ('global', 'attr', 'method', 'store')}
        for name, xs in self.objects.items():
            for _, _, c in xs:
                for i in dis.get_instructions(c, adaptive=False):
                    if i.opname == 'LOAD_GLOBAL':
                        out['global'].add(i.argval, name)
                    elif i.opname == 'LOAD_ATTR':
                        out['method' if i.arg & 1 else 'attr'].add(i.argval, name)
                    elif i.opname == 'STORE_ATTR':
                        out['store'].add(i.argval, name)
        return out

    def names(self):
        """Compare every table of names in Lean with the objects of the interpreter."""
        fns = {x[0]: x[2] for x in self.listed}
        self.load = self.loads()
        mods = {m.__name__: m for m in map(importlib.import_module, (
            'oem_pilot', 'core', 'controller', 'site_ledger', 'stream_rules', 'hashlib', 'hmac', 'os', 'os.path',
            'secrets', 'sqlite3'))}
        mods['os.path'] = os.path
        dicts = {x: getattr(mods['oem_pilot'], x) for x in ('PROFILES', 'ROLE_CODES', 'ROLLOVER_CODES')}
        P = mods['oem_pilot']
        self.alias = defaultdict(set)     # constructor of Hlp -> names under which the program finds it

        def is_(value, ob, name):
            kind, _, rest = value.partition(' ')
            if kind == 'cls':
                ok = resolve(CLASSES[rest][0]) is ob
            elif kind == 'hlp':
                need(rest in HELPERS, 'no row for the function ' + rest)
                ok = bare(resolve(HELPERS[rest][0])) is bare(ob) or rest == 'fromBytes'
                self.alias[rest].add(name.split('.')[-1])
            elif kind == 'fn':
                ok = dump.raw_function(ob) is fns[rest]
            elif kind == 'mod':
                ok = mods.get(rest, dicts.get(rest)) is ob
            elif kind == 'int':
                ok = type(ob) is int and ob == int(rest)
            elif kind == 'bool':
                ok = type(ob) is bool and str(ob).lower() == rest
            elif kind == 'str':
                ok = type(ob) is str and ob == rest
            elif kind == 'bytes':
                ok = type(ob) is bytes and ob == rest.encode()
            elif kind == 'pilot6':
                ok = ob is P.PILOT_6
            elif kind == 'profile':
                ok = isinstance(ob, P.Profile) and ob is not P.PILOT_6
            else:
                ok = False
            need(ok, 'the name %s: Lean says %s, CPython %r' % (name, value, ob))

        table = dict(self.fact['GLOBAL'])
        import host_table
        self.nameless = {x: host_table.UNUSED.get(x) for x in sorted(set(self.load['global']) - set(table))}
        need(all(self.nameless.values()) and not any('global ' + x in u for x in self.nameless for u in self.uses),
             'global names without an entry: %s' % sorted(self.nameless))
        self.globals = {}
        for x, value in table.items():
            homes = sorted({ob.__globals__['__name__'] for name, _, ob, _, _ in self.listed if name in self.load['global'][x]})
            for m in homes or [m for m in ('oem_pilot', 'core', 'controller', 'site_ledger') if x in vars(mods[m])][:1]:
                is_(value, mods[m].__dict__.get(x, getattr(builtins, x, None)), x)
            self.globals[x] = value, homes
        self.checks.append('%d global names' % len(table))
        for m, a, value in self.fact['MODATTR']:
            is_(value, getattr(mods[m], a), m + '.' + a)
        self.checks.append('%d attributes of modules' % len(self.fact['MODATTR']))
        for c, a, value in self.fact['METHOD']:
            is_(value, bare(inspect.getattr_static(resolve(CLASSES[c][0]), a)), a)
        self.checks.append('%d methods of the classes of the program' % len(self.fact['METHOD']))
        for a, value in self.fact['PILOT6']:
            is_(value, getattr(P.PILOT_6, a), 'PILOT_6.' + a)
        self.checks.append('%d attributes of the profile' % len(self.fact['PILOT6']))
        for d in dicts:
            rows = {k: v for n, k, v in self.fact['DICT'] if n == d}
            need(list(rows) == list(dicts[d]), 'keys of ' + d)
            for k, v in rows.items():
                is_(v, dicts[d][k], '%s[%s]' % (d, k))
        self.checks.append('%d entries of constant dictionaries' % len(self.fact['DICT']))
        for c, *fields in self.fact['FIELDS']:
            cls = resolve(CLASSES[c][0])
            need([f.name for f in dataclasses.fields(cls)] == fields and cls.__dataclass_params__.frozen and
                 '__post_init__' not in vars(cls), 'fields of ' + c)
        self.checks.append('the fields of %d frozen dataclasses' % len(self.fact['FIELDS']))
        need(set(self.ctor['Cls']) == set(CLASSES), 'rows of the classes: %s' % sorted(set(self.ctor['Cls']) ^ set(CLASSES)))
        under = {tuple(x) for x in self.fact['UNDER']}
        real = {c: resolve(p) for c, (p, _) in CLASSES.items() if p}
        for c in real:
            for d in real:
                need(((c, d) in under) == issubclass(real[c], real[d]), 'issubclass(%s, %s)' % (c, d))
        self.checks.append('`issubclass` for all pairs of %d classes' % len(real))

    def locked(self):
        import host_table
        import host_ast
        out, known = {}, host_ast.definitions(ROOT)
        for key, (digest, _) in host_table.LOCKED.items():
            need(hashlib.sha256(known[key].encode('utf8')).hexdigest() == digest, 'the text of %s %s has changed' % key)
            out[Path(key[0]).stem + '.' + key[1]] = digest
        return out

    def functions(self):
        need(set(self.ctor['Hlp']) == set(HELPERS), 'rows of the functions: %s' % sorted(set(self.ctor['Hlp']) ^ set(HELPERS)))
        project, library, locked = [], [], self.locked()
        for x in self.ctor['Hlp']:
            py, text = HELPERS[x]
            ob = resolve(py)
            need(self.alias[x] or x == 'fromBytes', 'no name of the program stands for ' + x)
            names = self.alias[x] or {'from_bytes'}
            by = set().union(*(self.load[k][a] for k in ('global', 'attr', 'method') for a in names))
            need(by or x in ('closeCore', 'closeEndpoint'), 'no captured function uses ' + x)
            special = re.search(r'^  \| \.obj \(\.hlp \.%s\) =>' % x, self.body('callV', 'Call.lean')[1], re.M)
            arms = self.arms('helper', 'Prim.lean', 2, x)
            need(special or arms, 'no case of `helper` for ' + x)
            where = 'callV' if special else 'helper'
            arms = [(p[1:-1] if p.startswith('[') and p.endswith(']') else p, r) for p, r in arms] if not special else []
            run = self.used('function `%s`' % py, ['hlp ' + x, 'hlp %s with keywords' % x], arms,
                            'used by ' + self.some(by))
            if x == 'closeEndpoint' or x == 'closeCore':
                n = [sum(u['exit exitCore'].values()) for u in self.uses]
                run += '; and at the end of `with Core(..)`: %s' % plus(n)
            row = ('`%s`' % py, '`.%s`, `%s`' % (x, where), text, len(by), run)
            mod = py.split('.')[0]
            if mod in ('oem_pilot', 'core', 'controller', 'site_ledger', 'stream_rules'):
                need(mod == 'stream_rules' or locked.get(py), 'the text of %s is not frozen' % py)
                size = len(inspect.getsource(bare(getattr(ob, 'fget', ob))).splitlines())
                project.append(row[:1] + (size, '`%s`' % locked[py][:16] if mod != 'stream_rules' else 'generated') + row[1:])
            else:
                library.append(row)
        self.say('## 6. Functions', '',
                 'The constructors of `Hlp`, with their cases in `helper` (Prim.lean) and `callV` (Call.lean).', '',
                 '### Built-in functions and the standard library')
        self.table(('Python', 'Lean', 'What is trusted', 'Users', 'Runs'), library)
        self.say('### Functions of the project that are primitives', '',
                 'These %d functions are Lean text and not bytecode. **Their code objects are not captured, and no theorem speaks about '
                 'them.** Their meaning in Lean was written from the Python text, and it is trusted. A mistake there would be a mistake in '
                 'every theorem about histories. The text is frozen: `scripts/host_table.py` holds the SHA-256 of each (the '
                 'table shows its first 16 digits; this script has compared them), and a change makes the check fail. The rules in '
                 '`pilot/stream_rules.py` are generated from Lean instead. No function is a command of the controller: they '
                 'read one row, format or cut bytes, or do one step on a file. *Lines*: the length of the Python text.' % len(project))
        self.table(('Python', 'Lines', 'Hash of the text', 'Lean', 'What is trusted', 'Users', 'Runs'), project)
        rest = {k.split('.', 1)[1] for k in locked} - {x[0].strip('`').split('.', 1)[1] for x in project}
        need(rest == set(FROZEN), 'frozen functions without a row: %s' % sorted(rest ^ set(FROZEN)))
        self.say('Frozen in the same way and not in the table:')
        self.table(('Python', 'Hash of the text', 'Where'), [
            ('`%s`' % x, '`%s`' % next(h for k, h in locked.items() if k.split('.', 1)[1] == x)[:16],
             FROZEN[x] or 'captured, section 3') for x in sorted(rest)])

    def some(self, by):
        by = sorted(by)
        return ', '.join('`%s`' % x for x in by[:4]) + (' and %d more' % (len(by) - 4) if len(by) > 4 else '')

    def methods(self):
        need(set(self.ctor['Mth']) == set(METHODS) and {m for _, m in self.fact['BUILTIN']} == set(METHODS),
             'rows of the methods: %s' % sorted(set(self.ctor['Mth']) ^ set(METHODS)))
        self.say('## 7. Methods of built-in objects', '',
                 'The constructors of `Mth`, with their cases in `methodCall` (Prim.lean) and `callV` (Call.lean).')
        name = {m: a for a, m in self.fact['BUILTIN']}
        rows = []
        for x in self.ctor['Mth']:
            py, text = METHODS[x]
            for p in py:
                need(callable(resolve(p)) and p.endswith('.' + name[x]), 'the method ' + p)
            by = self.load['method'][name[x]] | self.load['attr'][name[x]]
            need(by, 'no captured function calls ' + x)
            arms = [(p, r) for p, r in self.arms('methodCall', 'Prim.lean', 2, x)]
            special = re.search(r'^    \| \.%s, ' % x, self.body('callV', 'Call.lean')[1], re.M)
            need(arms or special, 'no case for the method ' + x)
            keys = ['mth ' + x, 'mth %s with keywords' % x]
            if x in ('execute', 'executemany'):
                keys, arms = [k for u in self.uses for k in u if k.startswith('sql %s ' % x)], []
                keys = sorted(set(keys))
            rows.append((', '.join('`%s`' % p for p in py), '`.%s`, `%s`' % (x, 'methodCall' if arms or not special else 'callV'),
                         text, len(by), self.used('method `%s`' % py[0], keys, arms, 'used by ' + self.some(by))))
        self.table(('Python', 'Lean', 'What is trusted', 'Users', 'Runs'), rows)

    def classes(self):
        self.say('## 8. Classes and exceptions', '',
                 'The constructors of `Cls`. The relation `Cls.under` was compared with `issubclass` for all pairs. *Made*: '
                 'how often the captured code called the class; *raised*: how often a primitive raised it.')
        under = {tuple(x) for x in self.fact['UNDER']}
        fields = {c for c, *_ in self.fact['FIELDS']}
        _, t = self.body('construct', 'Call.lean')
        raised = Counter()
        for u in self.uses:
            for name, c in u.items():
                if name.split(' ')[0] in ('captured', 'nested', 'op', 'enter', 'exit', 'class'):
                    continue
                for (_, o), n in c.items():
                    if o.startswith('raises '):
                        raised[o[7:]] += n
        rows = []
        for x in self.ctor['Cls']:
            py, text = CLASSES[x]
            exc = (x, 'BaseException') in under
            text = text or (KINDS[0][1] if exc else DATACLASS if x in fields else '')
            need(text, 'no text for the class ' + x)
            loaded = [a for a, (v, _) in self.globals.items() if v == 'cls ' + x]
            made = self.total(['class ' + x, 'class %s with keywords' % x, 'class %s with an argument tuple' % x])
            n = [sum(m.values()) for m in made]
            by = set().union(*(self.load['global'][a] for a in loaded)) if loaded else set()
            arms = [(p[1:-1] if p.startswith('[') else p, r) for p, r in self.arms('construct', 'Call.lean', 4, x)]
            idle = [p for p, hit in self.reached(arms, made) if not hit] if sum(n) else []
            cell = plus(n) if sum(n) else '-' if not by else '0'
            if by and not sum(n) and not raised[x] and not exc and x != 'MatrixHash':
                self.idle.append(('class `%s`' % py, 'never called; named by ' + self.some(by)))
            can = [f for f in ('Prim.lean', 'Call.lean', 'Sql.lean') if re.search(
                r'(?:throwC|\.error|\.fail|excV) \.%s\b' % x, self.source[f])]
            if exc and can and not raised[x]:
                self.idle.append(('exception `%s`' % py, 'no primitive has raised it; contracts in %s can' % ', '.join(can)))
            if idle:
                cell += '; never with ' + ', '.join('`%s`' % p for p in idle)
                self.idle.append(('class `%s`' % py, 'only the case ' + ', '.join('`%s`' % p for p in idle)))
            rows.append(('`%s`' % x, '`%s`' % py if py else '', text, len(by), cell, raised[x] or ('' if not exc else 0)))
        self.table(('Lean', 'Python', 'What is trusted', 'Users', 'Made', 'Raised'), rows)
        self.say('No contract raises an exception that the program does not expect without saying so in the row of the '
                 'primitive. `MatrixHash` is named in a branch for other profiles; `construct` has no case for it.', '')

    def attributes(self):
        self.say('## 9. Attributes and global names', '', '### Attributes', '',
                 'Every name that a captured `LOAD_ATTR` or `STORE_ATTR` contains. *Owner*: the sorts of objects that had it '
                 'read or stored in the runs. The contract is `attrV` and `methodV` (Prim.lean): the attribute of an instance is '
                 'what was stored last; the field of a dataclass and the attributes of `PILOT_6` and of the modules are '
                 'those of the interpreter, compared by this script. Special cases stand below the table.')
        names = sorted(set(self.load['attr']) | set(self.load['method']) | set(self.load['store']))
        rows = []
        for a in names:
            keys = ['attr ' + a, 'method ' + a, 'storeAttr ' + a]
            owners = set()
            for u in self.uses:
                for k in keys:
                    for args, _ in u.get(k, {}):
                        owners.add(args.split(' ')[-1])
            how = [w for w, k in (('read', 'attr'), ('called', 'method'), ('stored', 'store')) if a in self.load[k]]
            by = self.load['attr'][a] | self.load['method'][a] | self.load['store'][a]
            rows.append(('`%s`' % a, ', '.join(how), len(by), ', '.join('`%s`' % o for o in sorted(owners)),
                         self.used('attribute `%s`' % a, keys, note='used by ' + self.some(by))))
        self.table(('Name', 'Use', 'Users', 'Owner', 'Runs'), rows)
        _, t = self.body('attrV', 'Prim.lean')
        need(all('n!"%s"' % a in t for a in SPECIAL_ATTRS) and
             len(set(re.findall(r'n!"(\w+)"', t)) - set(SPECIAL_ATTRS) - {'_ep'}) == 0, 'special attributes')
        rows = []
        for a, (owner, text) in SPECIAL_ATTRS.items():
            n = [sum(k for (args, _), k in u.get('attr ' + a, {}).items() if args == owner) for u in self.uses]
            if not any(n):
                self.idle.append(('attribute `%s` of `%s`' % (a, owner), ''))
            rows.append(('`%s`' % a, '`%s`' % owner, text, plus(n) if any(n) else '**not exercised**'))
        self.table(('Special attribute', 'Owner', 'What is trusted', 'Runs'), rows)
        need({'globals_held', 'pilot6_held', 'dicts_held'} <= {n for n, *_ in self.fact['THEOREM']}, 'the theorems about the constants')
        self.say('### Constants', '', '`scripts/bytecode_dump.py` writes the numbers, texts, byte strings and profiles that the imported modules '
                 'hold to `proofs/PyBC/Gen/Values.lean`. `proofs/BCRun/Constants.lean` proves that the tables of Prim.lean contain these values '
                 'and no others: `globals_held` for `globals`, `pilot6_held` for `pilot6Attrs`, `dicts_held` for `constDicts`. Trusted is that '
                 'the generated file shows the modules; `bytecode_dump.py` fails if it is not up to date. That a name denotes this function, class or '
                 'module is compared by this script and is not proved.')
        self.say('### Global names', '', 'The table `globals`. Every entry is used by a captured function and is, in every module '
                 'that uses it, the object of the interpreter that the Lean value stands for.')
        rows = []
        for x, (value, homes) in self.globals.items():
            if not homes:
                rows.append(('`%s`' % x, '`%s`' % value, '', 'a default value (`dflt` in Call.lean); no captured function loads it'))
                continue
            rows.append(('`%s`' % x, '`%s`' % value, ', '.join(homes), self.used('global name `%s`' % x, ['global ' + x],
                                                                                 note='used by ' + self.some(self.load['global'][x]))))
        need(list(self.nameless) == ['next_label'], 'global names without an entry: %s' % list(self.nameless))
        for x, why in self.nameless.items():
            self.idle.append(('global name `%s`' % x, 'no entry in `globals`; ' + why + '; used by ' + self.some(self.load['global'][x])))
            rows.append(('`%s`' % x, 'none, a use would stick (`global`): ' + why, '', '**not exercised**'))
        self.table(('Name', 'Value in Lean', 'Modules', 'Runs'), rows)
        self.say('`next_label` belongs to stores without the marker 4, which `provision` does not write. That it has no meaning is '
                 'deliberate: `%s` says that no history of commands comes to a place without a meaning.' % THEOREMS[1])

    def statements(self):
        self.say('## 10. SQL statements', '',
                 'The tables `storeTable`, `storeMany`, `policyTable`, `siteTable`, `siteMany`, `createConfig`, `createBinding`, '
                 '`insertBinding` and `isPragma` in Sql.lean, by the literal text. Trusted for each: on a database whose tables '
                 'hold the rows that `World` keeps, SQLite answers with these rows and this number of changed rows, and '
                 'leaves the tables as the entry says; an integer parameter from 2^63 on is `OverflowError`; a second '
                 'row with the same key is `sqlite3.IntegrityError`; a store without `config` and a policy without `binding` '
                 'refuse other statements with `sqlite3.OperationalError`. Constants of the contract, true for '
                 'every store that `provision` writes for this profile: the options `anchor`, `strict`, `status`, `control` '
                 'and `whole_batches`, the name of the profile and the direction. `CREATE TABLE` other than that of `config` and '
                 '`binding` has no effect in `World`, because a missing table and an empty one are not told apart. Every text '
                 'below is a constant of a captured function, and every SQL text of the captured functions is below.')
        texts = defaultdict(set)
        for name, xs in self.objects.items():
            for _, _, c in xs:
                for k in c.co_consts:
                    if type(k) is str and re.match(r'(SELECT|INSERT|UPDATE|DELETE|CREATE|PRAGMA|BEGIN|COMMIT|ROLLBACK|DROP|ALTER|REPLACE)\b', k):
                        texts[k].add(name)
        self.texts = texts
        rows, seen = [], set()
        for db, how, q in self.fact['SQL']:
            need(q in texts, 'no captured function has the statement ' + q)
            seen.add(q)
            keys = ['sql %s %s %s' % (how, d, q) for d in (('store', 'policy', 'site') if db == 'any' else (db,))]
            rows.append((db, '`%s`' % q, how, self.some(texts[q]), self.used('statement `%s`' % (q if len(q) < 90 else q[:87] + '...'), keys,
                                                                            note='%s, used by %s' % (how, self.some(texts[q])))))
        need(set(texts) == seen, 'statements without a contract: %s' % sorted(set(texts) - seen))
        self.table(('Database', 'Statement', 'Call', 'Function', 'Runs'), rows)
        self.say('Two more statements stand in the frozen `transaction` and in its counterpart in Lean: `BEGIN IMMEDIATE` and, as '
                 'methods, `commit` and `rollback`. The frozen functions of section 6 contain their own queries.', '')
        self.sql = len(rows)

    def surroundings(self):
        self.say('## 11. Surroundings and commands', '', '### Decisions of the surroundings', '',
                 'Every operation on a disk takes the next decision from `Env.faults` (`St.tick`). `reading` is used for statements '
                 'and reads, which have no late effect; `durably` for files outside a transaction; `replacing` for '
                 '`os.replace`; `commitTxn` for a commit. Trusted: a failure of the real system is one of these cases.')
        text = {'none': ('.', 'The operation runs.'),
                'refuse': ('r', 'It raises before any effect.'),
                'late': ('l', 'It raises after its effect; a read or a statement has none, there it acts as `refuse`.'),
                'die': ('d', 'The process is lost before the effect; open transactions are rolled back.'),
                'dieLate': ('D', 'The process is lost after the effect.')}
        need(set(self.ctor['Fault']) == set(text), 'decisions')
        rows = []
        for x in self.ctor['Fault']:
            n = [r['decisions'].get(text[x][0], 0) for r in self.runs[1:]]
            need(any(n), 'no run takes the decision ' + x)
            rows.append(('`%s`' % x, text[x][1], plus(n)))
        self.table(('Decision', 'Meaning', 'Taken in the runs with failures'), rows)
        self.say('### Commands', '', '`target` and `step` in Run.lean call these captured functions with real Python values and read '
                 'the result with `shownOf`. A result of another type than the command gives would end the run as '
                 '`Wrong`. An exception, a lost process, a command without a controller and the return of `revoke` and of the constructor '
                 'all show `none`; `stepEnd` (`proofs/BCRun/End.lean`) tells them apart, and the runs compare this end after every command. The class of '
                 'the exception is in no theorem; the runs compare it.')
        key = {'recoverPrefix': 'recover'}
        call = {'construct': '`Controller.__init__`', 'close': 'none: it ends the process and runs no code. This is not `Controller.close()`: an object that is used '
                         'after its `close()` is not covered, and its `revoke()` still writes to the registry'}
        fn = {x: f for x, f in re.findall(r'\| \.(\w+)[^=\n]*=>\s*some \(\.(\w+)', self.body('target', 'Run.lean')[1])}
        rows = []
        qual = {n: ob.__qualname__ for n, _, ob, _, _ in self.listed}
        for x in self.ctor['Command']:
            rows.append(('`%s`' % x, call.get(x) or '`%s`' % qual[fn[x]], self.kinds(key.get(x, x))))
        self.table(('Command', 'Captured function', 'Runs'), rows)
        need('the in-memory stop alone will not survive\na restart' in (ROOT / 'pilot/CONTROLLER.md').read_text(encoding='utf8').replace(
            '\r', ''), 'the text of CONTROLLER.md about `revoke`')
        self.say('If both writes of `revoke` fail, it raises and the pair can be opened again after a restart. The program, the model and the runs agree '
                 'on this; what an operator has to do then is in `pilot/CONTROLLER.md` ("the in-memory stop alone will not survive a restart").')

        date, lost, same, rows = SWEEP
        self.say('', '### A failure at every operation', '', '`check_bytecode.py --sweep`, by hand on %s; this script does not repeat it and does not notice if the program '
                 'or a definition has changed since. Every operation that a command makes without a failure has met every decision that differs there: `refuse` '
                 'and `die`, and `late` and `dieLate` where the operation has an effect to report late. Afterwards the pair is repaired and used. No difference in '
                 'the ends, results, fields of `World` and numbers of decisions; %d lost processes. %d constructors on a policy file without its tables ran once more with the '
                 'decisions of the program, and differed as section 12 says. "Again" is a command that finds its work done; `settle` is that of a block.' % (date, lost, same), '')
        self.table(('Command', 'Operations', 'Failures', 'Scripts', 'Commands'), rows + (('all', '', *(sum(r[k] for r in rows) for k in (2, 3, 4))),))

    def values(self):
        need(set(VALUES) | PLAIN == set(self.ctor['Obj']) and not set(VALUES) & PLAIN, 'rows of the values: %s' % (
            sorted((set(VALUES) | PLAIN) ^ set(self.ctor['Obj']))))
        self.say('### Values that stand for something else', '', 'Constructors of `Obj` (Value.lean). Integers, truth values, byte '
                 'strings, the strings of the program, tuples, functions and heap objects are themselves.')
        self.table(('Value', 'Meaning'), [('`%s`' % x, VALUES[x]) for x in self.ctor['Obj'] if x in VALUES])

    def limits(self):
        self.say('## 12. What has no meaning in the model', '',
                 'A primitive that meets arguments outside its contract does not guess: it sets the mode of the state to `wrong` '
                 '(`odd` in Value.lean, `.odd` in Sql.lean). So does a call that is nested too deep, a frame that does '
                 'not end, and an instruction without a meaning (`lostRun` in Call.lean). In this mode every primitive raises and '
                 'changes nothing, and nothing takes the mode back (`BCRun.sticky`), so the mark is still there when the '
                 'history ends. The theorem', '',
                 '* `%s`: for every `Crypto`, every initial numbers, every list of commands and every surroundings, after any '
                 'number of commands the process is not `wrong`;' % THEOREMS[1],
                 '* `%s`: the same at the end, together with the history of the specification that the run shows.' % THEOREMS[0], '')
        t = (ROOT / 'proofs/BCRun/Final/Histories.lean').read_text(encoding='utf8')
        need('(outcome C (call C (d + deep)) b (cs.take n)).1.wrong = none' in t, 'the statement of never_wrong')
        need(re.search(r'theorem sticky\b', self.source['Keep.lean']), 'the theorem sticky')
        roots = {n: set(a.split(' ')) for n, a in self.fact['ROOT']}
        need(set(roots) == set(THEOREMS) and all(a <= AXIOMS for a in roots.values()), 'axioms')
        self.say('Axioms of both: %s. So no history reaches one of the following places. The list is made from the text of the '
                 'definitions: the word is the one that a run would report.' % ', '.join(
                     '`%s`' % a for a in sorted(set().union(*roots.values()))))
        where = defaultdict(Counter)
        for f in ('Prim.lean', 'Call.lean', 'Run.lean', 'Sql.lean'):
            name = None
            for line in self.source[f].splitlines():
                m = re.match(r'(?:partial )?def ([\w.]+)', line)
                name = m.group(1) if m else name
                for w in re.findall(r'\bodd "([^"]+)"', line):
                    where[w]['`%s`' % name] += 1
                for w in re.findall(r'\.noMeaning "([^"]+)"', line):
                    where[w]['`%s`' % name] += 1
                if f == 'Sql.lean':
                    where['sql']['`%s`' % name] += len(re.findall(r'(?<![\w"])\.odd\b', line))
        rows = []
        for w in sorted(where):
            xs = {k: n for k, n in where[w].items() if n}
            rows.append(('`%s`' % w, ', '.join('%s (%d)' % (k, n) if n > 1 else k for k, n in sorted(xs.items())), sum(xs.values())))
        wrong = set(self.ctor['Wrong'])
        need(wrong == {'noMeaning', 'depth', 'diverges'}, 'reasons')
        rows.append(('depth', '`callF`, `call`: more nested calls than allowed', 2))
        rows.append(('diverges', '`callF`, `call`: a frame that does not end, or is stuck', 2))
        self.table(('Reported as', 'Definitions', 'Places'), rows)
        self.differences()
        self.say('### Outside the model', '', 'No theorem says anything about these:', '')
        self.say(*('* ' + x for x in MISSING), '')

    def merged(self, key):
        """The entries of all sets of runs; the first set that has one counts."""
        out = {}
        for r in self.runs:
            for k, x in r[key].items():
                out.setdefault(k, x)
        return out

    def columns(self):
        """Every table, column and option in the files of the runs, and every field of `World`, has its counterpart or a reason."""
        found = defaultdict(set)
        for r in self.runs:
            for kind, tables in r['schema'].items():
                for name, xs in tables.items():
                    found[kind, name] |= set(xs)
        need({k: set(v) for k, v in COLUMNS.items()} == found, 'tables and columns: %s' % sorted(
            '.'.join((*k, x)) for k in {*COLUMNS, *found} for x in set(COLUMNS.get(k, ())) ^ found.get(k, set())))
        fields = {'%s.%s' % (a, b) for a, b in self.fact['FIELD']}
        kept = {x for v in COLUMNS.values() for x in v.values() if '.' in x}
        need(kept | set(WHOLE) == fields and not kept & set(WHOLE), 'fields of `World`: %s' % sorted((kept | set(WHOLE)) ^ fields))
        left = ' '.join(a for a, _ in WORLD)
        for (_, name), v in COLUMNS.items():
            for x, why in v.items():
                need(why not in (LEFT, CONST) or '`%s`' % x in left or '`%s`' % name in left or 'the %s' % x.replace('profile', 'name of the profile') in left,
                     'no reason why `%s.%s` is left out' % (name, x))
        self.say('### Every table and column', '', 'The tables, columns and options in the files of the runs, and the field that keeps each. This script fails if one of '
                 'them, or a field of `World`, is not in this table.')
        self.table(('File', 'Table', 'Kept', 'Left out'), [
            (kind, '`%s`' % name, ', '.join('`%s`: `%s`' % (x, y) for x, y in v.items() if '.' in y),
             '; '.join('%s: %s' % (', '.join('`%s`' % x for x, y in v.items() if y == why), why)
                       for why in (KEY, CONST, LEFT) if why in v.values())) for (kind, name), v in COLUMNS.items()])
        self.say('The fields that hold a whole record or a file: %s.' % ', '.join('`%s` (%s)' % x for x in WHOLE.items()), '')

    def differences(self):
        """What `World` leaves out, where a contract differs from CPython, what both sides share."""
        made = defaultdict(set)
        names = (r'\b(config|binding|limits|opening|history|checkpoint|stream_identity|intent|transition|'
                 r'outbox|inbox|supplied|grants|stream_repairs)\b')
        for q, fs in self.texts.items():
            kind = next(k for k in ('CREATE TABLE IF NOT EXISTS', 'CREATE TABLE', 'INSERT INTO', '') if q.startswith(k))
            for table in re.findall(names, q.split('(')[0] if kind else q):
                made[kind, table] |= fs
        fresh = {'provision', 'provisionPair'}
        late = {t for k, t in made if k == 'CREATE TABLE IF NOT EXISTS'}
        always = set.intersection(*(set(r['always']) for r in self.runs))
        need(late == {'intent', 'transition'} and {t for k, t in COLUMNS if k == 'store'} - always == late | {'opening'},
             'tables that a store may lack: %s' % sorted({t for k, t in COLUMNS if k == 'store'} - always))
        need(not any(re.search(r'\b(consumed|published)\b', q) or re.search(r'\bdigest\b', q) and 'transition' not in q
                     for q in self.texts if not q.startswith('CREATE')), 'a statement on the columns of records')
        need(
             all(fs <= fresh for (k, t), fs in made.items() if k == 'CREATE TABLE' or k == 'INSERT INTO' and t != 'transition'),
             'tables that are made or begun outside of provisioning')
        need(all(k == 'CREATE TABLE' for k, t in made if t in ('outbox', 'inbox', 'supplied', 'grants', 'stream_repairs')),
             'a statement on a table that `World` does not have')
        creates = set().union(*(fs for q, fs in self.texts.items() if q.startswith('CREATE')))
        readers = self.load['attr']['rowcount'] | self.load['method']['rowcount']
        need(readers and not readers & creates, 'rowcount and CREATE TABLE in one function')
        same = [sum(u.get('mth samefile', {}).values()) for u in self.uses]
        need(all(o == 'ok' for u in self.uses for _, o in u.get('mth samefile', {})), 'samefile')
        asked = re.search(r'\| \.tokenHex,.*\n    if drawn \[(.*?)\]', self.source['Prim.lean']).group(1)
        sizes = sorted({int(x) for m in ('oem_pilot', 'core', 'controller', 'site_ledger')
                        for x in re.findall(r'token_hex\((\w+)\)', (ROOT / 'pilot' / (m + '.py')).read_text(encoding='utf8'))})
        need(', '.join(map(str, sizes)) == asked, 'the lengths of token_hex: %s, in Lean %s' % (sizes, asked))
        self.say('### What `World` does not contain', '', '"The same files" in the theorems means: equal in the fields of `World` '
                 '(`proofs/HostRuntime.lean`). Left out, and why no run of the controller notices, or that this is not known:')
        fewer, stops = self.merged('fewer'), self.runs[1]['policy']
        numbers = {'same': sum(same), 'first': stops[0], 'last': stops[1], 'bare': stops[2], 'boot': fewer['boot'][1],
                   'construct': fewer['construct'][0], 'model': fewer['construct'][1]}
        self.table(('Left out', 'Why it does not matter, or what is open'), [(a, b % numbers if '%(' in b else b) for a, b in WORLD])
        self.columns()
        self.say('### Contracts that differ from CPython or SQLite without saying `wrong`')
        self.table(('Case', 'There', 'Here', 'Why no run of the controller meets it, or what follows'), [
            (a, b, c, d % numbers if '%(' in d else d) for a, b, c, d in DEVIATIONS])
        auto = re.compile(r'(casesOn|ctorIdx|ofNat|decEq|rec|recOn|noConfusion\w*|instDecidableEq\w*|instRepr\w*|instInhabited\w*)$')
        rows, kinds = [], []
        for kind, module, name in self.fact['SHARED']:
            short = name.split('.Host.')[-1].replace('Execution.', '').split('Returns.')[-1]
            if auto.search(name):
                continue
            need(kind != 'opaque', name)
            if kind == 'type':
                need(short in SHARED_TYPES, 'no row for the shared type ' + short)
                kinds.append(short)
            elif short not in [r[0].strip('`') for r in rows]:
                need(short in SHARED, 'no row for the shared definition ' + short)
                rows.append(('`%s`' % short, '`%s`' % module, SHARED[short]))
        need({r[0].strip('`') for r in rows} == set(SHARED) and set(kinds) == set(SHARED_TYPES), 'texts for definitions that are not shared')
        self.say('### What the run of the bytecode shares with the runtime of the translation', '',
                 'The run uses no function of `HostSource` and of `Python.*` (`BCRun.Pure`). It uses these definitions of the '
                 'accepted model. There both sides agree by definition, so the theorems that compare them would not '
                 'show a mistake. The list is computed from the definitions of `call`, `callF`, `step`, `boot` and `history`.')
        self.table(('Definition', 'Module', 'What it says'), sorted(rows))
        self.say('Shared types, with their derived equality: %s.' % ', '.join('`%s`' % x for x in sorted(set(kinds))), '')

    def unused(self):
        self.say('## 13. What no run exercises', '',
                 'The contract of these primitives has been read, not executed. The theorems cover the places where the program '
                 'uses them, with the contract as it stands.')
        out, seen = [], set()
        for what, note in self.idle:
            if (what, note) not in seen:
                seen.add((what, note))
                out.append((what, note))
        self.table(('What', 'Where'), out)
        return out

    def build(self):
        self.names()
        self.bodies()
        self.wrappers()
        self.instructions()
        self.operations()
        self.functions()
        self.methods()
        self.classes()
        self.attributes()
        self.statements()
        self.surroundings()
        self.values()
        self.limits()
        idle = self.unused()
        a, b = self.runs
        head = [
            '# Account of the captured bytecode', '',
            'Generated by `scripts/bytecode_account.py --write`. Do not edit: without `--write` the script fails if this file '
            'differs from what it would write. It also fails if a function body, a nested code object or a primitive has '
            'no row, or if a table of names in Lean disagrees with the interpreter.', '',
            'Interpreter: CPython 3.13.14. The code objects are those of these files:', '',
            *('* `%s` SHA-256 `%s`' % (p, h) for p, h in dump.sources().items() if p.startswith('pilot/')), '',
            '| | |', '| --- | --- |',
            '| Captured functions | 81, and `guarded` |', '| Nested code objects | 28 |',
            '| Instructions | %d |' % self.summary[0],
            '| Functions that are primitives | %d, of the project %d |' % (
                len(HELPERS), sum(p.split('.')[0] in ('oem_pilot', 'core', 'controller', 'site_ledger', 'stream_rules')
                                  for p, _ in HELPERS.values())),
            '| Methods that are primitives | %d |' % len(METHODS),
            '| SQL statements | %d |' % self.sql, '',
            'Two sets of runs of `pilot/check_bytecode.py` measure the use of the primitives. In both the end of every command, its result and '
            'the fields of `World` afterwards were equal to CPython; what exactly is compared stands below.', '',
            '* without failures: `%s`, %d scripts, %d commands;' % (' '.join(RUNS[0][1]), a['scripts'], a['commands']),
            '* with failures at disk operations, lost processes and arguments of wrong types: `%s`, %d scripts, %d commands, '
            '%d lost processes. Some scripts are chosen: each of the commands loses its process once, the next one repairs what is '
            'left, provisioning stops at every operation of the transaction for the policy file, the constructor fails at every statement, '
            'operations on files fail one after the other, `revoke` fails in every way, and commands are called with an argument too few or '
            'too many, or by name.' % (
                ' '.join(RUNS[1][1]), b['scripts'], b['commands'], b['lost']), '',
            'A number of the form `a + b` counts uses in the first and in the second set. **Not exercised** means that '
            'neither set has used the primitive; section 13 collects these %d entries.' % len(idle), '',
            'Compared with the interpreter: %s.' % ', '.join(self.checks), '']
        head += [
            '**What the runs compare.** How the command ended: returned, raised, process lost, or no method was called; for an '
            'exception also its class, about which the theorems say nothing; the value; and from the files what `World` holds, '
            'for the epochs 0 to 3: not the columns, tables and options that section 12 lists as left out. A byte string is compared by its length and its '
            'value modulo 2^61-1. A file without committed tables looks like no file, except a store under its staging name. A file with an unknown name '
            'stops the runs. In the second set also the number of decisions that every call has left over, so the number of its operations on a disk.', '',
            '**How the failures are made.** `pilot/bytecode_faults.py` stands between the program and the disk. A frozen function is one '
            'operation there, as in its contract; a failure between two operations inside `_record`, `_held_secret`, `_open` or `_publish_mark` '
            'is not tried. `write_durably` and `move_once` are replaced by versions with two operations each: the real `write_durably` has no '
            'place for a failure between them, and the real `move_once` is one rename on Windows. So the two real ones run only in the first set. '
            '`Endpoint._tables` is replaced in most scripts by one that makes the table `intent` first, so that the decisions correspond. '
            'In the script `tables` and in every second random one the real function runs, and Lean gets the two decisions `none` that section 12 '
            'explains.', '',
            '**A failure at every operation.** `check_bytecode.py --sweep` lets every operation of provisioning and of every command fail once in every way '
            'that it can fail. It takes too long for this script; section 11 has the numbers of the last run.', '']
        text = '\n'.join(head + self.lines).rstrip('\n') + '\n'
        text = re.sub(r'\n{3,}', '\n\n', text)
        need(all(ord(c) < 128 for c in text), 'the document is not plain ASCII')
        return text


PATTERNS = (
    (r'\.lit \(\.(int|bool|str|bytes) .*\)', r'\1'), (r'\.lit \.none', 'none'), (r'\.tup .*', 'tup'),
    (r'\.obj \(\.path \.root\)', 'path:root'), (r'\.obj \(\.path \.site\)', 'path:site'),
    (r'\.obj \(\.(path|pathStr) \(\.(store|anchor) \w+ true\)\)', r'\1:\2.staged'),
    (r'\.obj \(\.(path|pathStr) \(\.(store|anchor) \w+ false\)\)', r'\1:\2'),
    (r'\.obj \(\.ref \w+\)', 'ref:.*'), (r'\.obj \.(\w+)', r'\1'), (r'\.obj \(\.(\w+) .*\)', r'\1(:.*)?'))


def split(t):
    out, depth, cur = [], 0, ''
    for i, c in enumerate(t):
        depth += (c in '([') - (c in ')]')
        if c == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        elif t.startswith('::', i) and depth == 0:
            out.append(cur.strip())
            cur = ' '
        elif c == ':' and depth == 0:
            pass
        else:
            cur += c
    return out + [cur.strip()] if cur.strip() else out


def sorts(pattern):
    """A regular expression for the sorts of arguments that a pattern of Lean accepts."""
    out = []
    for p in split(pattern):
        if p.startswith('['):
            out += [sort(x) for x in split(p[1:-1])]
        elif p == 'rest':
            out.append('REST')
        else:
            out.append(sort(p))
    rx = ' '.join(out).replace(' REST', '( .*)?')
    return rx


def sort(p):
    for rx, to in PATTERNS:
        m = re.fullmatch(rx, p)
        if m:
            return m.expand(to).replace('.staged', r'\.staged')
    need(re.fullmatch(r'\w+', p), 'pattern ' + p)
    return r'\S+'


def main(args):
    dump.check_interpreter()
    if '--facts' in args:
        a = Account(None)
        a.names(), a.locked(), a.guard()
        print('compared with the interpreter: ' + ', '.join(a.checks))
        return
    if '--jobs' in args:
        JOBS[:] = ['--jobs', args[args.index('--jobs') + 1]]
    folder = None
    if '--runs' in args:
        folder = Path(args[args.index('--runs') + 1]).resolve()
        folder.mkdir(exist_ok=True)
    with TemporaryDirectory() as tmp:
        text = Account(folder or Path(tmp)).build()
    if '--write' in args:
        OUT.write_bytes(text.encode('ascii'))
    old = OUT.read_bytes().replace(b'\r\n', b'\n').decode('utf8') if OUT.exists() else ''
    if old != text:
        a, b = old.split('\n'), text.split('\n')
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise SystemExit('docs/BYTECODE_ACCOUNT.md is not up to date, line %d\n  file: %s\n  now:  %s' % (
            i + 1, ''.join(a[i:i+1])[:200], ''.join(b[i:i+1])[:200]))
    print('docs/BYTECODE_ACCOUNT.md: 81 functions and `guarded`, 28 nested code objects, %d functions, %d methods and all other '
          'primitives have a row' % (len(HELPERS), len(METHODS)))


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf8')
    try:
        main(sys.argv[1:])
    except dump.Refuse as e:
        raise SystemExit('bytecode_account.py: %s' % e)
