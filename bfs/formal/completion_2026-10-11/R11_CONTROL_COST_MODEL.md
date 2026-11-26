# Migration/control and scheduled operation selected costs

This component uses the units and exclusions of the immutable stack-phase, loop,
unlink, mutation, bank and compacting-erase model documents. All predecessor
runtime definitions and the Python implementation are unchanged. The three new
modules are proof-only state/cost observers, with exact state/outcome erasure to
the actual procedures; they introduce no counters into the runtime implementation.

`WordHashPhysicalControlFrontCost` counts refresh followed by the enclosing bank
put or full compacting erase, with four additional selected callback units. Its
reference bounds use the existing shared-RAM representation, heap separation,
bank layout and erase stack admission. Transfer loading counts refresh, actual
ingress/argument/ABI setup, cursor assignment and record load. The two WordProgram
allowances are computed from their literal instruction bounds multiplied by the
existing stack-phase factor 512. Load-ready adds eight selected units; record
load adds four. A fixed factor dominates this complete frontend and its existing
logical reference profiles. No output bank or heap snapshot is a runtime input.

`WordHashPhysicalControlCost` follows actual returned packet/counter fields. A
dual write runs the refreshed new-bank put, tests its returned answer tag, and
conditionally erases the old bank. Rejection adds 64 selected units to the put;
success adds 96 to put plus erase. Erase-both counts both actual calls plus 96.
The reference proofs use the representation of the intermediate put/erase output,
not a supplied result or an assumed child cost. The common factor absorbs these
fixed wrappers against the positive overhead in the existing logical profile.

Transfer runs the counted loading path, counts the literal missing-test work plus
32 selected units, and conditionally executes the dual path with 64 more units.
The loaded record's actual packet fields determine its key and value. Register
and heap refinement identify the logical record and the physical record before
applying the dual charge theorem.

The batch observer follows the existing finite-word drain: test the actual
remaining word, then old-count word, transfer and recurse on the decreased
remaining word and returned state. Base selected charges are 8 and 16; each
executed transfer/recursive composition adds 64. Strong induction is on the
actual remaining word value. The next admission is derived from the existing
transfer old-count monotonicity and stack-length preservation. There is no
future-prefix resource assumption, supplied recursion stack, migration result
or cost contract. Existing word-budget conversion discharges the wrapped child
erase admission from the natural-valued batch budget.

`WordHashPhysicalScheduleCost` composes the actual dual edit and conditional
four-transfer batch for put, and erase-both followed by the four-transfer batch
for erase. The accepted put path adds 48 selected units, rejection 32, and erase
48. Existing accepted-bit equality, count monotonicity and preserved stack length
establish the batch input. Both scheduled endpoints combine the same incoming
representation's correctness, returned state/acceptance and selected cost. The
final word-work bridges multiply the existing logical-to-ABI factor 8192.

These are selected body, stack, expression, test and explicit wrapper units.
They are not CPython latency/allocation/GC counts or the completed normalization
of all manuscript primitives. Read-only program/operand/list ownership and outer
control placement remain separate obligations. Core/producer/preparation/Step/
initialized History total costs, seeded expectation, simultaneous total RAM,
graph/original-label/allocator/suffix and Python coupling, whole-paper runtime
and final submission gates remain open.

The component audit rebuilds the current source modules, checks literal theorem
types and allowed transitive axioms, and freshly replays the combined kernel
including pinned cached dependencies. It is not a fresh whole-project source
rebuild or an independent implementation of the kernel.
