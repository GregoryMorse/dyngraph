# Native unlink dependencies: acceptance scope

This document acquires proof credit only with a passing
`R11_native_unlink_dependencies_audit_receipt.json`. Candidate screening alone
is insufficient. The batch adds six modules to the 174-module native lookup
checkpoint and preserves every predecessor source.

`LookupCharge` identifies the native lookup visit count with the existing
physical count plus its terminal round. The existing physical count is
bounded by `InteriorLookup.profile`; consequently the actual native lookup
count is bounded by `(allowance + 79)` times that same reference cost. The
reference is not used by the executable loop.

`PairGuard` reads two source operands through native register/saved-word
access, retains the first in the existing address temporary, and executes the
common-word comparison. It preserves the represented physical state and
ROM/directory/metadata cache, at at most 15 counted operations.

`UnlinkLocal` compiles and executes the existing four-word push/pop sequences.
Its continue program uses the native unlink-move callback and compiled fuel
decrement, refining the same physical continuation at cost at most
`allowance + 280`. Its resume procedure executes pop, the actual saved-next
comparison, and either the back list or restore list plus unlink-write
callback. It refines the same physical resume at cost at most
`allowance + 855`.

`Depth` extends the stack adapter with one finite common-word register. The
complete inventory has 22 registers. The register is read/captured by counted
moves. Masked native increment/decrement preserve the physical state and
cache and implement the existing data-width word arithmetic, in six/seven
operations. `DepthTest` executes a register read, zero literal and comparison,
preserving representation and returning the correct zero test in three
operations.

`UnlinkAdvance` contains the concrete multi-guard native body and two guard
lemmas. This batch does **not** prove the complete advance refinement,
descent/unwind loop composition, or whole unlink cost. Those belong to the
successor composition modules, whose candidates must not inherit credit
from this batch.

Representation validity is not a desired-cost or strict-decrease contract.
The additional depth word still requires initialization and complete
controller integration. The count writers are mathematical observations,
with no claim about allocation or latency of Lean evaluation.

Whole native bank/erase/controller/Core/Step/initialized History composition,
incoming control construction, code/bootstrap allocations and lifetimes,
simultaneous total RAM, graph expected time, and all whole-source/CI/paper/
artifact/referee/submission gates remain open. The 21-word count still
describes the nested stack adapter; the depth wrapper contains 22 words.
