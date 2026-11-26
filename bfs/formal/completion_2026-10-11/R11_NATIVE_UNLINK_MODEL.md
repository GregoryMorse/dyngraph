# Concrete native unlink: acceptance scope

This document acquires proof credit only with a passing
`R11_native_unlink_audit_receipt.json`. Screening and source compilation alone
do not establish acceptance.

The candidate pipeline uses `WordHashCommonBackendUnlinkFlow.advance`, a
concrete specialization of the generic control-flow definition. Every stage
is the actual native guard, RAM-selected callback, compiled stack program or
tag instruction. Its five branch equations are proved over abstract results
and instantiated with those concrete operations. The earlier ad hoc
`WordHashCommonBackendUnlinkAdvance.advance` remains a historical unused
helper; equivalence to that helper is not claimed. The physical specification
and operation-count target have not changed.

The advance theorem refines the same `WordHashUnlinkMachine.advance` and
charges at most `2*allowance+326`. Testing its actual continuation tag raises
the round envelope to `2*allowance+328`. The descent loop increments the
stored depth word, refines the same physical descent, and costs at most
`(2*allowance+334)*visits`, including its terminal round.

Unwind executes the native stored-depth zero test, masked decrement and
pop/resume sequence. Its generic tail-loop definition is concretely
instantiated: `progress` supplies the proved strict decrease of the actual
stored word, `halt_refines` and `step_refines` supply physical correctness,
and `halt_budget` and `step_budget` derive the operation charge from the
actual primitive bounds. No desired cost or decrease field is assumed in
runtime state. The unwind envelope is `(allowance+865)*(depth+1)`.

The complete procedure executes two initialization operations, descent, then
unwind. Its state-only run refines the same `WordHashPhysicalLoops.unlink`
and returns the depth register to zero. A separate profile has a proved
state-erasure theorem. The full envelope is
`(Descent.factor+Unwind.factor)*physical_visits+2`, where the two factors sum
to `3*allowance+1199`. Under the existing physical/logical representation and
stack-admission hypotheses, the physical visit count is bounded by the same
`InteriorUnlinkCost.profile` used by the earlier backend. The final theorem
combines native correctness, physical/logical correctness and that reference
charge; it does not supply a reference answer to executable code.

The state-only lookup loop is likewise related to its counted profile and
the same physical lookup, with the existing reference charge. The depth
wrapper has 22 finite common-word CPU registers and shares the same RAM and
ROM/directory/metadata invariants. These claims concern abstract word-RAM
operations, not the memory allocation or latency of evaluating Lean.

Complete bank/erase/controller/Core/Step/initialized History substitution,
incoming state and frontend construction, program/bootstrap allocations and
lifetimes, simultaneous total RAM, graph expected time, full-source/CI and
manuscript/artifact/referee/submission gates remain open. This component
alone closes neither full R06 nor full R11, and does not verify the shipped
Python implementation or its runtime tables.
