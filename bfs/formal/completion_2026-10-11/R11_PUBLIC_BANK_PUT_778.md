# Complete physical bank put: checked at 778

Four public modules and 24 new named statements passed Lean 4.35.0-rc3.
Independent validation reconciled exact returned sources, cached dependency
objects, all 631 named development statement types and allowed axioms, frozen
runtime definitions and original theorem headers. The development has 119
named modules and an 874-module dependency closure. This is a component check;
fresh whole-source/imported-kernel acceptance and whole-paper verification
remain open.

| Module | Statements | Result |
| --- | ---: | --- |
| CPUIngress | 13 | Original incoming instruction/list translation, actual RAM/logical input coherence, safety, full-bank/CoreRep/Cache, derived readiness, state-only erasure, input-word and payload-address preservation. |
| CPUHashRuntime | 7 | Original checked hash caller as a state-only procedure with full-bank/CoreRep/Cache; hash/callback observation preservation and setup ABI identity. |
| CPUBankFront | 2 | Original incoming transfer, argument/setup callbacks and hash, including actual output input coherence, payload-word preservation and operation bounds. |
| CPUBankPut | 2 | That front composes with the checked payload/install/put/return chain to the same complete `PhysicalBank.put`, with full-bank/CoreRep/Cache, operation bound and stored-core consequence. |

Each incoming instruction performs an actual CPU-bank move (four operations)
and the original register write (23), at most **27** operations. The original
79-instruction transfer therefore costs at most **2133** operations. Argument
and setup callbacks each add native allowance plus 55; the original hash adds
at most 434. The full bound then adds the checked installed-put/return bound at
the same `PhysicalBank.hashed` reference. Its literal definition is
`CPUBankPut.bound`.

The input is the original materialized setup source for the actual limit,
frame, heap, scratch, live count, key and zero next value. Actual incoming RAM
word coherence and the actual initial payload word are explicit initial
premises. Full-bank representation transports them to the logical view. The
incoming transfer, callbacks and hash preserve the required observations; the
payload precondition is now derived at the real installation point. No desired
output, cost or readiness contract is added, and `CoreRep` alone is not used to
invent those values.

Five computational runtime declarations are pinned in
[R11_bank_front_progress_778.json](R11_bank_front_progress_778.json). They use
checked state-only target/put/callback procedures and have separate measurement
functions. Counts refer to CPU-target primitive executions. Lean evaluation,
source/AST construction, allocation and the enclosing stored controller remain
outside the literal counts. This is not a Python latency or space theorem.

Attempt777 retains its exact failed inputs/results: ingress compiled, while the
hash wrapper lacked an explicit import. Attempt778 adds that public import.
Runtime definitions, original theorem headers, charges, linter and limits are
unchanged. The passing run took 56.74 seconds with peak aggregate memory
5,774,901,248 bytes on the capped server. No Python, manuscript, benchmark or
table source changed.

The active 776–781 card now has 36 new checked statements: 12 payload/return and
24 incoming/front/full-bank-put statements. All six full deliverables remain
open. Next are the actual `UnlinkFlow.advance` and unwind/depth pipeline, then
remaining bank/erase/controller trajectories. Initial physical bank/input
construction, enclosing frame/metadata instantiation, finite stored controller/
code/source ownership and construction, allocation/lifetimes and simultaneous
RAM, whole Core/Step/initialized History, graph expectation, ordinary BFS, both
manuscripts and final source/kernel/CI/public artifact/referee/Palomar gates
remain open. No remote job remains; the full goal remains active.

No final accepted proof credit or whole-paper verification is claimed.
Overlapping component and registered inventories must not be added together.
