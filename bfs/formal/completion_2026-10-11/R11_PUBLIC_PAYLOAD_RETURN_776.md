# Actual-RAM payload and installed put/return: checked at 776

Two public modules and 12 new named statements passed Lean 4.35.0-rc3.
Independent validation reconciled exact sources and cached dependency objects,
all 607 named development statement types and allowed axioms, frozen runtime
definitions and original theorem headers. The development has 115 named
modules and an 870-module dependency closure. Whole-source/imported-kernel
acceptance and whole-paper verification remain open.

| Module | Statements | Result |
| --- | ---: | --- |
| CPUPayload | 8 | Actual RAM payload-word observation transported to logical extra.address by full-bank representation; original payload-program lowering, safety, derived readiness, state-only erasure, full-bank/CoreRep/Cache and stored-core results. |
| CPUBankPutReturn | 4 | Original prepared put plus actual bankReturn callback; payload installation followed by that chain; full-bank/CoreRep/Cache, operation bounds and stored-core results for both procedures. |

The payload program is exactly the original address-to-value copy followed by
the write to `argument.live`. Its measured charge is at most **31** CPU-target
operations, derived from the actual copy count of eight and write count of 23.
The returned put adds native allowance plus 55 to the checked prepared-put
bound. The installed chain adds 31 and represents exactly

`PhysicalBank.returned(PhysicalKernels.put base (PhysicalCaller.write argument.live value reference))`.

Payload value is an explicit observation of the actual CPU-bank RAM word.
`payload_from_memory` transports it through the full-bank representation.
`CoreRep` alone is not used to invent that value. Initial representations and
the original width condition remain explicit; intermediate safety, Cache and
readiness are derived.

The three computational runtime declarations are pinned in
[R11_payload_progress_776.json](R11_payload_progress_776.json). They call checked
state-only CPU/put/callback procedures; measurement is separate. Counts refer
to CPU-target primitive executions, excluding Lean evaluation, source/AST
construction, allocation and the enclosing stored controller.

Attempt775 retains exact failed sources/results. The repair keeps the layout
transparent during type elaboration and explicitly closes the final arithmetic
step. Runtime definitions, original theorem headers, charge targets, linter and
resource limits are unchanged. No Python, manuscript, benchmark or table source
changed.

The original incoming transfer, argument/setup callbacks and hash front must
still be composed, including derivation of this payload observation from the
front's actual inputs and preservation of incoming/frame/metadata observations.
This is still short of the whole `PhysicalBank.put` operation. Enclosing
Core/Step/initialized History, finite stored controller/code/source construction,
allocation/lifetimes and simultaneous RAM, graph expectation, ordinary BFS,
both manuscripts and final source/kernel/CI/public artifact/referee/Palomar
gates remain open. The full goal remains active; no remote job remains.

The 770–775 card was reviewed with 16 checked statements and zero full
deliverables closed. The active 776–781 card has 12 new checked statements.
All six full deliverables are preserved. No final accepted proof credit is
added; overlapping component and registered inventories must not be summed.
