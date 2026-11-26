# Checked lookup step and physical guard observations: 747/750

Thirteen new named statements passed Lean 4.35.0-rc3 in three public modules.
The lookup bundle compiled two modules against 839 exact public dependencies;
the guard compiled one more against the resulting 841-module cache. All 503
named development statement types and their allowed axioms were checked at
750. The dependency closure now contains 842 modules. These are component
source/type/axiom checks, with final whole-source/imported-kernel acceptance
still pending. Counts are not additive with the registered proof inventory.

| Module | New statements | Exact checked scope |
| --- | ---: | --- |
| CPUInstructionSequence | 2 | An arbitrary supported original instruction retains the bank, abstract core and Cache with at most 448 executed operations. The actual callback followed by that same instruction composes these properties, stored-core refinement, and an allowance-plus-503 bound. Callback readiness and intermediate safety follow from entry representations. |
| CPULookupStep | 5 | Instantiates that composition as `CPUTarget.compile (BackendLookupStep.program ...)`, the original packet-step callback followed by the original decrement-fuel instruction. The result represents `PhysicalLoops.stepRaw`. Canonical represented fuel drops by one and strictly decreases from positive fuel. Execution is bounded by native allowance plus 503, or plus 588 including the actual 85 register-bank writes. |
| CPUGuard | 6 | Compiles the original `BackendGuard.program` with derived load safety and a 72-operation bound. Its physical profile adds the actual compiler's four-operation comparison prefix and one comparison. Within 77 operations it preserves bank/core/Cache and selects the exact original reference Boolean. The fuel-zero and active-packet tests are instantiated explicitly. |

The callback uses its actual restored prestate. No counterfactual raw-memory
trajectory equality or desired result/cost/readiness field was introduced.
Initial bank/core representation and Cache remain explicit entry premises.
The loop itself is the next obligation: compose these physical guards and
the compiled lookup step, derive termination and a visit/operation bound,
and prove the same `PhysicalLoops.lookup` result.

The literal counts cover prepared execution and the stated bank installation.
Source/AST construction, finite enclosing controller/code/source ownership,
allocation/deallocation, enclosing lifetimes and total simultaneous RAM
remain open. The actual whole Core/Step/initialized History composition,
graph expected time, ordinary BFS, both manuscripts and final
source/imported-kernel/CI/public pin/referee/Palomar gates remain open. No
Python implementation, manuscript, benchmark or paper-table source changed.

Failed attempts 745/746 and 748/749 retain their exact input and result
archives. The first pair exposed kernel proof-term recursion; separate generic
public lemmas fixed it while preserving the original five lookup theorem
headers and runtime definitions. Guard repairs changed proof conversion and
a reserved local identifier. Definitions, theorem headers, operation targets,
resource limits, recursion limits and linter settings were preserved across
the retries. The generic prelude addition was explicitly reviewed at 747.

`R11_public_card_review_740_745.json` records all six terminal attempts and
their hashes, 38 new checked statements, and zero closed full deliverables.
The next card, 746–751, has 13 newly checked statements at 750 and one
remaining attempt identifier, 751. Its six original full deliverables remain.

Evidence is pinned by `R11_public_component_747/validation.json` and
`R11_public_component_750/validation.json`. `CURRENT_PUBLIC_SOURCE.json`,
`R11_lookup_guard_progress_750.json` and the active
`R11_NATIVE_COST_ROUND_PROGRESS_746_751.json` identify the exact source,
cache lineage, theorem endpoints and next work. No remote job remains.
