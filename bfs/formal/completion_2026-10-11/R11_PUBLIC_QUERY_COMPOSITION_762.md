# Original fuel/setup and state-only query: checked at 762

Three public modules and 13 new named statements passed Lean 4.35.0-rc3.
They compiled against 855 exact public dependency source/object pairs. All
562 named development statement types and allowed axioms were checked again;
the dependency closure contains 858 modules. The active card has 43 new
checked statements, comprising 30 runtime-erasure and 13 query-composition
statements. These are component source/type/axiom checks, not final
whole-source/imported-kernel acceptance, and are not additive with the
registered proof inventory or accepted backend inventory.

| Module | Statements | Checked result |
| --- | ---: | --- |
| CPUFuel | 7 | Lowers the same original `BackendFuel.start`, `queryTail` and `program`. Register-load/write safety and intermediate Cache are derived from the concrete prefix effects. The same fuel expression is represented, with at most 240 operations for query or 128 for unlink setup. |
| CPUPreparation | 4 | Executes `CPUTarget.compile` of the same `BackendPreparation.program`: the actual querySetup/unlinkSetup callback followed by the original fuel computation. Full bank/CoreRep/Cache follow along the actual callback trajectory. State-only preparation equals the measured physical execution, with bound native allowance plus 295 or 183. |
| CPUQuery | 2 | Composes state-only preparation and the checked state-only lookup. It represents the same `PhysicalKernels.query` result and retains a final full-bank/CoreRep/Cache witness. Its stored-core result and operation bound are derived. |

The complete query charge is at most

`native allowance + 295 + (native allowance + 678) * reference lookup work`,

where the work is exactly `InteriorLookup.profile` on the
`PhysicalKernels.prepareQuery` output. The `charge` function is a separate
measurement. The runtime `run` functions invoke state-only CPU and lookup
execution. `R11_query_progress_762.json` pins both run declarations and a
source check excluding execute/profile/charge/charged/events calls from their
bodies; the existing runtime callees have the checked full-state erasures
recorded at 760. AST/source construction and allocation remain outside this
source-inventory check and the literal execution bounds.

Initial full bank/CoreRep/Cache and the original `7 < 2^dataWidth` condition
are explicit premises. Every intermediate safety, Cache and readiness fact
is derived. No desired result or cost contract, reference fallback or
counterfactual source-memory equality was added. This is the original physical
query specification; construction of the enclosing graph representation and
its required widths/no-wrap facts remains a further obligation.

Attempt 761 retains its exact input/result archives. The fuel module compiled
there; the repair at 762 explicitly unfolded the named continuation view in
the setup proof. Runtime definition bytes, theorem headers, operation targets,
resource limits, recursion limits and linter settings were preserved. No
Python implementation, manuscript, benchmark or paper-table source changed.

Next are a reusable original stack-list continuation and the actual overwrite
path: this query, `overwriteInputsCode`, and the overwrite callback. Required
address/saved-frame/metadata observations must travel with that composition.
Original insert/flag and put control follow. Finite stored outer controller/
code/source ownership and construction, allocation/deallocation/lifetimes,
simultaneous RAM, enclosing whole Core/Step/initialized History, graph expected
time, ordinary BFS, both manuscripts and final source/imported-kernel/CI/public
pin/referee/Palomar gates remain open. Whole-paper verification is incomplete.

`R11_public_component_762/validation.json` reconciles the source/result
archives, exact cache lineage, all named types/allowed axioms, review pins,
runtime definitions and original theorem headers. `CURRENT_PUBLIC_SOURCE.json`,
`R11_query_progress_762.json` and the active
`R11_NATIVE_COST_ROUND_PROGRESS_758_763.json` identify the checkpoint.
Attempt identifier 763 remains in this card, with all six full deliverables
preserved. No remote job remains; the full goal stays active.
