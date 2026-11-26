# State-only native, CPU and lookup execution: checked at 760

Seven public modules and 30 new named statements passed Lean 4.35.0-rc3.
They compiled against 848 exact public dependency source/object pairs. All
549 named development statement types and allowed axioms were checked again;
the dependency closure now contains 855 modules. These counts describe this
development and are not additive with the registered proof inventory.
Final fresh whole-source/imported-kernel acceptance remains pending.

| Module | Statements | Checked scope |
| --- | ---: | --- |
| CPUStateLoop | 4 | State-only recursion, its equation and uniqueness, transport of actual decrease proofs, and erasure from the measured generic loop. |
| PrimitiveRuntime | 5 | The actual primitive instruction loop uses primitive `run`, preserves its complete machine state, follows the original profile recurrence, and terminates by its actual RAM fuel. |
| ROMRuntime | 5 | The actual ROM loader loop uses metadata `run`, preserves the complete metadata state, follows the original profile recurrence, and decreases its actual word register. |
| ROMNativeRuntime | 4 | Full-state erasure through the original directory reader, ROM loader, native primitive loop, register restore, callback, and commit. |
| CPUTargetRuntime | 2 | State-only shifts and all five CPU target program constructors agree with the complete state returned by the existing measured interpreter. |
| CPURoundRuntime | 5 | State-only original guard/comparison programs, tag writes, continuation test, lookup advance and complete round preserve the exact state and Boolean observations. |
| CPULookupRuntime | 5 | The actual state-only lookup retains its readiness, terminates on the same RAM fuel, and equals the complete state of the checked lookup profile. Full bank/CoreRep/Cache and the same `PhysicalLoops.lookup` result transfer, with charge bounded by `(native allowance + 678) * InteriorLookup.profile work`. |

Runtime functions use the existing state-only primitive/metadata interpreter
and new state-only recursors. The ROM and native interpreter levels are
included; equivalence is not obtained merely by projecting away the final
cost. Separate proof-only `charged` helpers describe the original profile
recurrences. Every concrete generic-loop termination premise is supplied by
the actual finite-word decrease theorem. No reference fallback, arbitrary
iteration cutoff or uninstantiated desired result/cost invariant was added.

The erasure equalities concern the **complete actual physical state**:
RAM, hardware registers and metadata agree between the state-only interpreter
and the measured physical profile. They do not assert equality to a different
counterfactual source-memory trajectory. Initial bank/CoreRep/Cache premises
remain explicit for the abstract lookup result and operation bound.

`R11_state_runtime_progress_760.json` pins a source inventory of 18 runtime
evaluator definitions and seven existing state-only leaves. Their exact
declaration bodies contain no calls to `execute`, `profile`, `charged` or
`events`. The ledger validator independently checks their source/declaration
hashes and this exclusion. This is a scoped source check alongside the Lean
full-state erasure proofs. AST/source builders, their construction cost and
allocation/lifetimes remain outside that source-inventory check.

Failures 758/759 retain exact input/result archives. Repairs unfolded both
sides of the existing fuel measures and specified the physical Boolean-pair
projection. All runtime definition bytes, theorem headers, targets, resource
limits, recursion limits and linter settings were preserved across retries.
No Python implementation, manuscript, benchmark or paper-table source changed.

This closes the state-only execution/erasure obligation for the checked
lookup component. The original fuel-expression/query preparation and its
composition with this runtime are next. Finite stored outer controller/code/
source ownership and construction, allocation/deallocation and lifetimes,
simultaneous RAM, enclosing whole Core/Step/initialized History, graph expected
time, ordinary BFS, both manuscripts and final source/imported-kernel/CI/
public pin/referee/Palomar gates remain open. This is not whole-paper
verification or a host-language latency/space claim.

`R11_public_component_760/validation.json` reconciles source/result archives,
cache lineage, original definitions/theorem headers, and all named types and
allowed axioms. `CURRENT_PUBLIC_SOURCE.json` and the active
`R11_NATIVE_COST_ROUND_PROGRESS_758_763.json` identify this checkpoint.
The current card has three remaining attempt identifiers, 761–763, with all
six full deliverables preserved. No remote job remains; the goal stays active.
