# Native initialization body checkpoint, 2026-10-29

Screen 661 freshly compiled 66 statements in 18 modules under
`leanprover/lean4:v4.35.0-rc3`, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`. These include the unchanged
48-statement native Step/frame-reader/continuation/sound-prestate-history
batch and 18 new initialization statements.

`R11_native_initialization_source_validation_661.json` independently
reconciles exact submitted/retrieved sources, compiled objects, literal types,
allowed axiom lists, imported-object identities and live resource evidence.
`CURRENT_NATIVE_INITIALIZATION_SOURCE_661.json` freezes the exact scope.
This source/type/axiom checkpoint invokes no full imported-kernel audit and
adds no accepted proof credit. Accepted backend 641/3383 and the registered
whole-development inventory remain unchanged; component counts are non-additive.

## New statement ledger

All identifiers belong to their module's DynamicLexBFS namespace.

| Module | Statements | Source-checked obligation |
| --- | --- | --- |
| WordHashCommonBackendOwnedInitializeSeed | reference_actual; run_correct_cost; run_ready | Execute inputRaw/half/twice/odd with native operations, match the actual physical seed procedure, preserve ownership/cache/readiness, selected charge at most 96. |
| WordHashCommonBackendOwnedInitializeInput | plan_meaning; ingress_exact; input_refines | Load the salt from the actual native parameter register, move frame/context sources, and match the actual physical frame load. No precomputed salt is a runtime input. |
| WordHashCommonBackendOwnedInitializeBody | finish_fields; finish_correct_cost; run_correct_cost; run_ready | Execute the installed frameInitialize callback with the produced input and literal selected operation charge. |
| WordHashCommonBackendOwnedInitializeResult | run_fields; reference_actual; run_correct_cost; run_ready | Run the actual native 15-field frame reader and connect its returned value to the initializer output. |
| WordHashCommonBackendOwnedInitializeInner | run_fields; reference_actual; run_correct_cost; run_ready | Compose actual seed, register-salt input, native initializer and frame read, with the same PhysicalInitialize.inner target and combined selected charge. |

The initialization source has no completed seed or reference output as runtime
input. Its runtime result supplies the actual returned frame. It is an inner
procedure: enclosing protected save/restore and initial caller-return work
have not yet been composed, nor has initialized History.

## Round review and next entry

- Attempts 656-661 are individually archived and reviewed in
  `R11_history_initialization_card_review_656_661.json`.
- Source 659 passed 48 statements/13 modules; source 661 passed 66/18.
- Attempt 660 failed because new imports were compiled out of order. Its
  exact sources/logs were preserved before retry. Attempt 661 changed only
  dependency order; every statement/source byte remained identical.
- Card 662-667 retains all six original full deliverables. Its next concrete
  work is native protected initialization, initial output/caller return,
  actual initial Sound and private/prefix continuation, then initialized
  History with the original edit/raw-draw inputs. Cost transfer remains open.

Screen 661 took 105.379 seconds and sampled 5,682,630,656 bytes peak aggregate
server memory. Live cgroups enforced 8 GB, no swap and a 3600-second hard job
limit, with 300 seconds per source and Lean 7168 MB/-j1. The successful
transient unit was collected after exit; saved live-cgroup budget evidence
records the enforced limits.

## Unclosed full gates

Finite source/code construction and ownership, allocation/deallocation and
enclosing lifetimes, total simultaneous RAM, transfer of selected history
charges to the same semantic work, the original-law graph expectation,
ordinary BFS initialization/loops/mixed histories, whole-source/kernel
verification, manuscript fidelity, exact-commit CI/public artifact, human
referee and submission preparation remain required.

Frontend 79 remains unaccepted after attempt 646's kernel timeout. The
1800-second full-kernel limit is unchanged. The disabled 50-minute proposal
has not been approved or executed. Neither paper is claimed fully verified.
No Python, manuscript or runtime-table content changed in this round.
