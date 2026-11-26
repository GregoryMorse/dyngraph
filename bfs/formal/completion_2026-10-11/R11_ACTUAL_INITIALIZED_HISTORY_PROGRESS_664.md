# Native dictionary initialized-history checkpoint, 2026-10-29

Source screen 664 freshly compiled 87 statements in 23 modules under Lean
`leanprover/lean4:v4.35.0-rc3`, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`. This is the native hash-table
backend used by the BFS work. It does not establish the graph algorithms'
initialization, update loops, runtime or total RAM bounds.

The new history executes native initialization and passes its actual returned
state and frame to every subsequent native dictionary call. The correctness
statement derives initial Sound and subsequent admission conditions. Its
comparison targets are the same `WordHashInteriorHistory.start` and
`WordHashPhysicalHistory.start`, with the original edit/raw-draw list.

## New source-checked statements in this round

| Module | Statements | Obligation |
| --- | --- | --- |
| WordHashCommonBackendOwnedInitializeRaw | run_fields; reference_actual; run_correct_cost; run_ready | Actual native save/restore encloses the seed/frame initializer; output and selected charge belong to the same run. Target: PhysicalInitialize.raw. |
| WordHashCommonBackendOwnedInitializeReturn | run_fields; reference_output; run_correct_cost; run_ready | Transfer the actual returned frame, execute installed returnOutput and recapture ownership. |
| WordHashCommonBackendOwnedInitializeFull | run_fields; reference_actual; run_correct_cost; run_ready | Compose actual initial ingress, protected initialization and caller return. Target: PhysicalInitialize.initial. |
| WordHashCommonBackendOwnedInitializeContinuation | physical_frame; physical_prefix; reference_frame; initialize_continuation | Derive the actual initialized frame, initial Sound, saved prefix, SP and private-state continuation witness. |
| WordHashCommonBackendOwnedInitializedHistory | run_fields; run_ready; model_start; run_refines; run_matches_physical | Execute actual initialization and actual returned-state/frame history, prove final frame/outside-stack heap agreement and preserve ownership/cache/readiness/prefix/SP. |

These are 21 new statements beyond source screen 661's unchanged 66.
`initialize_continuation` derives the starting Sound state from the executed
initializer. The public initialized-history theorem retains explicit OLD
native Rep/Ready/cache/owned and full stack representation assumptions, outside
RAM agreement, Layout, limit at least 4, and initial stack capacity. Cold
constructor/catalog construction is still a separate obligation. No future
admission list, initialized Sound, reference frame or desired-cost contract
is supplied to the runtime history.

## Evidence and limits

- `R11_native_full_initialization_source_validation_663.json`: independent
  reconciliation of 78 statements/21 sources, including the full initializer.
- `R11_actual_initialized_history_source_validation_664.json`: independent
  reconciliation of all 87 statements/23 sources, raw literal types, allowed
  axiom lists, exact source/archive/object identities and live resource evidence.
- `CURRENT_ACTUAL_INITIALIZED_HISTORY_SOURCE_664.json`: immutable scope snapshot.
- `R11_native_step_screen_662/`: exact failed input/logs, archived before repair.
  Its projection proof hit the existing kernel memory limit. The only repair
  in 663 reused the generic join_fields lemma; runtime definitions and statement
  headers were unchanged. No resource limit was raised.
- `R11_native_step_screen_663/` and `R11_native_step_screen_664/`: complete
  submitted/retrieved source and result packages for the successful screens.

Screen 663 took 179.154 seconds, sampled peak 5,721,325,568 bytes. Screen 664
took 181.454 seconds, sampled peak 5,721,329,664 bytes. Live server cgroups
enforced 8 GB, no swap, 3600 seconds per job; sources retained 300 seconds each
and Lean 7168 MB/-j1. Saved live budget evidence records the enforced limits
after successful transient units were collected.

No full imported-kernel audit or subset kernel audit was invoked. New accepted
proof credit is zero; accepted backend 641/3383 and the registered inventory
are unchanged. The source-screen counts are non-additive with that inventory.
Both papers retain their original full verification requirements.

## Exact next proof entry

Card 662-667 has recorded 662, 663 and 664; 665 is next. Continue with
`R11_NATIVE_COST_TRANSFER_ENTRY_665.md`, then review after 667 while preserving
all six original deliverables. Selected whole-history cost transfer,
construction/ownership/lifetimes, total RAM, original-law graph expectation,
ordinary BFS, full-source/kernel verification, manuscript fidelity,
exact-commit CI/public artifact, human referee and submission gates remain open.

The full-kernel timeout remains 1800 seconds. The disabled 50-minute proposal
has not been approved or executed. Frontend 79 remains unaccepted after the
attempt-646 timeout. No whole-paper verification is claimed. No Python,
manuscript or performance-table content changed in this round.
