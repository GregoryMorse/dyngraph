# Native continuation and history checkpoint, 2026-10-29

Screen 659 freshly compiled 48 statements in 13 modules with Lean
`leanprover/lean4:v4.35.0-rc3`, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`. Exact submitted/retrieved source
bytes, all literal types, allowed axiom lists, imported object identities and
live resource evidence are independently reconciled by
`validate_r11_native_history_source_659.py`.

This is a source/type/axiom development checkpoint. No full imported-kernel
check was invoked, no accepted proof credit is added, and the accepted
backend remains attempt 641 / 3383 combined checks. The registered inventory
is unchanged. Component counts must not be added to that inventory.

## Itemized new source checks

All identifiers below are in their named module's DynamicLexBFS namespace.

| Module | Statements | Obligation checked in screen 659 |
| --- | --- | --- |
| WordHashProtectedCallPrefix | restored_words; reference_prefix | Derive the restored word list and saved RAM prefix through the actual protected call. |
| WordHashCommonBackendOwnedNativePrefix | front_words; caller_prefix_sp; finish_prefix_sp; reference_prefix_sp; run_prefix_sp | Preserve the original saved prefix and SP through the actual frontend, both dispatch branches, protected return/commit, finish and native frame read. Admission comes from the old state. |
| WordHashCommonBackendOwnedNativeContinuation | witness_rep; reference_public; call_continuation | Construct a complete continuation witness with actual saved/cursor/private fields, actual returned frame/flag, prefix, SP and outside-stack heap. Includes the existing selected single-call charge. |
| WordHashCommonBackendOwnedNativeHistory | cons_fields; run_ready; run_refines; run_matches_physical | Recurse on actual returned state/frame and original edits/raw draws. Derive future admission from maintained Sound and layout. Match the same semantic and physical histories. |

These are 14 additional statements beyond the unchanged 34 Step/frame-reader
statements checked in screen 651. History correctness explicitly starts from
a Sound prestate, full stack representation, native ownership/cache/readiness,
layout and initial capacity. It does not assume a list of future admissible
frames. The runtime uses no reference output to select its next frame.

## Evidence and bounded rounds

- `R11_native_history_source_validation_659.json`: independent reconciliation.
- `CURRENT_NATIVE_HISTORY_SOURCE_659.json`: immutable scope snapshot.
- `R11_native_step_screen_659/`: submitted inputs, actual compiled sources,
  full returned results, raw logs and live-cgroup evidence.
- `R11_history_card_review_650_655.json`: six completed attempts, zero new
  accepted checks, all six original deliverables retained.
- `R11_native_continuation_history_RAM_review_656.json`: attempts 656-659
  recorded; 660-661 remain before the next mandatory evidence review.

Screen 659 took 33.162 seconds and sampled 5,678,403,584 bytes peak aggregate
server memory. The live cgroup enforced 8 GB, no swap and a 3600-second job
limit; each source had the unchanged 300-second limit and Lean 7168 MB/-j1.
The successful transient unit was collected after exit; saved live-cgroup
budget evidence is authoritative, rather than post-exit default systemd limits.

## Required next work

1. Execute native seed/frame initialization and actual return/caller work;
   derive initial Sound and the continuation relation from those operations.
2. Transfer the selected actual history charge to the same semantic work;
   output equality alone does not establish this bound.
3. Complete finite source/code construction and ownership, allocation and
   deallocation, enclosing lifetimes and total simultaneous RAM.
4. Transfer the fixed-edit expectation under the original seed law and close
   graph-level bounds and ordinary BFS initialization/loops/mixed histories.
5. Complete full current-source/kernel audit, manuscript fidelity, exact-commit
   CI/public artifact, human graph-algorithms review and submission preparation.

The full-kernel timeout remains 1800 seconds. The separate disabled
50-minute proposal has not been approved and was not executed. Frontend 79
still lacks acceptance after the attempt-646 kernel timeout. Neither this
checkpoint nor that frontend licenses a whole-paper verification claim.
No Python, manuscript or runtime-table content changed in this round.
