# Statement review, round M14b (2026-11-13)

The irreducible manuscript's update algorithms were restructured to the form the Lean model proves
(FIXES I1, I4, I7, I13-I16). Pre-edit text: `lnf_paper/private_history/pre_fixes_20261112/irreducibleloopnestingforest.pre_M14b.tex`.
Both PDFs rebuild without undefined references. Python (`lnf_irred.py`) keeps the old tail and is not verified (user ruling);
the manuscript now says so in Appendix `app:drivers`.

| Paper object (new text) | Lean counterpart | Verdict |
|---|---|---|
| `alg:propagate`, optional `one` flag | one-level variant = `fuel = 0` of `nontree_insert_real` (holds for any fuel); `p3Rec_exact`; cost `nontree_insert_cost`, `delCost3_le` | exact |
| `alg:unpropagate` (record walk only, `evict` removed) | `unpropagate_forward_exact`, `nt_prepass`; eviction variant dead: `del_evict_noop`, `eviction_exact` clause (4) | exact |
| `alg:reparent` Phase 1 | `CandSet` (ancestors-or-self of `top`), `CandSetIns` (`y` and ancestors), `DelSet.aff_iff_chain` (non-tree: `all := aff`) | exact; row stays partial (residual below) |
| `alg:reparent` Phase 3 (`propagateIrreducible(w,e,f,one)`) | `p3Rec_exact`, one-level exactness | exact |
| `alg:reparent` Phase 4 deletion (no eviction loop; guard) | `del_evict_noop`; `coneSweep`/`sweepNb` with guard `not AncO top` (tree, `tree_delete_exact`) and `Anc H w and w <> H` (non-tree, `nontree_delete_exact`, `nt_stale_cone`) | exact |
| `alg:inc-driver` (tree edge: `reparent(y)` and return) | `tree_insert_exact`; back/cross: `nontree_insert_real` | exact |
| `alg:dec-driver` (tree: reparent at nca; non-tree: one walk, `aff`, reparent Phases 2-4) | `tree_delete_exact`, `nontree_delete_exact`, `nt_prepass`, `unpropagate_forward_exact` | exact |
| `thm:o5o6` proof (reduction to R3/R4 on `A`, cone argument) | `nontree_delete_exact`, `nt_stale_cone`, `DelSet` | verified; prose argues the same four steps |
| `thm:covdel` statement (ancestors added by Phase 1) | `candset_covers` | exact |
| `thm:r5` (stale-pointer lift, pointer-only) and `thm:r5ins` | `tree_delete_exact`, `del_evict_noop`, `tree_insert_exact`, `r5ins_adopt` | exact |
| `thm:o2o3` records paragraph (one-level claims, outer copies by the chain passes) | `nontree_insert_real` for any fuel | verified |

## Residuals recorded, not hidden

1. `lem:normclimb`(i): the paper's induction step ("the stage that claimed a corrected `c` contained `x_s` before the update")
   is still the old argument. The Lean proof is `liftAgrees_partial` / `normclimb_del_run` via the mixed-state invariant
   (A)-(C), a different argument. The lemma is verified in Lean; the prose proof of (i) is not yet rewritten (FIXES I7).
2. `prop:worst`: statement unchanged (record term `(m+R_max) n R_max`); the proof text drops the tail. The sharper
   `(m+R_max)(n+R_max)` bound is not restated: Lean proves the composed bound only as `30(n^2+m+(m+R_max) n R_max)`,
   with `P <= n+1` as a hypothesis (M09).
3. `thm:o5o6`/`thm:r5` prose cites the earlier probes (`probe_body_identity.py`, evictions counts) that ran against the
   old artifact. They are evidence about the closed forms, not about the new driver.
4. `alg:loop-preds-actual-dec` removed from the manuscript (no remaining caller); its ledger row is dropped.
