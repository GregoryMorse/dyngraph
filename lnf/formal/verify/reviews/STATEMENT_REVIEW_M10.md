# M10 statement reviews (irreducible algorithm listings), 2026-11-13

Scope: eight rows of the irreducible paper whose Lean statements model the *cleaned, efficient* algorithm
(FIXES I1-I4, I13-I16).  Each line of the paper listing is tied to a Lean definition or theorem and marked
**match** or **differs (FIXES I<n>)**.  Cost, space and Python detail are out of scope here.  Model facts used
throughout: the Lean state is `LState` (`hdr`, `MState` = types + records), the driver cases are `IncStep` /
`DecStep` (`CompleteUpdate.lean`), the finite universe theorems are `inc_update_universe` /
`dec_update_universe` and the end-to-end invariants are `inc_driver_invariantsI` / `dec_driver_invariantsI`
(`DriverFinal.lean`).  Every exactness theorem is stated for all walk fuels (FIXES I16).

## 1. `alg:inc-driver` (`irred:alg:inc-driver`)

| Paper line | Lean | Status |
|---|---|---|
| `loopCounts[IRR]=0`: attempt the reducible routine, return on success | `delegation_insert` (reducible success state is the exact post-state, `collapse_bridge`), `fallback_insert_tied` (rejection falls through to the general driver); rows `irred:inline:reducible_delegation` (verified), `rejection_has_record` | match |
| `x = y`: retype `x` SELF if NONHEADER | `IncStep.self` (`selfRetype`), `self_insert_case`, `insertSelf_collapse_frame` | match |
| forward/cross with `loopHeaders[y]=NONE`: return | forward: `IncStep.fwd` with `s.hdr y = none` (`propagate` of an empty chain is the identity), `thm:forward` = `propagate_forward_exact`, `fwd_insert_case`; cross: `IncStep.nontree` (empty seed set), `nontree_insert_case` | match |
| forward: `propagateIrreducible(loopHeaders[y], y, x)`; return | `IncStep.fwd`, `propagate_forward_exact`, `fwdSetup_of_exact` | match |
| back: `head ← y`, `worklist ← loopPreds(x,y)` | stage seeds of the real dispatch: `dfoldReal` seeded at every stage with the literal `loopPreds` collector, `dispatch_headers_real` (`DispatchHdrReal.lean`) | match |
| cross: `head ← propagate(...)`, return if NONE, `worklist ← loopPreds(x, head)` | same `IncStep.nontree`; `insRec` (propagation with `claimed` records), `nontree_insert_case` | match |
| tree edge: `reparentIrreducibles(y)` | `IncStep.tree`: Phases 1-4 over `CandSetIns` (`DetachRun`, `delState`, `regSweep`) | match |
| tree edge: `B(h)` scan up `x ⇝ root`, record filter on `head ⇝ root`, `E_h` retype, resumed tail | not modelled: `CandSetIns` puts `y` and every `J'`-ancestor of `y` into the Phase-3 candidate set, `tree_insert_exact` leaves every record, type and header equal to the post-state value | **differs (FIXES I13)** |
| `claimed ← ∅`: single-pop guard | `realCl` claim lists (`realCl_spec`), `lem:kappa` (`Propagate`/`DispatchCost`), `insRec` | match |
| retype `head` REDUCIBLE if NONHEADER/SELF | `kk_typ_char`, the type clause of `inc_driver_invariantsI` (post-state `Exact`) | match |
| pop, skip if claimed, `loopHeaders[v] ← head` | `realCl` (one claim per vertex), `dispatch_headers_real` | match |
| `loopPredsActual(v, head)`: external `w` -> `propagateIrreducible(head, e, f)`, internal `w ≠ head` pushed | `loopPredsActual` + `mem_loopPredsActual`, `loopPredsActual_ofState_mem`, `insRec`, `propagate` with `PropSpec` | match (walk climbs one level or the full chain: FIXES I16) |
| back/cross: climb to `loopHeaders[head]`, continue | stage order `Oc` of `dfoldReal` (the dispatch visits every stage once, innermost first), `level_exact` | match |
| tree edge: resume `B(h)` scan from `dfsParent(head)` | folded into the Phase-3 stage order of `IncStep.tree` | **differs (FIXES I13)** |

Verdict: every line matches or differs by FIXES I13 / I16.  `irred:alg:inc-driver`: verified (restructured model).

## 2. `alg:dec-driver` (`irred:alg:dec-driver`)

| Paper line | Lean | Status |
|---|---|---|
| `loopCounts[IRR]=0`: attempt the reducible routine | `delegation_delete`, `fallback_delete_tied` | match |
| `x = y`: retype `x` NONHEADER if SELF | `DecStep.self` (`selfRetype`), `self_delete_case` | match |
| forward/back-cross with `loopHeaders[y]=NONE`: return | `DecStep.fwd` / `DecStep.nontree` with an empty chain | match |
| forward: `unpropagate(h, y, x, false)` for `h` up `y`'s chain while `¬isAncestor(h,x)` | `DecStep.fwd` = one call `unpropagate s.hdr y x n (s.hdr y) s.ms`, `unpropagate_forward_exact`, `fwd_delete_case`, `forward_delete_algorithm` | **differs (FIXES I14)**: one call from `H[y]`, not a nested chain loop |
| back-cross: same record-only walk, stop point as `head`, `worklist ← loopPreds(x, head)` | `unprop_nt_loop`, `nt_prepass` (`NonTreeDelete.lean`) | match |
| back edge removed: `head ← y`, worklist `{x} ∪ {findLoopHead(p,y)}` | `DecStep.nontree` seeds `wl0 ∋ x`, `DelSet.aff_iff_chain`, `nt_stale_cone` | **differs (FIXES I15)** |
| tree/forward/cross removed: `head ← nca(x,y)`, `reparentIrreducibles(head, x, ...)`, worklist `{findLoopHead(x, head)}` | `DecStep.tree`: Phases 1-4 with `delCand` (ancestors-or-self of `top` plus detached), `tree_delete_exact` | **differs (FIXES I4)** |
| remaining tree/back case: `head ←` first chain element on `x`'s chain | `DecStep.nontree` affected stages `Aff`, `DelSet.aff_iff_chain` | **differs (FIXES I15)** |
| `WL`, demote `head` to SELF/NONHEADER if no back preds | the post-state types are rebuilt exactly (`nontree_delete_exact`, `del_typ_exact_gen`); `demoteIfEmpty` for the record-only walk | **differs (FIXES I15)** |
| dispatch tail loop (`loopPredsActualDec`, `loopBody`, climb `dfsParent`) | no tail: Phase 2-4 rebuild of the affected stages (`nontree_delete_exact`) / of `top` and its ancestors (`tree_delete_exact`); `loopPredsActualDec` kept as a collector (row `loop-preds-actual-dec`) | **differs (FIXES I4, I15)** |
| eviction calls `unpropagate(o, e, f, true)` in the tail and the drain loop | dead code: `del_evict_noop`, `eviction_exact` clause (4) | **differs (FIXES I1)** |
| drain loop for seeds not absorbed | `nt_stale_cone` / `coneSweep` (sweep from the deletion source and movers) | **differs (FIXES I15)** |

Verdict: every line matches or differs by FIXES I1 / I4 / I14 / I15.  `irred:alg:dec-driver`: verified
(restructured model).

## 3. `thm:r5ins` (`irred:inline:complete_insertion`)

| Paper clause | Lean | Status |
|---|---|---|
| Phases 1-3 leave `H_3`; stale = not in `loopBody` and `H_3[v] ∈ corrected` | `Ins4`, `mixMap`, `corrOf`, `bodyOf'` (`Phase4Ins.lean`) | match |
| every stale vertex lies in `T'(y)` | first conjunct of `Ins4`: `ins_contain` / `ins_phase4` (containment from D3') | match |
| the sweep lifts exactly the stale vertices to the first non-corrected chain element | `Reg4` / `reg_phase4` (`Phase4Sweep.lean`): lift exact, non-stale untouched, no unclaimed vertex keeps a pointer at a corrected stage | match |
| pointer-only: landing stage value-unchanged with exact records, NONE carries no records | `Reg4` landing clauses; records exactness `p3Rec_exact`, `tree_insert_exact` | match |
| landing outside `T'(y)` is a `J'`-ancestor of `y`, final correction owned by the tail | `reg_phase4` repair region `T'(y)` with `Out = (fun o => Anc o y)`; under FIXES I13 the ancestors of `y` are in the candidate set and `tree_insert_exact` gives the final state | **differs (FIXES I13)** |
| post-sweep state meets the dispatch tail's precondition | no tail: `tree_insert_exact` (records, types, headers equal to the post-state) | **differs (FIXES I13)** |
| theorem as stated: `r5ins_adopt` (candidate set `CandSetIns`, static targets from a complete Phase-2 run) | `r5ins_adopt` | match |

Verdict: `irred:inline:complete_insertion`: verified; the dispatch-tail clauses are stated through
`tree_insert_exact` (FIXES I13).

## 4. `thm:r5` (`irred:inline:complete_deletion`)

| Paper clause | Lean | Status |
|---|---|---|
| (i) the sweep modifies exactly the stale vertices it visits | `reg_phase4` modification clause, third conjunct of `eviction_exact` (`Reg4`) | match |
| (ii) lift to the first non-corrected element of the chain | fourth conjunct of `eviction_exact` (`regSweep ... = some o`) | match |
| (ii) record discharge through the eviction variant | the eviction batch returns the dictionary unchanged: `del_evict_noop`, `eviction_exact` clause (4) | **differs (FIXES I1)**: dead under the algorithm |
| (iii) every stale vertex is visited (seeds `x` and `M ∩ T'(top)`) | `coneSweep ... = []` (second conjunct), `cone_complete`, `del_stale_cone`, `DelSeed` | match |
| post-Phase-4 state meets the mixed-state invariant of `thm:o5o6`'s climb | no tail: `tree_delete_exact` (records, types, headers exact; FIXES I4) and `nontree_delete_exact` | **differs (FIXES I4, I15)** |
| record dictionary exact after Phases 2-3 | first conjunct of `eviction_exact` (`delDict ... = Records C'.edge ...`) | match |
| Phase-4 sweep pushes raw sources (paper wording "lifted predecessor groups") | `sweepNb` (non-back predecessors and record sources) | **differs (FIXES I2)** |

Verdict: `irred:inline:complete_deletion`: verified (FIXES I1 / I2 / I4 / I15 named).

## 5. `alg:unpropagate` (`irred:alg:unpropagate`) and `unpropagation_program`

Both rows carry the same listing (the second is the inline program).  Lean: `unpropagateGen`
(`Unpropagate.lean`), with `unpropagateGen_eq_unpropagate` identifying `evict = false` with the record-only walk
`unpropagate`.

| Paper line | Lean | Status |
|---|---|---|
| `while h ≠ NONE ∧ h ∈ loopEntries ∧ (¬evict ∨ loopHeaders[findLoopHead(v,h)] ≠ h)` | `unpropagateGen` cases: fuel `0` / `none` stop; `¬∃ e f, ms.ent h e f` stops; `evict ∧ hdr (findLoopHead hdr h n v) = some h` stops | match (fuel replaces the chain length) |
| remove `w` from `loopEntries[h][v]`, drop `v`'s record if it empties | `dropRec` (and the `(v,w)` clause of `dropRecEvict`; buckets are predicates, so an emptied bucket is absent) | match |
| `evict`: delete `loopEntries[h][e]` for `e ∈ dom loopEntries[v]` | `dropRecEvict` (`¬ (h' = h ∧ ∃ f', ms.ent v e f')`), `dropRecEvict_at` | match |
| `loopEntries[h] = ∅`: delete, retype IRREDUCIBLE -> REDUCIBLE, adjust counts | `demoteIfEmpty` (`demote_ent`, `demote_typ_ne`, `demote_typ_has`, `demote_typ_none`); `loopCounts` is derived from `typ`, not stored | match |
| `h ← loopHeaders[h]` | `unpropagateGen ... (hdr h)` | match |
| `evict = true` runs in Phase 4 and the dispatch tail | never changes anything on Phase 2-3 states: `del_evict_noop`, `del_evict_records`, `eviction_exact` | dead under the algorithm (FIXES I1) |
| `evict = false` from the forward and cross deletion dispatches | `unpropagate_forward_exact`, `nt_prepass` (called once per FIXES I14) | match |
| `findLoopHead` stop test | the eviction probe stops on equality with `h`; the paper's ancestor test agrees inside `h`'s body (`flhAnc_eq`, `flhP_test`, FIXES I5) | match (FIXES I5) |

Verdict: both rows verified; the `evict = true` branch is dead under the algorithm (FIXES I1) and needs no
correctness theorem beyond unreachability.

## 6. `phase3_program` (`irred:inline:phase3_program`)

The excerpt is the end of Phase 3 and the two Phase-4 variants of `alg:reparent`.

| Paper line | Lean | Status |
|---|---|---|
| Phase 3 pop loop: claim once, `loopHeaders[v] ← w`, scan `loopPredsActual(v,w)`, external source -> `propagateIrreducible(w,e,f)`, internal `v' ≠ w` pushed unless in `loopBody` | `r4_program`, `p3_loop_exact`, `p3_run_exact` (header side); `p3Rec`, `p3Rec_exact`, `groupPairs`, `pairStep` (records side); every pop order, fuel >= 1 | match (scan of record sources: FIXES I3) |
| `loopBody ← loopBody ∪ {v}`; `corrected ← corrected ∪ {w}` | `p3Popped`, `corrOf` | match |
| Phase 4 insertion sweep over `T(top)` with the staleness guard, climb while `o ∈ corrected` | `Ins4`, `reg_phase4`, `r5ins_adopt`, `tree_insert_exact` | match |
| Phase 4 deletion sweep from `{x} ∪ (moved ∩ T(top))` with `seen` | `coneSweep`, `sweepNb`, `delVisited`, `eviction_exact` | match (raw sources: FIXES I2) |
| eviction calls inside the deletion sweep | dead code | **differs (FIXES I1)** |

Verdict: `irred:inline:phase3_program`: verified.

## 7. `alg:loop-preds-actual-dec` (`irred:alg:loop-preds-actual-dec`)

`loopPredsActualDec` is transcribed with its skip guard, `loopBody` filtering and re-normalization under the new
level (`Collectors.lean`: membership theorem `mem_loopPredsActualDec`, concrete binding
`loopPredsActualDec_ofState_mem` over `CollEnv.ofState`).  The consumer clause (the deletion dispatch tail) does
not exist in the restructured driver (FIXES I15, I4): the stated content of the row is the membership and
binding theorems, which are proved.  Verdict: verified for the stated collector; no consumer theorem is claimed.

## Result

All eight rows are verified as models of the cleaned algorithm; every line either matches or differs by a
named FIXES entry (I1, I2, I3, I4, I5, I13, I14, I15, I16).  The manuscript restructure that makes the paper
listings match the model is round M14b.
