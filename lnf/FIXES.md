# LNF fixes: paper and code

Issues found while formalizing the LNF algorithms in Lean (`lnf/formal`).
Each entry says where the issue sits:

- **Paper**: the manuscripts in `lnf_paper/` (`irreducibleloopnestingforest.tex`, `reducibleloopnestingforest.tex`).
- **Code**: the implementation in `lnf/` (`lnf_irred.py`, `lnf_red.py`).
- **Lean**: the formal model, where it should change to match the efficient version.

Kinds: **dead** (unreachable or no-op code), **ineff** (wasted work), **wording** (the pseudo-code or prose does not match the code or the proof), **gap** (a proof step is missing or a claim is too strong), **number** (a quoted figure is wrong).

Status: **proved** means a Lean theorem backs the finding. **probe** means only random testing backs it. **open** means it is not settled yet.

Line numbers are as of 2026-11-02.

Scope (user ruling 2026-11-12): neither LNF paper is published, so these entries are revision notes for the drafts,
not errata.  Only the dissertation's algorithm (decremental dominators, `dom/ERRATA.md`) is published, and the
dissertation reports no empirical statistics.

Manuscript revisions (user approval U4, 2026-11-12). Applied to `lnf_paper/*.tex`: I2, I3, I9,
I10, I11, I17, I18, I19 (irreducible) and R1, R2, R4 (reducible). Pre-edit copies are in
`lnf_paper/private_history/pre_fixes_20261112/`, and the diff is in
`lnf/formal/verify/reviews/TEX_REVISION_M14.md`. The claim inventory was migrated without resetting
unchanged rows (`lnf/formal/verify/migrate_sources.py`, decisions in `verify/reviews/M14_decisions.json`).
The pseudo-code restructurings I1, I4, I13, I14, I15 and I16 were then applied together as one
rewrite of `alg:reparent`, both drivers and the proofs that cite them (round M14b, 2026-11-13;
line-by-line review in `lnf/formal/verify/reviews/STATEMENT_REVIEW_M14b.md`), and the proof
replacement I7 in round M16 (below). R3, R5 and R6 need no text change. I6, I8 and I12 are open or
concern the code only. The Python drivers still run the pre-restructuring tail (see I25).

Round M16 (2026-11-13, U4): applied I7 (the `lem:normclimb` statement and proof), I21 (Wei et al.
agreement stated as checked, not proved), I22 (dense-churn and Ramalingam timings) and the R6 wording
(`per_term_cost`). The rows were migrated with `verify/migrate_sources.py`; the decisions are in
`verify/reviews/M16_decisions.json`. Every in-scope row of both papers is now verified or
evidence_checked. The Python/runtime refinement rows are out_of_scope under the scope rulings of
2026-10-22 and 2026-11-09.

Round M17 (2026-11-14, closure handoff `lnf/formal/verify/reviews/OPUS_CLOSURE_HANDOFF_20261113.md`):
applied I23-I26 and R7 below. The rows were migrated with `verify/migrate_sources.py` (four passes:
the edits themselves, then corrections to the drifted Phase-2/3/4 ranges and to the `probe_commit`
range). The decisions are in `verify/reviews/M17_decisions.json`. `migrate_sources.py` now accepts a
new row only with an explicit decision (the new row is `irred:alg:reparent4`).

## Irreducible paper and `lnf_irred.py`

### I1. Phase-4 eviction calls never change anything (paper + code, dead/ineff, proved)

- Paper: `alg:reparent`, Phase 4 deletion variant, lines 1152-1154 (`unpropagateIrreducible(o,e,f,true)` for every record of the landing `o`). `thm:r5`(ii) (around line 2706) describes the lift as "discharging the re-attached records through the eviction variant".
- Code: `lnf_irred.py:471-473`.
- Finding: once Phases 2-3 have left the record dictionary exact, every eviction call at a landing inside the repaired region returns the state unchanged. The delete, wipe and demote branches of the eviction variant are unreachable there. A random probe agreed: 511 calls, 0 changes.
- Lean: `del_evict_noop` (`Phase4Evict.lean`), `del_evict_records` (`Phase3Records.lean`), `eviction_exact` clause (4) (`EvictionExact.lean`).
- Cost of the dead code: each lifted stale vertex iterates every record of its landing `o` and climbs `o`'s chain once per record.
- Fix: delete the loop in both paper and code. Phase 4 then changes header pointers only, as on the insertion side. Reword `thm:r5`(ii) to match.
- Depends on I4. With the code's current Phase-1 set, a landing can be a stage above `top` whose records are still stale (I4). The proof covers landings inside the repaired region only. After the I4 fix every landing is inside it.

### I2. Phase-4 sweep pushes raw sources, not "lifted predecessor groups" (paper, wording, proved)

- Paper: `alg:reparent` line 1157, "ForAll lifted predecessor groups w of v".
- Code: `lnf_irred.py:475` calls `loop_preds_actual(v, 0)`. With `head = 0` the inner climb is skipped (`xprime = xt`, line 349), so the sweep pushes the raw non-back predecessors and the sources of `v`'s records.
- Finding: the completeness proof of the sweep needs the record sources and works with raw vertices. Lifting is not needed, and its correctness is not proved.
- Lean: `cone_complete`, `del_stale_cone` (`Phase4Cone.lean`), `sweepNb`, `del_phase4_records`, `sweepNb_done` (`EvictionExact.lean`).
- Fix: paper wording, "every non-back predecessor of v and every source of v's records".

### I3. Phase-3 pair scan uses record sources, paper says `pred(e)` (paper, wording, proved)

- Paper: `alg:reparent` line 1115, pairs `(f,e)` with `e` an entry of `v`'s records and `f ∈ pred(e)`.
- Code: `lnf_irred.py:346` (`loop_preds_actual` inside `reparent_irreducibles`) iterates the stored record sources `loopentries[v][e]`.
- Finding: both give the same records. Every extra pair the paper's version scans has its source inside the stage and is skipped. The code's version scans fewer pairs, since record sources are a subset of `pred(e)`.
- Lean: `groupPairs`, `mem_groupPairs`, `p3Rec_exact` (`Phase3Records.lean`).
- Fix: paper wording, scan the record's stored sources.

### I4. Tree-edge deletion: rebuild the ancestors of `top` in Phase 3 and drop the dispatch tail (paper + code, structure/ineff, proved)

- Paper: Phase 1 of `alg:reparent` (lines 1073-1091) and the dispatch tail of `alg:dec-driver` (lines 3961-4012). Code: `lnf_irred.py:395-407` (Phase 1) and `538-582` (tail).
- Finding: Phase 1 in the code does not put the ancestors-or-self of `top` into the candidate set unless they show a symptom. After Phase 3 the dictionary therefore holds stale extra records at the ancestors-or-self of `top` whose value changed. A probe over 25,692 tree-edge deletions found 970 extra records and none missing. A separate tail then rebuilds those stages with its own collector (`loopPredsActualDec`, with its `oldhead`/`loopBody` filters) and its own eviction calls.
- The Lean model puts every ancestor-or-self of `top` into the Phase-3 candidate set (`CandSet`). Phase 3 then leaves every stage's records exact, and the Phase-4 lift lands every stale vertex on its post-state header.
- Lean: `tree_delete_exact` (`FinalTypes.lean`). With that candidate set, Phases 1-4 leave every record, every loop type and every header equal to the post-state value. No tail runs.
- Fix: add the ancestors-or-self of `top` to `all` in Phase 1 and delete the tail for tree-edge deletions. The cost is the same order: the tail already visits every DFS ancestor of `top` and claims each vertex once. The eviction calls in the tail (code lines 553-555 and 577-579) go away with it.

### I13. Adopting tree-edge insertion: rebuild `y` and its ancestors in Phase 3 and drop the dispatch tail (paper + code, structure, proved)

- Paper: the tree-edge branch of `alg:inc-driver` (lines 3878-3893: the `B(h)` ancestor scan and the record filter on the path `head ⇝ root`) and its resumption in the main loop (lines 3920-3923). Code: `lnf_irred.py:202-226` (scan and filter) and `261-269` (resumption).
- Finding: this is the insertion counterpart of I4. After `reparentIrreducibles(y)`, the driver climbs every DFS ancestor of `x`, filters the records of every ancestor of the first hit, and runs a separate closure ladder over the ancestors with back edges.
- The Lean model puts `y` and every `J'`-ancestor of `y` into the Phase-3 candidate set (`CandSetIns`). Phase 3 then leaves every record and type exact, and the Phase-4 sweep of `T'(y)` lands every stale vertex on its post-state header. Every stale vertex lies in `T'(y)` even though the ancestors of `y` now count as rebuilt (`ins_contain_all`).
- Lean: `tree_insert_exact` (`InsertFinal.lean`). With that candidate set, Phases 1-4 leave every record, every loop type and every header equal to the post-state value. No tail runs.
- Fix: add `y` and its DFS ancestors to `all` in Phase 1, and delete the tree-edge branch of the driver after `reparentIrreducibles(y)` (scan, filter and resumption). The tail already visits every DFS ancestor of `x` and runs the full closure at each ancestor with a back edge, so the cost stays the same order. This cost comparison is not yet formalized.

### I14. Deletion record walk restarts at every chain stage (paper + code, ineff, proved)

- Paper: `alg:dec-driver` lines 3941-3950. The forward branch calls `unpropagateIrreducible(h,y,x,false)` for every `h` up `y`'s chain while `x ∉ T(h)`, and the back-cross branch runs "the same record-only walk". `alg:unpropagate` (lines 1046-1068) itself climbs from `h` while `h` carries records.
- Code: `lnf_irred.py:497-511` (both branches) calling `unpropogate_irreducible` (lines 305-321).
- Finding: the driver's loop and the routine's loop are nested. Each call climbs the rest of the chain, so a chain of depth `d` costs O(d²) stage visits where O(d) suffice.
- Lean: one call from `H[y]` leaves the post-state records and types at every stage the walk is responsible for. Forward edge: `unpropagate_forward_exact` (`Unpropagate.lean`, used by `forward_delete_algorithm`). Back and back-cross edges: `nt_prepass` (`NonTreeDelete.lean`). Stages containing `x` hold no record `(x,y)`, and the walk leaves them unchanged (frame clause of `unprop_nt_loop`).
- Fix: call `unpropagateIrreducible(H[y], y, x, false)` once. The Lean walk runs while stages carry records. Stopping it at the first stage containing `x` (the commented-out test in code line 308) gives the same state by the frame clause and saves a constant factor. The stopping variant is not a separate Lean function.

### I15. Back and back-cross deletion: rebuild the affected chain stages in Phases 2-4 and drop the dispatch tail (paper + code, structure/ineff, proved)

- Paper: `alg:dec-driver`, the back-cross, back-edge-removed and remaining-back branches (lines 3946-3954 and 3961-3964) and the dispatch tail (lines 3966-4016: rebuild at `head`, climb `dfsParent`, drain the seeds, eviction calls).
- Code: `lnf_irred.py:504-515` and `526-537` (branches), `538-600` (tail; the DFS-parent climb is line 566).
- Finding: only a stage that contains `x` and whose body holds `y` can change its body (`del_body_unaff`, `DelSet.body_keep`). These stages are exactly the stages of `y`'s pre-state header chain from the walk's stop point upward (`DelSet.aff_iff_chain`), so they are known before the update. The tail instead climbs every DFS ancestor of `head` up to the root, header or not, and rescans the back-edge predecessors of each. It also runs eviction calls for every re-hung vertex.
- Lean: `nontree_delete_exact` (`NonTreeDelete.lean`). The model walks once (I14), runs Phases 2-3 of `reparentIrreducibles` with the affected stages as candidates, then runs the Phase-4 sweep seeded with `x`. The sweep pushes only proper descendants of a common ancestor `H` of the affected stages, for example the outermost one. Every record, loop type and header ends equal to the post-state value, and the sweep terminates. No tail, seed drain or eviction call runs. Every stale vertex lies in the backward cone of `x` inside `T(H)` (`nt_stale_cone`): its pre-state membership walk used the deleted edge.
- Fix: replace those branches and the tail with: walk once, take the stages of `y`'s chain from the stop point upward as `all`, run Phases 2-4.
- Cost: the model touches only header-chain stages that contain `x`, a subset of the DFS ancestors the tail climbs. A full cost comparison (Phase-3 closure work against the tail's accumulated `loopBody`) is not yet formalized.

### I5. `findLoopHead` stop test (Lean, consistency)

- Paper `alg:flh` and the code (`lnf_irred.py:30, 280`) stop the climb as soon as `loopHeaders[x_s]` is an ancestor-or-self of `h`. This is an O(1) interval test, and it stops at the earliest point, so it is the efficient choice.
- Lean: the dispatch model `flh` (`FindLoopHead.lean`) already uses the ancestor test. Only the eviction probe `findLoopHead` in `Unpropagate.lean` stops on equality with `h`. The two agree inside `h`'s body (`flhAnc_eq`, `flhP_test`), so the results are unaffected.
- Fix: none in paper or code. The Lean equality probe disappears with I1.

### I6. Read-through branch of `findLoopHeadPartial` may be unreachable (paper + code, dead?, open)

- Paper: `alg:flh` lines 1007-1010. `lem:normclimb`(ii), line 2535. Around line 2682 the paper notes the branch "never fires on any suite". Line 3725 lists its reachability as an open problem.
- Code: `lnf_irred.py:95-97, 367-369`.
- Finding: not settled. The Lean model keeps the branch (`flhP`) and proves it correct when it fires. If it is proved unreachable, delete it from paper and code.

### I7. `lem:normclimb`(i) proof gap (paper, gap, bypassed in Lean)

- Paper: around lines 2516-2600. The induction claims every visited corrected stage contained `x_s` before the update, but never shows that the stage that claimed a corrected `c` did.
- Lean: the step is not needed. The climb stays on post-state stages that contain the start, and ends on a stage whose value did not change. See `liftAgrees_phase3` (`Phase3State.lean`, commit `990775b5`).
- Fix: replace the argument with this one.
- Fix applied (M16, 2026-11-13): the lemma now states (i) that every step moves a corrected element to its innermost post-state stage, so the climb ascends `p_0`'s post-state chain; (ii) the read-through case (a finished stage strictly inside `T'(w)` contains `x_s`, and its construction header is `o`); and (iii) the bare representative case. The proof follows `normLand_walk2`, `walk_to_p`, `sigma_eq_p` and `clause_B1`/`clause_B2`. Row `irred:lem:normclimb` is verified (review exact).

### I8. Insertion-side scans cover the whole subtree (code + paper, ineff, open)

- Paper: `alg:reparent` line 1079 (`scan ← T(top)` on the insertion side). Code: `lnf_irred.py:104` (Phase 1) and `176-180` (Phase 4 insertion sweep). Both visit every vertex of `T(top)`.
- Possible improvement: limit the scans to the moved vertices plus the record domain, as the deletion side does (`thm:scan`). This is unproved and is a candidate improvement only.

### I9. Quoted rate 54.8% is a double rounding (paper, number, proved)

- Paper lines 225 and 3383. 8457/15447 = 54.747...%, which is 54.7% under any rounding rule. The harness prints 54.75, and rounding that again gives 54.8.
- Lean: `noncanonical_rate_double_rounding` (`Evidence/RateArithmetic.lean`).
- Fix: 54.7% (or 54.75%) in both places.

### I16. Dispatch and Phase-3 propagation walks climb the whole chain (paper + code, ineff, proved)

- Paper: `alg:propagate` (the chain climb), as called by the insertion dispatch and by the Phase-3 rebuild of `alg:reparent`. The proof of `prop:worst` charges each call O(n) levels, each level rescanning the source's records: the dominant term O((m+R_max)·n·R_max).
- Code: `lnf_irred.py` `propagate_irreducible`, as called from the dispatch claims and the Phase-3 rebuild.
- Finding: inside these two loops the climb past the first level is redundant. A record that a call would write at an outer stage is written again, when that stage is processed, by the claim of its level representative. Stages run inner first, so every outer stage is processed after the call.
- Lean: the exactness theorems hold for every walk fuel. `nontree_insert_real` holds for any `fuel`, and the call walks `fuel + 1` levels. `tree_insert_case`, `tree_delete_case` and `nontree_delete_case` hold for any `n ≥ 1`. So the one-level variant (`fuel = 0`, `n = 1`) is proved exact. The cost theorems are stated for any fuel. `nontree_insert_cost` gives `nu·scan + |O| + (m+R)·(n + (fuel+1)·scan)` (`DispatchCost.lean`), and `delCost3_le` gives `|O| + n + (m+R)·(1 + F + n·scan)` for Phase 3 (`Phase3Cost.lean`). At one level the record term is (m+R)·(n + R_max), not (m+R)·n·R_max.
- Lean (2026-11-10, `PaperBound.lean`, `Phase1Cost.lean`, `ClaimListCost.lean`): the composed bound is stated in the paper's parameters. For `R_max >= 1` bounding the record incidences of the pre- and post-state collapse (`R, R_pre <= R_max`), climbs bounded by `P <= n + 1` and one-level walks (`W = 0`), every instrumented update plus its Phase-1 count (`phase1Run`) costs at most `30 (n^2 + m + (m + R_max) n R_max)` (`inc_paper_bound_run`, `dec_paper_bound_run`), and the back/cross insertion plus the worklist pops that compute its claim lists costs the same (`nontree_insert_paper_bound`). The DFS backend repair is excluded. `P <= n + 1` is a model hypothesis (canonical preorder numbers).
- Lean (2026-11-13, M16): every climb and walk fuel is now the preorder *rank* (`prk`, `PreRank.lean`: the position of the vertex among the listed vertices in preorder; a proper ancestor has a smaller rank, and every rank is below `n`). The climb range is therefore `P = n` for every jungle, whatever its DFS timestamps (a shared pre/post clock, or sparse order-maintenance labels). The M09 hypothesis `P <= 2n + 2` is discharged: `inc_paper_bound_n`, `dec_paper_bound_n` and `nontree_insert_paper_bound_n` carry no clock hypothesis. The runs also charge each walk's header-chain steps (`ChainCost.lean`, one unit per stage written or rewritten, so `scan = R_max + 1`) and the back/cross claim-list worklists (`IncCostI.nontree`, `driverBound`). The bound is `60 (n^2 + m + (m + R_max) n R_max)`.
- Fix: in the dispatch claims and the Phase-3 rebuild, write the record at the claiming stage only (`propagateIrreducible` with a one-level climb). Keep the full climb in the pre-pass walk from `H[y]` and in the forward-edge walk; their theorems need fuel at least `pre(y)`. Then restate `prop:worst` with the record term O((m+R_max)(n + R_max)). The full-climb variant stays proved too, so this changes only the cost.

### I10. `prop:worst` does not charge the delegated reducible path (paper, gap, proved)

- Paper: `prop:worst`, line 2965.
- Finding: an update with `R_max = 0` is delegated to the reducible routine, whose proved worst case is O(m d² + n² d² + n log n) (`red:cor:worst`), not O(n² + m). A rejected reducible attempt that then falls through to the general path is not charged either.
- Lean: `climb_term_not_absorbed`, `recSize_pos_of_irreducible` (`ZeroRecordCost.lean`).
- Fix: state the bound for the general path and add the reducible routine's cost, or keep both terms explicitly.
- Lean (2026-11-03): the general path does not need the delegation for correctness. Each whole-state repair theorem (`tree_delete_exact`, `tree_insert_exact`, `nontree_delete_exact`, `nontree_insert_real`, and the forward and self branches) assumes only an exact pre-state. None assumes `loopCounts[IRREDUCIBLE] > 0`. The delegation is therefore a performance choice. At `R_max = 0` the general path pays the O(m·n) climb term, while the reducible routine pays O(m d² + n² d² + n log n). Neither dominates the other. Keeping the delegation needs a bridge between the two Lean state representations (`NConf`/`KK` against the reducible `CollapseInputs`/`CollapseState`), tracked by `irred:inline:reducible_delegation` and `red:inline:fallback_switch`.
- Lean (2026-11-10): the delegated reducible routine's cost term the corrected statement must add is now charged: `LNF.Reducible.rehang_itemized_total` (repair terms) and `LNF.Reducible.worst_case_update` (`WorstCase.lean`: charged repair cost plus dispatch pair tests at most 6(m d^2 + n^2 d^2 + n ceil-log n), Delta and S symbolic as in the reducible paper). The composition with the general bound is the sum of the two terms; the inclusion into O(n^2 + m + n^3 m^2) needs d <= m + 1 (tree depth <= tree edges), not proved.

### I11. Record-churn example: "the loops become reducible" (paper, wording, proved)

- Paper: line 2946.
- Finding: this holds only when the source branch hangs from the virtual root. If the branch is reached from the entry by a real edge, `d+k` re-entry records remain and every loop stays irreducible. The Ω bounds hold either way.
- Lean: `ChurnFamily.lean` (`churnv_post_reducible`, `churn_post_irreducible`).
- Fix: say the branch hangs from the virtual root, or state the `d+k` remaining records.

### I12. Code cleanup (code, dead/ineff)

- Commented-out blocks: `lnf_irred.py` lines 105, 117-124, 151, 217-222, 245-251, 408-415, 486-488, 492-496, 518-519, 526-528, 533-536, 556-560.
- Instrumentation in hot paths: `propagate_stats["examined"] += sum(...)` (lines 63 and 335) re-walks every record of `v` on each propagate step. This doubles the inheritance scan by a constant factor. Gate it behind a flag.

### I17. Steensgaard view: "SCC work linear in the edges of irreducibility-containing regions" (paper, cost wording, open)

- Paper: after `thm:scc`/`thm:entries`, "recursive SCC computation ... runs only inside outermost regions containing an irreducible header. Cost: O(n) copy plus SCC work linear in the edges of irreducibility-containing regions per query".
- Lean (`SteensgaardBody/Recursion/Copy.lean`): the recursion is defined (`SteenReg`) and proved to reproduce the maintained forest on regions whose headers store no record (`steen_sound/complete/entries`); a record is an extra entry vertex (`records_give_entry`), so the recursion has work only in record-carrying regions; outermost regions are pairwise disjoint (`outer_disjoint`).
- Finding: "linear in the edges" is true per recursion call (linear-time SCC subroutine, cited); the recursion recomputes components of the shrinking region at every nesting level, so the total is (loop-nesting depth) x (edges) inside such a region (a chain of n nested loops costs Theta(n e)). Fix: say "per level" or bound the total by depth x edges. No maintained-state claim is affected.

### I18. Refined Havlak: the trigger's DFS dependence is an irreducible-state phenomenon (paper, sharpening, proved)

- Paper: "on reducible states the refinement provably only inserts preheaders ... the refinement's trigger is itself DFS-dependent".
- Lean (`ReducibleChar/HavlakSplit/RefinedHavlak/RefinedHavlakWitness.lean`): `refined_reducible` proves the first sentence for every DFS state of the simultaneously split graph (reducible again, original forest unchanged, preheaders `NONHEADER`, each inside exactly the loops strictly enclosing its target). `trigger_iff_dom` shows that on a reducible state the trigger (back-edge predecessor + two non-back predecessors) is a pure dominance property, so it is DFS-independent there; `havlak_trigger_dfs_dependent` exhibits the dependence on Havlak's nine-vertex (irreducible) example: it fires at vertex 5 under the first orientation and nowhere under the second; `havlak_second_figure` shows that the first orientation's split graph, DFS'd with the preheader first, makes the preheader an irreducible header (record `2 -> 3`).
- Finding: the sentence is correct but should say "on irreducible states". Also, `lnf_views.py::refined_havlak_view` on reducible states is justified by `refined_reducible` (forest over original nodes = core, preheaders NONHEADER inside the target's enclosing loop), including when several vertices trigger at once (the split is simultaneous, as `havlak_fix_loops` returns one edge set).

### I19. Steensgaard-to-SGL converter: the "O(n) dominator-level sweep" is not O(n) as coded (paper + code, cost, proved)

- Paper: "it takes the dominator tree as declared input and adds an O(n) dominator-level sweep plus region reach-under work."
- Code (`lnf_offline.py::steensgaard_to_sgl`): for every vertex `x` the sweep re-climbs the Steensgaard parent chain (`checkx`) while the current vertex is not a flattening anchor and its parent is not strictly above it in the dominator tree. The climb end depends only on `par x`, but it is recomputed per vertex.
- Lean (`SglConversion.lean`): the guard is modelled as `ConvIn`/`ClimbTo`; `climb_rec` shows the climb end satisfies `end c = if climbOk c then end (par c) else c`, so a table filled in forest order makes the whole sweep O(n); `touched_irr` shows the converter does nothing on forests without an IRREDUCIBLE header; `chain_total`/`chain_quadratic` prove that the coded sweep costs `(k-1)(k-2)/2` climb steps on the explicit family of `k` nested irreducible clusters at one dominator level.
- Realization by graphs (empirical, instrumented copy of the converter): nested two-entry irreducible loops (`a_i <-> b_i`, root -> a_0, b_0, `a_i -> a_{i+1}`, `b_i -> b_{i+1}`, back edges `a_{i+1} -> a_i`, `b_{i+1} -> b_i`; `n = 2k+1` vertices) give Steensgaard depth `k` and exactly `(k-1)^2` climb steps (k = 2, 4, 8, 16, 32: 1, 9, 49, 225, 961), while the output still equals the direct SGL forest. So the sweep as written is Theta(n * depth).
- Fix: memoize the climb end per vertex (one pass in forest order) or state the sweep as O(n * depth); the O(n) claim is true for the memoized pass. Agreement of the converter with the direct SGL output was also checked (2026-11-12, `lnf/audit` style hunt) on a further 33,000 structured random graphs (n = 5..22, shuffled DFS orders, tree/chain/dense/forward generators): zero mismatch; and on 6,420 random rooted graphs (n = 3..8), all three outputs (parent, type, cluster sets): no mismatch; this is evidence, not a proof (superseded: see the 2026-11-13 update).

- **Update 2026-11-13 (round M04, `SglConvA`-`SglConvR`, proved; revision note, the irreducible paper is unpublished).** The converter, read as pseudo-code (sweep by decreasing dominator level; phase A: `reachUnder` over `findLoopParent` representatives plus the Steensgaard entry lists, removal walk, reparent, DFS back-edge type rule; phase B: flatten), equals the closed-form SGL specification and hence the direct SGL run (`sgl_conversion_correct`, `sgl_conversion_eq_direct`, `sgl_conversion_main`); the Steensgaard parent/type relations are functional, so the hypotheses are satisfiable (`steen_arrays_exist`, laminarity of the regions). Cost, in the pseudo-code model (one unit per read, test, table operation or parent link followed): the climb end is memoized in one parent-first pass of exactly `n` steps (`memo_sweep_cost`, via the region-size rank `steen_rank`); the seed scans and `reachUnder` runs of the whole sweep cost at most `n + 3(D+1)m` (`reach_under_total_cost`: every body vertex is popped once, bodies of distinct headers are disjoint, an entry lies in one region, `sum rdeg <= 2m`), where `D` bounds the `findLoopParent` climb and `D = 2n+1` always works (`climbN_depth`); the removal walks cost at most `n W` with `W = 2n+2` (`removal_total_cost`); `converter_cost_depth` bundles the three. Suggested wording: "the sweep is O(n) when the climb end is memoized in forest order; the region reach-under work is O(m*depth) (at most n + 3(depth+1)m), plus O(n*depth) removal walks". Reducible states: with no IRREDUCIBLE header the converter returns the Steensgaard arrays unchanged (`conv_run_verbatim`, `sgl_view_reducible_verbatim`). The model choices (SCC routine cited as a black box, union-find `find` abstract, the arrays given as the abstract region-recursion outputs, `0` encoding no parent) are recorded in the ledger row.

### I20. Random-suite operation counts in the validation table were stale (paper, evidence, proved)

- Paper (`sec:enum` table): arbitrary-order deletions listed as ~37,000 operations and interleaved updates as ~22,000.
- Transcript (`lnf/audit/count_irred_suites.py`, log `lnf/audit/logs/count_irred_suites.log`): 20,000 + 20,000 = 40,000 and 13,502 + 11,408 = 24,910 operations (`LNF.Evidence.ordered_suite_operations`, `interleaved_suite_operations`).
- Fix applied (round M11, 2026-11-13): the table now reads 40,000 and 24,910; rows migrated with `verify/migrate_sources.py`.
- Also noted: the timing ablation ratio 454x at n = 25,600 did not match the committed log (about 1191x). Fixed in M09 (2026-11-13): the text now quotes 1191x and "three orders of magnitude". Timings are machine-dependent and are not Lean-checked. Regeneration command for the user: `python lnf/run_irred_artifact.py`.

### I21. Agreement with Wei et al.'s re-entry edges was stated as a fact (paper, gap, evidence)

- Paper (`def:collapse`, the paragraph after it): "it coincides with Havlak's algorithm on H, T and with the re-entry edge sets computed by Wei et al., which is what makes the latter usable as an executable oracle".
- Finding: the Havlak half is proved (`LNF.Irreducible.Havlak.havlak_flow_eq_collapse`, including Havlak's irreducible branch). The Wei half is only checked by `lnf/audit/check_wei_collapse.py` against a transcription of the definition: every labeled digraph on `n <= 4` vertices (`2 + 16 + 512 + 65,536 = 66,066`) and 50,000 seeded digraphs for each `n = 5, ..., 8` (`LNF.Evidence.wei_crosscheck_counts`).
- Fix applied (M16): the text now says that the agreement is checked, not proved, and gives its exact scope. Row `irred:inline:oracle_refinement` is evidence_checked.

### I22. Dense-churn and Ramalingam timings did not match the committed logs (paper, number, evidence)

- Paper ("Performance boundaries"): about 3.9 ms per operation against 2.6 ms recomputation; Ramalingam totals of 0.46/3.2/25.5/208 s.
- Logs: `bench_dense_churn.log` (three seeds, n = 400) gives means of 3.4 ms per insertion, 4.3 ms per deletion and 2.9 ms per recomputation; `run_irred_artifact_big.log` lines 173-176 give 0.40/2.9/25.7/205 s.
- Fix applied (M09/M16): the text quotes the logged figures. Lean checks the roundings and orderings (`dense_churn_loses`, `ramalingam_totals_rounded`); the timings themselves are measurements.

### I23. Algorithm 4 (`alg:reparent`) was clipped in the PDF (paper, layout, fixed)

- Paper: the single float ran past the page, so lines 40-47 of the deletion-side Phase 4 were not visible on PDF page 15.
- Fix applied (M17): split into two floats at the Phase-2/3 boundary (`alg:reparent` with Phases 1-2, lines 1-22; continuation `alg:reparent4` with Phases 3-4, lines 23-47). Line numbering continues through `\algstore`/`\algrestore`, and no pseudo-code line changed. Rebuilt and inspected: both floats fit (pages 15-16). The new claim row `irred:alg:reparent4` carries the Phase-3/4 proof roots.

### I24. `prop:worst`: `R_max` premise and Phase-1 charging (paper, gap, proved)

- Paper: `R_max <= nm` was justified only for one exact state, not for the transient record states during an update, and `R_max = 0` (no records, or `m = 0`) made the stated bound degenerate. The Phase-1 sentence charged `O(n^2 + R_max)`, but each symptomatic record adds two tree walks of length `O(n)`.
- Lean (`LNF/Irreducible/RecordObsBound.lean`): every record observation of a run is an edge of the pre- or post-state (`ESup`, preserved by every routine), so it is bounded by `m + m'` (`propObs_le`, `unpropObs_le`, `delObs3_le`, `obsBound_or_le`). Any run can be re-annotated at `R_s = n(m+m')+1 >= 1` (`IncCostI.retarget`, `DecCostI.retarget`, `rs_pos`). `inc_update_structural`/`dec_update_structural` give unconditional closed-form update theorems: runs exist, end exact, and cost at most `60 paperBound n m' R_s <= 240 (n+1)^3 (m+m'+1)^2` (`paperBound_rs_le`). The Phase-1 walks are `phase1_walks_total` (`2 s n` for `s` records).
- Fix applied (M17): the proposition states the positive convention `R_max >= 1` and the structural admissible value `R_s`. The proof charges Phase 1 as `O(n^2 + n R_max)`. The overall bound is unchanged.

### I25. Measurements exercise the older Python tail (paper, scope, fixed)

- Paper: Appendix `app:drivers` disclosed that the artifact's drivers predate the restructured repair pass, but Section 8 presented the replays and timings without that scope.
- Fix applied (M17): Section 8 now says that every replay and timing exercises the artifact's implementation (earlier tail). They are historical measurements of that implementation, not of the restructured listings proved in Lean, and no timing is claimed for the restructured drivers. The same scope is recorded in `lnf/audit/logs/README_irred.md` and the artifact README. The artifact now packages `count_irred_suites.py` and the transcripts `check_wei_collapse.log`, `count_irred_suites.log` and `bench_dense_churn.log`. `run_irred_artifact.py` reproduces the counts and the dense-churn run in its quick tier.

### I26. Stale `lnf_audit/` paths and an overfull line (paper, wording, fixed)

- Paper: twelve artifact paths still named the former top-level `lnf_audit/` (now `lnf/audit/`), and the slash-joined routine names in the `lem:reexec` proof overran the margin by 57pt.
- Fix applied (M17): paths corrected (also in the reducible paper and the live READMEs). Historical logs, frozen witnesses and the replay-pinned Python modules keep their bytes. The routine names are now written as a list.

## Reducible paper and `lnf_red.py`

### R1. Repair-stage prose still uses the refuted "exact at every candidate" equality (paper, gap, proved)

- `RepairStageReview.lean` refutes, with a checked counterexample, the intermediate claim that every candidate is exact during the repair. `lem:repair` was restated with the corrected hedge (`insertion_repair_lemma`, `deletion_repair_lemma`). The ledger row `red:inline:completion` notes that the repair and tree-case prose still consumes the old equality.
- Fix: revise those prose uses to the corrected statement.

### R2. Jungle-dependence example: both cycle vertices with external predecessors (paper, example, proved)

- Paper: the "Jungle dependence" paragraph (reducible paper): a two-cycle {a,b} with external predecessors of both a and b, plus a third entry component pointing at both, "makes one choice reducible and the other not".
- Finding: by the collapse acceptance rule, any edge from outside the loop into the non-header member rejects that jungle choice; a vertex with edges into both a and b lands on the non-header member under either choice, so both choices reject. The kernel-checked diagnostic `bothEntriesPreventAcceptance` (u->a, u->b, a->b, b->a) confirms it. The stated example is therefore not realizable as written.
- Lean: `reducibilityDependence` (chainJungle versus bJungle, one external edge into a): the proved graph/jungle and accept/reject dependence.
- Fix: replace the compound example by the proved simple one (an external predecessor of a only; accepted at header a, rejected at header b).

### R3. Reducible cost model for `cor:worst`, `prop:cb`, `prop:work` and `cost_model` (paper, model, proved)

- Paper: Coarse worst case (`cor:worst`: `|K| <= 2n`, `sum deg^-(K_i) <= 2m`, `sum E(C_i) <= m d`, `B_tests <= n^2 d`, total `O(m d^2 + n^2 d^2 + n log n) + Delta`) and Change-bounded paths (`prop:cb`).
- Computational model (unit-cost RAM over the pseudo-code): one unit per record or predecessor examined, per header-climb or tree-path step (`<= d` per lift on maintained headers), per worklist pop, per seed test and per dispatch pair test; sorting the candidate list `K` is charged by the merge-sort recurrence `msortCmp` (`<= n * ceil(log2 n)`-type, `clg`), not by the standard-library routine; the moved set is a duplicate-free list (a set); one lift is charged per scan; `d` is `max(d_old, d_cur)` over the two jungles and is `>= 1`. `Delta` (DFS-backend repair) and `S` (snapshot) stay symbolic, as in the paper.
- Lean: `worst_case_update` (repair part, with the dispatch pair-test count `B` as hypothesis), `worst_case_update_dispatch` (adds the dispatch sweep scans `D`), with `B` and `D` supplied by `dispatch_B_worst` (`B_tests * d <= n^2 d^2`, iterations `<= d`) and `dispatch_scan_cost` (`D <= n + (d+1) m`); total at most `9 (m d^2 + n^2 d^2 + n clg n)`.
- Itemized `prop:work` and the `sec:complexity` cost-model statement (`cost_model`) are closed by the same model: each itemized term (walks+clearing, sort, seed scans, closures, root paths, per-climb, dispatch pairs `B`, dispatch sweep scans `E(W_disp)d`) has its own theorem; the one-lift-per-scan, abstract dispatch query with lift `<= d`, set-valued moved list and merge-recurrence sort are the model choices above.
- Finding: no paper statement is false under this model; the explicit constant (6, or 9 with the dispatch sweeps) and the `d >= 1` side condition are the only additions to the `O(...)`. The earlier uncharged dispatch-sweep scans are now charged (`DispatchScanWork`).

### R4. `prop:local` (ii): the changed-header set needs the members of loops headed on the reattachment chains (paper, imprecision, proved)

- Paper: `prop:local` (ii): for tree-edge updates the forest changes only on the re-hung region, "headers on the ancestor chains of its re-attachment points" and "members of loops whose headers lie on moved vertices' header chains".
- Finding: the proved whole-action theorems (`insertion_tree_locality_top`, `deletion_tree_locality_top`, built on `insertion_tree_locality`/`deletion_tree_locality` for the repair commit) show the following. A vertex outside the candidate set `K` (moved region, affected set, reattachment candidates) keeps its type, except at the header of the target (insertion) or on the endpoints' header chains (deletion). A vertex whose immediate header changed either has a `K` header among its old or repaired header ancestors, i.e. it is a member of a loop headed on `K`, or (insertion) was captured by the repaired header of the target, or (deletion) had an old header on an endpoint chain. The members of loops headed at the reattachment candidates are part of the changed set; the paper's wording lists the reattachment headers but only the affected-set loops' members.
- Fix: state (ii) with "members of loops whose headers lie on the moved vertices' header chains or on the reattachment chains".

### R5. Backend re-execution (`lem:reexec`): the model reads the routines as recursion; the two dispatch/stack readings are proved equal (model, proved)

- Paper: `lem:reexec` (E1-E4), whose proof is "by inspection of the named routines".
- Model: the insertion traversal `DfsIns.visit` and the deletion traversal `DfsDel.dvisit`/`delRun` are the routines read as structured recursion over a finite carrier with a fuel bound; the explicit traversal stack of the routines is the task machines `DfsIns.stepTask`/`DfsDel.stepTask`, proved to compute exactly the recursion (`stack_run`, `DfsIterative`). Two readings differ from the literal text and are proved equal: (i) the model decides a frame's kind by membership in the graph-search list `gs` where `insHybridDFS` tests `isAncestor(u, t)` in the current tree -- `visit_adq`/`e2_dispatch_adequate` prove the two traversals identical from the initial state (every visited graph-search vertex is a current-tree descendant of `t`, no visited other vertex is); (ii) "deepest open vertex" is the vertex of the first loop/exit frame of the explicit stack (`openTopI`/`openTopD`), at which `e1_ins_stack`/`e1_ins_adopt_parent`/`e1_del_enter` place every parent write and every child entry.
- Finding: no paper statement is false; the inspection argument is replaced by theorems on the models above, and the one dispatch difference is discharged by `visit_adq`.

### R6. Per-term cost decomposition (`per_term_cost`): model readings and what the families prove (model, proved)

- Paper: the update cost is `O(X_rec + X_chain + X_path + X_pred + X_scan)` plus `O(depth)` per LCA query and the backend repair, "each term individually reaching its stated worst case on an adversarial family".
- Model: the five terms are fields of `CostParts`; every driver branch (`CostSplit`) and Phase 1 (`PerTermParts.phase1Parts`: `X_scan` scanned vertices, `X_rec` records examined, `X_path` the tree-path walks) is split by an identity, and `update_parts_ins/del` give cost + Phase 1 = the five-term total, at most the conservative bound of `prop:worst`.  LCA is the nearest-common-ancestor walk of `X_path`; the backend repair stays symbolic.  In the dispatch an inspected predecessor/record-group pair is charged once, inside its lift (`lift * grpSize`), so `X_pred` there is the inspection count `claimsInsp` (Phase 3 charges its pairs separately).  The paper states a worst case only for `X_rec` (`prop:rescan`); the other ceilings are those of the proof of `prop:worst`.
- Lean: `rf_parts`, `rf_xchain_ge`, `rf_insp_ge` (rescan insertion: `X_rec = p q`, `X_scan = n + 1`, `X_chain >= |V| (p + 2)`, inspections `>= p + 2`), `xpath_family` (deletion of `(v_k, s_1)` from `gConf` with forced post-state `famConf`, `churn_del_forced`: `X_path >= (d+k)(d+k+1)/2` against the ceiling `phase1Parts_xpath_le`), `xscan_family` (the benchmark deletion scans all `n + 4` vertices).
- Finding: no paper statement is false.  Residual: the unit cost of the header-chain stages a propagation walk climbs (`chainSteps <= fuel`, `propParts_le` for one walk) is not threaded through the dispatch/driver sums, and no family makes the separately charged Phase-3 pair term large.
- Resolved (M16, 2026-11-13). Lean: the chain steps of every walk are now charged in the runs and in `X_chain` (`ChainCost.lean`). The claim-list worklist pops are charged in the run and in `X_scan` (`claimParts`). `update_parts_ins/del` name the branch's parts (`IncPartsOf`/`DecPartsOf`) rather than an arbitrary five-field record. Paper (this is a text change, unlike the note in the header): the families' `X_chain` and `X_path` values bound model charges from below (`lift * pairs`, ancestor counts), not executed steps. They therefore do not support "each term individually reaching its stated worst case on an adversarial family", and that sentence is replaced by what is proved. Every unit of work is charged to exactly one term, so each term is within `prop:worst`; no tight per-term worst cases are claimed; the one superlinear lower bound is `prop:rescan` (`X_rec`). `X_scan` is defined as the Phase-1 scan plus one unit per chain stage, closure pop and driver step. Row `irred:inline:per_term_cost` is verified (review exact).

### R7. Algorithm `alg:addedgelnf` overran its page (paper, layout, fixed)

- Paper: the insertion float was 15pt taller than the text block, so its bottom rule crowded the folio (no line was lost).
- Fix applied (M17): the last two caption sentences (the caller restores the snapshotted DFS jungle; the probe variant skips the commit) moved verbatim into the lead-in paragraph. The `red:inline:probe_commit` range now starts at that paragraph. The reducible text also had one `lnf_audit/` path corrected (I26).
