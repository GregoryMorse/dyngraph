# LNF local round plan (Sonnet, 2026-11-09)

This is the active plan for finishing the reducible and irreducible LNF
formalization **locally**. It supersedes the 32-milestone server plan for local
work. That plan is archived in `ROUND_PLAN_SERVER_20261011.md` and
`ROUND_PLAN.json`; the server Goal stays paused, so do not use `server_grind/`.

Target (user directive, 2026-11-02): a fully Lean-verified algorithm for LNF
insertion and deletion, reducible and irreducible, **with complexity bounds**.
Scope (user ruling, 2026-10-22): verify the manuscript's mathematics and
pseudo-code, not the literal Python. Lean may model the cleaned, efficient
algorithm. Record every paper, code or Lean issue in `lnf/FIXES.md`, tagged
paper, code or Lean.

## Scope and computational model (user directive, 2026-11-09; binding)

**What is formalized:**

- the papers' mathematical concepts;
- correctness of the pseudo-code algorithms;
- invariants;
- termination;
- the stated time and space bounds, under an explicit standard computational
  model.

**Not verified** unless the user separately authorizes it:

- Python syntax or interpreter behaviour;
- ABI or compiler-generated code;
- host-language packaging;
- concrete runtime allocation.

Existing lower-level proofs (CPython, native memory, byte or set refinement,
`Source*`/`Native*`/`Python*` modules) may stay as supporting material. Their
existence never adds completion requirements. A row's remaining text that asks
for such detail is satisfied by the pseudo-code-level theorem plus a note.

**Every major proof task names the paper claim it establishes** (claim id),
or the claim for which it is a necessary dependency. State this in the module
docstring and in the `--note`. Work that serves no claim is not done.

**Computational model.** Every cost or space theorem states its model in its
docstring:

- Unit cost per primitive operation on the abstract state:
  - reading or writing one header, type, counter or flag;
  - one step along an adjacency or predecessor list;
  - one record-dictionary or set lookup, insert or delete;
  - one comparison of preorder or interval numbers;
  - one worklist push or pop.
- Dictionary and set operations take the cost the paper's complexity section
  states.
- If the paper relies on hashing, its O(1) is an explicit, named model
  assumption in the theorem statement, not a hidden one.
- Space counts stored words of the abstract state.

**No unjustified assumptions in bounds.** A cost annotation must charge what
the pseudo-code actually does at that step. Every symbol in a bound must be
one of:

- (a) a structural quantity defined from the state and the update
  (n, m, d, R, R_max, |M|, |K|, E(δ), ...);
- (b) a parameter the paper itself leaves symbolic (the backend's repair cost
  Δ, snapshots S);
- (c) a free parameter **with a hypothesis tying it to an instrumented
  quantity, which is discharged**. For example, prove "examines ≤ R_max
  records per level"; never just charge `scan`.

Fuel arguments must be shown sufficient for the real loop (they never cut a run
short), or the algorithm must be proved correct for that fuel.

**Known defect, fixed in L04 step 0 before any other cost work (L05–L07, L11–L13 depend on it).** The irreducible cost layer charges
the free parameter `scan` per walk level:

- `propCost` (`RescanCost.lean`), and everything built on it: `unpropCost`,
  `popCost`, `dispCost`/`insCost`, the `Phase3Cost` and `Phase24Cost` charges,
  and `DriverCost.costBound`.

Nothing ties `scan` to the records the walk actually reads. Until it is fixed,
`inc_correct_costed`/`dec_correct_costed` are conditional bounds, not the
paper's bound.

## How to work: the loop

All commands run from `lnf/formal`.

1. `python tools/round_state.py next` prints the active round card; it
   activates the next round if none is active. Read the card, then read each
   owned row with `python tools/round_state.py row <id>`.
2. Work the card's tasks with the per-module loop below. Commit after every
   module that builds.
3. When the card's acceptance criterion is met, run
   `python tools/round_state.py done Lxx "<what closed, which roots>"`.
4. If the round hits its park rule, run
   `python tools/round_state.py park Lxx "<exact obstacle + next idea>"`.
5. Go back to step 1 immediately. **Never wait for review, approval or a user
   reply to advance.** `done` and `park` have no gate; using them is correct
   behaviour, not a shortcut.

Commit the state file with the work: `git add ROUND_STATE.json`.

## Per-module loop (exact commands)

1. **Write** `LNF/Irreducible/<Name>.lean` (or `LNF/Reducible/<Name>.lean`).
   - Use the **legacy header**: `import LNF.Irreducible.<Dep>` plus
     `set_option autoImplicit false` and `namespace LNF.Irreducible`. This is
     allowed by the temporary LNF exception in the repository `AGENTS.md`
     until `MODULE_MIGRATION_PLAN.md` passes; Lean rejects a `module` file
     that imports the legacy library.
   - Keep every file under 9,000 lines; split at section boundaries.
2. **Build** one module, one job at a time:
   `powershell -Command "python tools\memory_exec.py --stats .lake\dfs_sim_memory.json -- python tools\verify_serial.py --target LNF.Irreducible.<Name> 2>&1 | Select-Object -Last 2"`
   - Errors are in `.lake/lean435_serial/LNF.Irreducible.<Name>.log`; use
     `grep -A25 "error" <log>`.
   - After changing a definition other modules use, run
     `python tools/purge_cache.py LNF.Irreducible.<Changed>` first.
3. **Audit axioms:**
   `python tools/audit_module.py LNF.Irreducible.<Name> "thm1,thm2,..."`.
   It must print `OK`. Allowed axioms are propext, Classical.choice and
   Quot.sound only. Never use `sorry`, `axiom`, `native_decide` or
   `implemented_by`.
4. **Register** (import, audit lines, receipt and claims, then inventory):
   `python tools/register_roots.py LNF.Irreducible.<Name> "thm1,thm2" --claim <row> [--claim <row2>] --note "UPDATE <date> (<Name>.lean): <one sentence per closed clause; name the residual>"`
   - Reducible modules: add `--ns LNF.Reducible`.
   - When a row is fully closed, add `--review exact --status verified`. For an
     evidence row whose arithmetic and provenance are checked, use
     `--status evidence_checked`.
5. **Commit** locally; never push. Use a plain sentence subject. The message
   must end with `Co-Authored-By: <model> <noreply@anthropic.com>`. Stage only
   the files you touched: never stage `rfg_enum/`, `bfs/` or `enum_paper/`.

Never build the root `LNF` module or `LNF.Audit*` locally: they exceed the
memory cap. Their full verification is the user's server or CI step at the end.

## When a row may become verified

A row becomes verified only when all five hold:

- Its proof roots are registered and their axioms audited.
- Every clause of the paper text (`round_state.py row`) has a theorem.
- The `--note` states how the theorem matches the paper, including any model
  differences, and every such difference has a FIXES.md entry.
- No residual clause remains. Python, runtime, ABI and packaging detail
  requested in old remaining text is not a residual (see "Scope and
  computational model").
- For cost and space rows: the bound uses only structural quantities,
  paper-symbolic parameters or discharged hypotheses, and the docstring states
  the computational model.

Where the model is the cleaned algorithm of FIXES I13–I16 and the paper's
statement is otherwise matched, the row may be verified: the note must name
the FIXES entry.

If the paper statement is **false or imprecise as written**, do not stop and
do not fake a proof:

1. Prove a Lean witness of the failure.
2. Prove the corrected statement.
3. Add a FIXES.md entry tagged paper.
4. Leave the row `partial`, with a note that starts `PAPER_FIX: I<n>`.

Never edit the manuscript `.tex` files.

## Anti-loop rules (mandatory)

- **Advance freely.** Finishing, parking or skipping a round never needs
  permission. If unsure whether a round is done, check its acceptance line; if
  met, call `done`.
- **Lemma budget.** After 6 failed builds on the same lemma with the same kind
  of error, change approach: generalize, `generalize` atoms for omega, split
  the lemma, prove only the instance needed, or restate. After 12, park the
  lemma: write it in `lnf/formal/PARKED.md` with the exact error and an idea,
  and continue with the next task of the card.
- **Round budget.** If a round has had about 30 builds or 3 context windows
  without a new registered root, park it with the exact obstacle.
- **No re-checking.** Never re-verify unchanged modules, re-audit old roots,
  or re-read whole histories. Read only the active card, the owned rows and
  the Lean files you need.
- **No questions.** Do not ask the user anything mid-goal. Record decisions
  that belong to the user under "Open user decisions" below, or in PARKED.md,
  and continue.
- **No scope drift.** Out-of-scope work (CPython, native memory, byte-level
  Python refinement, server jobs, checkpoint fetches) is never the next step.
- **Statuses are honest.** Never mark verified to make progress look complete.
  Parked or partial with an exact residual is a valid outcome.

## Lean tips that save rounds

- There is no Mathlib: no `by_contra`, `set`, `ring`, `linarith` or `positivity`.
  Use `Classical.byContradiction`, `obtain`, `omega` and `Nat.mul_le_mul_*`.
- `omega` treats nonlinear products as atoms that must match syntactically:
  - `unfold` abbreviations;
  - ascribe `have` types;
  - `generalize` products;
  - strengthen helper lemmas (for example add a `+ 2 * mR` term) rather than
    fighting atoms.
- Statements using `decide` on Props need `open Classical in`.
- `List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩` replaces
  `List.nodup_singleton`.
- Bash heredocs break on large Lean text. Use the Write and Edit tools for
  `.lean` files.
- Search only specific subdirectories, never `lnf/` or `.`:
  - `LNF/Irreducible`, `LNF/Reducible`;
  - one file at a time.

## Existing anchors (irreducible cost and driver layer)

- **Drivers:** `CompleteUpdate.lean` (IncStep/DecStep, inc_exact/dec_exact)
  and `DriverCost.lean` (IncCost/DecCost, inc_correct_costed/dec_correct_costed,
  costBound n m R P W scan).
- **Phase costs:**
  - `DispatchCost.lean`: insCost, nontree_insert_cost.
  - `Phase3Cost.lean`: delCost3_le.
  - `Phase24Cost.lean`: DetachRunC, regSweepCost_le, coneCost_le.
  - `LoopCost.lean`, `ClosureCost.lean`: closure_cost_mR, closure_cost_paper.
- **Correctness by shape:**
  - tree_insert_exact (`InsertFinal`);
  - tree_delete_exact (`FinalTypes`);
  - nontree_delete_exact (`NonTreeDelete`);
  - nontree_insert_real (`NonTreeInsertReal`);
  - propagate_forward_exact, unpropagate_forward_exact.
- **Reducible drivers:** insert_correct and delete_correct
  (`MaintenanceTheorems.lean`), executeSource{Insertion,Deletion}Reported_frame,
  insertion_repair_lemma and deletion_repair_lemma (`RepairLemma.lean`).
  Work modules are `LNF/Reducible/*Work.lean`, `DepthCosts.lean`,
  `SeedWorkBounds.lean` and `HeaderWalkCosts.lean`.

## Rounds

Effort tags: **L** suits Sonnet at low effort; **M** needs medium; **H** is
hard, and medium may park it (see the end of this file).

### L01 Ledger catch-up from already-proved theorems [L]
Several rows still describe gaps that later theorems closed.

- `phase3_program` asks for the CandSetIns and DelSet instances: they are
  tree_insert_exact and nontree_delete_exact.
- propagate/propagation_program: nontree_insert_real proves records, types and
  headers for back and cross insertion. Its proof never uses the early
  return, so the prefix-closure question is moot.
- unpropagate: the eviction branches are unreachable in Phase 4
  (del_evict_noop); the record-only variant is exact for forward deletion
  (unpropagate_forward_exact). Non-tree deletion uses the restructured repair,
  FIXES I15.
- o2o3: bodies and types are covered by nontree_insert_real.

Tasks:

1. For each owned row, map every paper clause to an existing theorem with
   `round_state.py row`, then Grep in `LNF/Irreducible`.
2. If every clause is covered, register any missing roots and set
   `--review exact --status verified`, with a note naming the theorem per
   clause and the FIXES entry for model differences.
3. If one clause is genuinely missing and small (under about 150 lines),
   prove it in a new module `LedgerCatchup.lean`. Otherwise leave the row
   partial with a precise note.

Accept: every owned row is verified or carries a precise one-clause residual.
Park: not needed; this is bookkeeping.

### L02 Collectors and loopPreds bindings [M]
Rows: loop-preds, loop-preds-actual, loop-preds-actual-dec, collectors.

1. loopPreds non-representative case. Either generalize levelEmit/LiftAgrees
   to two reference points, or prove that the cleaned driver only calls
   loopPreds at a representative seed. realCl seeds come from
   `dfoldReal(O.take ...)`; check `NonTreeInsertReal.lean`. If the cleaned
   driver never uses the non-representative call, prove that and record a
   FIXES entry: dead branch, code/paper.
2. loopPredsActual: the consumer exactness is nontree_insert_real (EnvOk
   abstracts the collector). Prove envReal satisfies EnvOk with the actual
   collector, or cite where it is proved.
3. loopPredsActualDec: the cleaned deletion (FIXES I15) does not call it.
   Prove nothing new; note `superseded by FIXES I15`. Leave the row partial
   with that note, or verified if the paper row only defines the procedure
   and its membership theorem already exists.
4. collectors: bind CollEnv.ofState to the maintained state used by the
   drivers (`StateModel.lean`, `UpdateCasesTree.lean`: envReal uses recsOf).

Accept: each row is verified or has a one-sentence residual.
Park: 30 builds without a root.

### L03 Phase-1 candidate programs (all shapes) [M]
Row: irred:alg:reparent. In the model, the candidate sets CandSet,
CandSetIns and Aff are predicates.

1. Define list-producing Phase-1 programs: the tree-deletion scan exists in
   `Phase1Collect.lean`; add the insertion-side scan over T'(y) plus the
   J'-ancestors of y, and the non-tree deletion scan of y's pre-chain stages
   containing x.
2. Prove `v ∈ program ↔ predicate` and Nodup.
3. Prove a cost bound: number of steps ≤ |verts| + (chain length) per scan
   source, or the paper's O(scan) term.
4. Note that Phase 2 header and records already run over the same claimed
   lists. A single interleaved fold is not required if the two runs read
   disjoint state; prove or cite that, otherwise note it as the residual.

Accept: reparent row verified, or a residual of one named theorem.
Park: 30 builds.

### L04 Remaining irreducible driver charges [M]
Rows: prop:worst, record_size_definition, zero_record_cost.

0. **Instrument `scan` (mandatory, before anything else).**
   - Replace the per-level constant `scan` by the actual number of records
     the step reads. In `propagate` that is the inheritance copy
     (`addRecs ... h v w`: the records stored at `v`); in `unpropagate` it is
     the records removed; for the Phase-3/dispatch pairs, the pairs scanned.
   - Define the instrumented costs (`propCostI`, ...) to mirror the program
     step for step, as `propCost` does today.
   - Prove instrumented ≤ (records present at that vertex) ≤ R_max. Here
     R_max = the maximum `recSize` over the states of the run; prove that
     each intermediate state's records are bounded by the pre-state or
     post-state collapse, or carry R_max as the paper's "stored record
     incidences during the operation".
   - Then re-derive `inc_correct_costed`/`dec_correct_costed` with `scan`
     replaced by R_max. Keep the old `scan`-parametric theorems as lemmas;
     the instrumented theorem is the claim.
   - `propCost_top` and the rescan family already show the per-call count
     is exact on that family; generalize that.
1. **Claim-list computation cost.** realCl is the least fixpoint of the
   loopPreds seeds. Charge its worklist with `closure_cost_mR`
   (`ClosureCost.lean`): a terminal run costs at most
   |seeds| + (m+R)(1+W). Add the term to insCost, or wrap it as `realClCost`
   and add it to IncCost.nontree.
2. **Phase-1 cost** from L03. Add it to IncCost.tree, DecCost.tree and
   DecCost.nontree.
3. Re-prove `inc_cost_le` and `dec_cost_le` with the enlarged costBound.
   Keep the shape O(n² + (m+R)(n+R_max)) or state the new one. Edit
   `DriverCost.lean` or a new `DriverCost2.lean`; keep the old roots.
4. record_size_definition: recSize counts output records, while `scan`/propCost
   count examinations. Cite RecordSize.lean and the cost annotations;
   distinguish them in the note.
5. zero_record_cost: the delegated reducible routine is not charged. Record
   PAPER_FIX: the statement must add the reducible routine's cost term, or
   delegate to L09 if the bridge exists by then.

Accept: prop:worst verified, with the bound stated in R_max (no free `scan`),
the computational model in the docstring, model note FIXES I16 and the
"inside the paper bound" argument. The other two rows are verified or
PAPER_FIX.
Park: 30 builds.

### L05 Irreducible per-term cost decomposition [M]
Row: per_term_cost.

1. Define X_rec, X_chain, X_path, X_pred and X_scan as functions of the
   annotated run, by splitting each cost term of IncCost/DecCost into a
   five-field record.
2. Prove total = sum of the terms + O(1) per step.
3. Adversarial families:
   - X_rec: reuse the rescan family (rf_xrec_prog).
   - X_chain and X_path: reuse the space family (SpaceJungle) if a chain of
     length Θ(n) occurs.
   - Others: if no family is quick, leave the row partial with "families for
     X_pred, X_scan not built".

Accept: the decomposition theorem is registered.
Park: 30 builds.

### L06 Rescan family: instrumented closure loop [M]
Rows: prop:rescan, rescan_family. The remaining gap is that the p
propagate calls come from the paper's prose, not from an instrumented loop.

1. Instantiate the real dispatch cost (dispCost/insCost from L04) on the
   RescanFamily insertion of x→h.
2. Prove that the claim at h issues exactly the p calls, each costing q
   examinations, so the examinations total p·q.

Accept: both rows verified.
Park: 30 builds.

### L07 Fallback recomputation cost and state space [M]
Rows: thm:fallback, prop:space.

1. Cost model of the marking-collapse construction (`MarkingCollapse.lean`,
   executable form): O(n(n+m+R_after)) steps.
2. thm:fallback: the correctness half exists (rep_recompute); add the cost.
3. prop:space:
   - Define the state size as |hdr| + |types| + |record entries| + edges.
   - Prove it is ≤ c(n+m+R), and ≥ R on the family (fam_recSize gives
     R = d·k²).
   - Use the LState fields (`StateModel.lean`).

Accept: both verified.
Park: 30 builds.

### L08 Irreducible driver statements, I1–I4 wrapper, finite universe [M]
Rows: o5o6, inc-driver, dec-driver, complete_insertion, complete_deletion,
finite_graph.

1. **I1–I4 wrapper.** From `Exact C' verts O s'` derive the paper's
   invariants I1–I4, including loopCounts following the type slots. Use
   `ForestInvariants.lean`.
2. **One theorem per direction** composing the backend contract with
   inc_correct_costed/dec_correct_costed: the update is applied to the
   pre-state of an exact state and yields an exact, I1–I4 post-state within
   costBound. The backend instance is the DFS backend's D1–D6 rows, which are
   verified; check `irred:thm:backend` roots.
3. **finite_graph:** state the finite update universe (finite vertex list,
   single-edge insert/delete) and that every update falls in one IncStep/DecStep
   case (edge_taxonomy, `UpdateCases*.lean`).
4. Statement review: the model is the restructured driver, FIXES I13–I16.
   Each row's note must say so. Rows needing lem:reexec (L10) stay partial with
   that single residual.

Accept: all six rows verified, or partial with the residual "lem:reexec only".
Park: 30 builds.

### L09 Collapse bridge and reducible delegation [M/H]
Rows: irred:def:collapse, irred:inline:reducible_delegation,
red:inline:fallback_switch.

1. Bridge: when no stage is irreducible (recSize = 0, `recSize_zero_iff`),
   the irreducible marking collapse equals the reducible CollapseState
   pointwise: headers, types and bodies. Map NConf to CollapseInputs. Read the
   def:collapse row: it lists three sub-gaps (a), (b) and (c). Do them in
   order, one module each.
2. Delegation: with zero irreducible count, the general driver's result
   equals the reducible driver's (insert_correct/delete_correct) result on
   the bridged state.
3. fallback_switch: a rejected reducible update can be replayed by the
   general driver. Compose 2 with the reducible rejection exactness
   (collapse_rejection_iff_not_hu).

Accept: rows verified, or partial with an exact sub-gap.
Park: 40 builds; this is the largest cross-paper step.

### L10 Backend re-execution semantics (E1–E4) [H]
Rows: irred:lem:reexec, irred:inline:backend_window. The DFS backend is
proved (D1–D6, iterative stack). E1–E4 describe the shipped hybrid
re-execution over a suffix window. Read the memory note
"dyngraph-lnf-deletion-backend" if available, and `DFS_BACKEND_PLAN.md`.

1. State E1–E4 on the existing iterative DFS model (`LNF/DFS.lean`,
   `LNF/Reducible/SourceDfs*`).
2. Prove one clause per module.

Accept: both rows verified.
Park: 40 builds. Medium is expected to park here; the user may rerun this
round at higher effort.

### L11 Reducible cost model and itemized work [M]
Rows: red:inline:cost_model, red:prop:work.

1. Mirror the irreducible DriverCost: define `RedIncCost`/`RedDecCost`
   annotations on the reducible pseudo-code drivers (insertReportedClient,
   deleteReportedClient, `InsertionReportedDriver.lean`,
   `DeletionReportedDriver.lean`). Charge each prop:work term: walks and
   clearing, sort, seed scans, closures, root paths, deletion dispatch and
   snapshots.
   State the computational model (see "Scope and computational model") and
   charge pseudo-code operations, not Python/CPython operations.
2. Existing operation-count bounds can be reused **only where they count
   pseudo-code operations of the same model**. Check this before citing:
   the `*Work.lean` modules (≤ 10n + 30m + 7md for tree insertion and
   deletion), DepthCosts and SeedWorkBounds. The `Source*`/`Native*` modules
   count Python-level events and are supporting material only. Prove the
   annotated cost ≤ the itemized sum.
3. The paper's Δ (backend repair cost) and S (snapshots) stay symbolic
   parameters, because the paper leaves them symbolic. Nothing else may be
   symbolic without a discharged hypothesis.

Accept: prop:work verified, or partial naming the uncharged term.
Park: 30 builds.

### L12 Reducible multiplicities and coarse worst case [M]
Rows: red:inline:cost_multiplicity, red:cor:worst.

Prove each bound:

- |K| ≤ 2n;
- Σ deg⁻(K_i) ≤ 2m;
- nonempty-seed attempt headers are distinct;
- each vertex lies in at most d envelopes, so Σ E(C_i) ≤ m·d;
- B_tests ≤ n²d;
- an update costs O(md² + n²d² + n log n) + Δ.

Check the row notes first: several of these bounds are already proved.

Accept: both verified.
Park: 30 builds.

### L13 Reducible change-bounded paths [M]
Row: red:prop:cb.

1. Fast paths cost O(d + deg⁻(h)): self edge, forward edge, cross or back
   edge whose lifted source is already a member, and deletions affecting no
   loop.
2. An accepted back-edge or cross extension costs O((1+E(δ))·d), via lem:term:
   the collected set is the changed set.

Uses the L11 annotation.
Accept: verified.
Park: 30 builds.

### L14 Reducible locality clause (i) [M]
Row: red:prop:local. The existential frame theorems exist. Prove the sharper
claim: the touched set ⊆ the header chains of the edge's two endpoints, plus
the rehang sets.

If false, prove a witness and write a PAPER_FIX entry.
Accept: verified or PAPER_FIX.
Park: 30 builds.

### L15 Reducible rejection protocol (pseudo-code level) [M]
Row: red:inline:rejection_protocol.

1. At the abstract state level, a rejected update restores the exact
   pre-operation jungle and LNF state: snapshot rollback.
2. The verdict is complete for the tree and mixed drivers.

CPython snapshot, cache or physical behaviour is out of scope (L20).
Accept: verified, with the note "pseudo-code level; Python snapshot binding
out of scope per 2026-10-22 ruling".
Park: 30 builds.

### L16 Forest agreement and jungle dependence [M]
Rows: red:inline:forest_agreement, red:inline:jungle_dependence.

1. forest_agreement: relate the collapse to Tarjan's and Havlak's forests.
   Define Havlak's forest as cited (dominance-based loop nesting on reducible
   graphs) and prove equality on reducible reachable inputs. DFS independence
   is already proved.
2. jungle_dependence: the row note says the manuscript's compound example may
   be unrealizable. Search for a witness for at most 20 builds. If none is
   found, record PAPER_FIX: the simpler proved example replaces the compound
   one.

Accept: each row verified or PAPER_FIX.
Park: 30 builds.

### L17 Irreducible views, dominance limits, paper-number rows [L/M]
Rows: views_scope, dominance_limits, record_churn_lower_bound, obs:rate.

- obs:rate: the 54.8% figure is wrong (noncanonical_rate_double_rounding).
  Record PAPER_FIX; the other figures are checked.
- record_churn: wording fix already proposed. Record PAPER_FIX with the
  proved clauses.
- views_scope: prove the reachable-only guards of the views.
- dominance_limits: state exactly what the re-entry records contribute: they
  determine nothing about dominators beyond the witness. Prove the precise
  non-determination statement with the existing witness.

Accept: each row verified, evidence_checked or PAPER_FIX.
Park: 20 builds.

### L18 External conversions and counting inputs [M, park allowed]
Rows: reduced_havlak, reduced_havlak_cost, steensgaard_recursion,
sgl_conversion, refined_havlak, counting_inputs, red reduction_dominators,
red enumeration_bridge.

1. For each row, write the precise definition of the cited external object.
2. Prove the paper's claim only if it follows from definitions already in
   Lean in under about 300 lines.
3. Otherwise leave it open with the note
   `EXTERNAL: needs <object> formalized; statement: <exact Lean statement>`.
4. enumeration_bridge and counting_inputs: the counts come from `rfg_enum`
   (a separate project). Cite the exact rfg_enum theorem or certificate name
   if one exists, read-only. Never edit rfg_enum.

Accept: every row has a proof or an EXTERNAL note with an exact statement.
Park: 40 builds total.

### L19 Evidence rows: arithmetic and provenance [L]
Rows: lifo_coverage and the red/irred `*_evidence`, dominator_procedure,
replay_evidence, view_evidence, cost_family_evidence, real_random_evidence.

1. Following `Evidence/RateArithmetic.lean`, Lean-check every number the
   paper quotes against the harness outputs committed in the repo: sums,
   percentages, totals.
2. Record the command and file that produced each number.
3. Set `--status evidence_checked` when every quoted number is checked and
   its source file exists in the repo. If a source output is missing, note
   `EVIDENCE MISSING: <file/command>` and leave the row open. Do not run
   long harnesses locally.

Accept: every row is evidence_checked or has an exact missing-evidence note.
Park: not needed.

### L20 Out-of-scope refinement rows (dispositions only) [L]
Rows: red python_refinement, red oracle_refinement, red snapshot_binding,
irred python_refinement, irred oracle_refinement, irred
fallback_program_binding.

Per the user rulings of 2026-10-22 and 2026-11-09, Python, interpreter, ABI,
packaging and runtime-allocation refinement is out of scope for Lean. Write one
note per row:
`OUT_OF_SCOPE (user rulings 2026-10-22, 2026-11-09): verifies Python/runtime, not pseudo-code; pseudo-code counterpart = <row/theorem>`.
Do no proof work and do not change statuses.

Accept: notes written. Done in one pass.

### L21 Second pass and final closure report [L]
This round is offered after every parked round has had its second pass.

1. Write `lnf/formal/FINAL_REPORT.md`:
   - a table of all rows: status, roots count, and disposition (VERIFIED,
     EVIDENCE_CHECKED, PAPER_FIX I<n>, EXTERNAL, OUT_OF_SCOPE, PARKED +
     obstacle);
   - the final complexity theorems for both papers;
   - every PAPER_FIX/FIXES entry;
   - the commands the user must run for full verification on a server or in
     CI: the root `LNF` build, `LNF.Audit*`, `check.py`, and
     `inventory.py --check`.
2. Set completion rows to partial, with a note pointing to FINAL_REPORT.md.
3. Run `round_state.py done L21`.

Accept: `round_state.py status` prints `ALL ROUNDS CLOSED`.

## Closure rounds M01–M15 (Opus, 2026-11-12)

The user asked on 2026-11-12 to close every remaining gap so that both papers are
Lean-verified (algorithms read as pseudo-code, never the Python). Rounds L01–L21
are done. These rounds take each of the 42 non-verified rows to a final state.

The work happens in rounds M01–M15. The hard mathematics (M01–M04) is designed in
`SGL_PROOF_PLAN.md`, with every lemma pre-checked by
`lnf/audit/probe_sgl_semantics.py`. All the L-round rules above still apply: the
per-module loop, the anti-loop budgets and the "When a row may become verified" rule.

**Probe-first rule (new).** Before formalizing any new lemma about graphs, check it
with a short probe in `lnf/audit/probe_*.py` on at least 2,000 random rooted graphs,
using the guarded runner. Do not formalize a statement that the probe refutes. Fix
the statement first.

### M01 SGL level lemmas [M]
Rows: irred:inline:sgl_conversion (dependency).

Module `LNF/Irreducible/SglLevels.lean` (new). Cover `SGL_PROOF_PLAN.md` §1 and §3:
- definitions: `lev`, `GE`, `SCC_j`, `rep`, `bj`, `NL`;
- lemmas D2–D8, and `NL ↔ NatBody`.

Reuse `dom_anc`, `dom_trans`, `scc_in_min_subtree'`, `exists_min`, `reach_within`,
`SccIn` and `inside`.

Accept: every lemma listed in §3 is registered as a root on sgl_conversion.
Park: 30 builds.

### M02 Direct SGL equals the closed-form specification [H]
Rows: irred:inline:sgl_conversion (dependency).

Module `SglDirect.lean`. Cover `SGL_PROOF_PLAN.md` §2 and §4:
- the program model of `sreedhar_gao_lee_loops`;
- invariant INV(j), `sgl_reach_eq`, `sgl_flag_complete` and the SCC-step lemma;
- the final theorem `sgl_spec_correct`.

Reuse `SglReachUnder` (`RUIn`, `ru_program`). Treat the SCC subroutine as a specified
black box (it returns the partition into strongly connected components), as the paper
cites it.

Accept: `sgl_spec_correct` is registered.
Park: 40 builds. Re-run the round at high effort.

### M03 Steensgaard level structure [H]
Rows: irred:inline:sgl_conversion (dependency), irred:inline:steensgaard_recursion.

Module `SteensgaardLevels.lean`. Cover `SGL_PROOF_PLAN.md` §5:
- `SteenOut` defined from `SteenReg`;
- S0a–S0d, S1 together with its converse, S2, C1 `climb_rep` and C2 `anchor_iff_top`.

Accept: all of the above are registered.
Park: 40 builds.

### M04 Converter equals the specification, and its cost [H]
Rows: irred:inline:sgl_conversion, irred:inline:views_scope (SGL clause).

Module `SglConverter.lean`, split into two files if it exceeds 1,500 lines. Cover
`SGL_PROOF_PLAN.md` §6 and §7:
- P2a–P2e;
- `sgl_conversion_correct`, which states converter ∘ Steensgaard = SglSpec = SGL;
- `memo_sweep_cost`, and the reach-under bound m·(depth+1).

For sgl_conversion:
- Lean models the memoized sweep. Name FIXES I19 in the note: it is a revision note,
  because the paper is unpublished.
- Then `--status verified --review exact`.

For views_scope:
- Every view now has its verbatim-return clause: Steensgaard via `steen_copy_verbatim`,
  SGL via `touched_irr` plus `sgl_conversion_correct`, refined Havlak via
  `refined_reducible`, reduced Havlak via `rh_reducible_verbatim`.
- The code's raise-on-divergence is Python behaviour (out of scope). Verify the row.

Accept: both rows verified.
Park: 40 builds.

### M05 Steensgaard recursion cost [M]
Rows: irred:inline:steensgaard_recursion.

1. Prove the per-call bound: one recursion call costs linear work in the edges of its
   region, given a specified linear-time SCC subroutine.
2. Prove the total bound: depth × edges of the record-carrying regions.
3. Prove the lower-bound family: a chain of k nested two-entry loops costs Θ(k·e).

The paper's phrase "linear in the edges ... per query" is FIXES I17 (revision note).

Accept:
- If U4 is approved and the sentence is revised, set the row verified.
- Otherwise leave it partial with `PAPER_FIX: I17` and the proved corrected statement.

Park: 20 builds.

### M06 Tarjan and Havlak static forests on reducible inputs [M/H]
Rows: red:inline:forest_agreement.

1. Model Tarjan's interval loop algorithm (`do_tarjan_loops`, read as pseudo-code) as a
   program:
   - reverse-preorder header loop;
   - union-find `find`;
   - back-edge representative seeds;
   - `RUIn` with predecessors restricted to non-back edges.
2. Model Havlak's (`havlak_loops`) the same way, adding its irreducible branch.
3. On reducible reachable inputs (`NoRec`, equivalently `SingleEntry`, from
   `ReducibleChar.lean`), prove that:
   - every body is `NatBody`;
   - the forests equal the maintained forest. Use `natBody_iff`, and `back_iff_dom`
     for the seeds.
4. DFS independence is already proved.

Accept: the row is verified.
Park: 30 builds.

### M07 Collapse construction: reducible specialization and the cited static algorithm [H]
Rows: irred:def:collapse.

1. Bridge to the reducible construction. `collapse_bridge` (L09) proves that the reducible
   collapse is `none` iff the irreducible collapse types something `IRREDUCIBLE`. Close the
   remaining FlowRep tie with `ConfigTie.tie_exists`.
2. Model Havlak's static algorithm (`havlak_loops`, with the irreducible branch and the
   non-back-preds lists) as a program, and prove its output equals `markingCollapse`:
   - stage by stage, in reverse preorder;
   - `find` = the collapsed representative (`flh_eq_rho`).

   "Wei" in the row text refers to the same reverse-preorder construction. If the
   manuscript cites a different Wei procedure, record the exact citation and state it as
   EXTERNAL with the Lean statement.
3. Statement review of the definition against `markingCollapse`.

Accept: the row is verified.
Park: 40 builds.

### M08 Ramalingam reduction over the whole forest [M]
Rows: red:inline:reduction_dominators.

1. Prove one theorem by induction on loop depth, iterating the collapse step and the expand
   step over every loop from the innermost out. Ingredients:
   - `collapse_dominance_region` and `expand_dominance`;
   - `entry_iff_records` and `records_dominance_region`;
   - `recompute_dominance_region`.

   Statement: for reachable states, `DomFrom r E d v` is decided by the maintained headers
   and records. Equivalently, the DAG obtained by collapsing every loop and expanding top-down
   has the same dominator relation.
2. The 8,634-operation harness clause is evidence. It is already checked under
   `irred:inline:dominator_procedure`. Cite it in the note.

Accept: the row is verified, with the note "harness clause = evidence_checked row
dominator_procedure".
Park: 30 builds.

### M09 Remaining cost clauses [M]
Rows: irred:inline:per_term_cost, irred:alg:reparent, irred:prop:worst,
irred:inline:zero_record_cost.

- **per_term_cost (i).** Thread `chainSteps` (`CostParts.propParts_le`) into the
  dispatch/driver sums (`IncCostI`/`DecCostI`), so the five-term total includes the
  stage-climb units.
- **per_term_cost (ii).** Build a family that makes the Phase-3 pair term large (popRecParts),
  or prove that the term is dominated by X_rec and say so.
- **per_term_cost (iii)/(iv).** Statement review. LCA = the nca walk, Δ is symbolic; this is a
  note, not a proof.
- **reparent.** Prove the step count of the Phase-1 tree-path walks to the nearest common
  ancestor: each walk is at most the ancestors of its start (`NJungle.pre_injective`). Register
  it as the Phase-1 term.
- **prop:worst `P ≤ n+1`.** Discharge it. Define the canonical renumbering of preorder values
  (rank among the used values). Prove that every cost theorem depends on preorder only through
  comparisons, so it is invariant under renumbering. Then P ≤ n+1 holds for the canonical
  numbering.
- **zero_record_cost (FIXES I10).** The corrected statement (charge the delegated reducible
  routine, `worst_case_update`) is already proved. The remaining step is `d ≤ m+1` (tree depth
  ≤ tree edges): prove it.

Accept:
- per_term_cost, reparent and prop:worst are verified;
- zero_record_cost is verified if U4 is approved, otherwise `PAPER_FIX: I10`.

Park: 40 builds.

### M10 Statement reviews [M, careful reading]
Rows: irred:alg:inc-driver, irred:alg:dec-driver, irred:inline:complete_insertion,
irred:inline:complete_deletion, irred:alg:unpropagate, irred:inline:unpropagation_program,
irred:inline:phase3_program, irred:alg:loop-preds-actual-dec.

For each row:
1. Open the Algorithm listing or the inline paragraph (`round_state.py row <id>` shows the tex
   line).
2. Write a line-by-line table in `lnf/formal/verify/reviews/STATEMENT_REVIEW_M10.md` with
   three columns: paper line, Lean definition or theorem, and match / differs (FIXES I<n>).

"Lean may model the cleaned, efficient algorithm" (see "When a row may become verified").
The rows that use the restructured drivers (I13–I16) are therefore verified when every line
either matches or differs only by a named FIXES restructure.

Per-row notes:
- **The evict=true branches of unpropagate.** These are proved unreachable on Phase 2–3 states
  (`del_evict_noop`, `eviction_exact`). Review the branch text. A branch that never runs needs
  no correctness theorem beyond unreachability; note it as "dead under the algorithm, FIXES I1".
- **loop-preds-actual-dec.** It is superseded by FIXES I15. Verify the membership and binding
  theorems as the row's stated content. The consumer clause belongs to the restructured driver.
- **o5o6 records side / cross-deletion record-only variant.** Point to
  `nontree_delete_exact`.

Accept: each row verified, or partial with a named PAPER_FIX.
Park: not needed. This round is reading plus notes; add small lemmas only where a line has
no theorem.

### M11 Evidence rows: regenerate and check [L/M]
Rows: red:inline:lifo_coverage, red:inline:all_labeled_evidence,
red:inline:cfg_classes_evidence, red:inline:random_regression_evidence,
red:inline:real_cfg_evidence, red:inline:dominator_evidence,
irred:inline:replay_evidence, irred:inline:view_evidence,
irred:inline:cost_family_evidence, irred:inline:real_random_evidence, irred:obs:rate.

Empirical figures cannot be theorems. Their final state is `evidence_checked`: every quoted
number is Lean-checked (arithmetic) against a committed transcript whose generating command is
recorded.

1. For each "EVIDENCE NOT YET CHECKED/MISSING" note, add a print of the missing count to the
   harness in `lnf/audit/` (allowed: harness code is code, not a verified artifact):
   - 37,000 / 22,000 operation counts;
   - 32,404 self-loop-free classes;
   - the real-CFG replay on the frozen 80-file sample;
   - the 4·2,274,106 − 108 replay reconciliation.
2. Run each harness.
   - Locally under the guarded runner if it is light.
   - Otherwise on `.78` in an isolated folder, under the server rules in `AGENTS.md`. The
     user starts any server job; record the exact command for them.
   - Commit the transcript under `lnf/audit/logs/`.
3. Extend `Evidence/TableArithmetic.lean` / `RateArithmetic.lean` with the new figures.
4. Set `--status evidence_checked`.
5. **obs:rate.** The 54.8% figure is FIXES I9. It becomes evidence_checked once the paper says
   54.7% (U4).

Accept: every row is evidence_checked, or has an exact `EVIDENCE MISSING: <command>` note
waiting on a user-run server job.

### M12 External counts [L]
Rows: red:inline:enumeration_bridge, irred:inline:counting_inputs.

The counts come from `rfg_enum` (a separate, read-only project):
- S(6) = 2,274,106;
- 8, 116, 3,896, 275,878;
- 2, 8, 136, 6,752, 1,014,416.

1. Find the exact certificate for each number. Look in `rfg_enum/formal` (Lean) or in its
   certified b-files and manifests.
2. Record the theorem or certificate name and its SHA-256 in the note.
3. If a Lean theorem in `rfg_enum/formal` states the count, add a reference without importing:
   LNF must not import `rfg_enum`. Status `evidence_checked` with the note
   "EXTERNAL-CERTIFIED: <name>, <hash>".

Never edit `rfg_enum`.

Accept: both rows are evidence_checked with certificate references.

### M13 Out-of-scope rows (decision U5) [L]
Rows: red:inline:snapshot_binding, red:inline:python_refinement,
red:inline:oracle_refinement, irred:inline:fallback_program_binding,
irred:inline:python_refinement, irred:inline:oracle_refinement.

These rows ask for Python/runtime refinement. The user ruled them out of scope on 2026-10-22,
2026-11-09 and again on 2026-11-12 ("not Python code!"). Each row's pseudo-code counterpart is
already verified (see the OUT_OF_SCOPE notes).

After U5 is resolved:
1. Add the status `out_of_scope` to `inventory.py`/`claims.json`. It counts as closed for
   `--require-complete` only when the note names a verified pseudo-code counterpart row.
2. Set the six rows to it.

Accept: inventory accepts the new status and the six rows carry it.

Outcome (2026-11-13): done. Five rows are out_of_scope. `irred:inline:oracle_refinement` became
evidence_checked instead: after M16 its manuscript range claims only the Havlak equality, which is
proved, and a Wei et al. agreement stated as checked, whose counts are checked.

### M14 Apply the revision notes to the manuscripts (decision U4) [M]
Rows: red:inline:jungle_dependence (R2), irred:obs:rate (I9),
irred:inline:record_churn_lower_bound (I11), irred:inline:zero_record_cost (I10),
irred:inline:steensgaard_recursion (I17), and the prose of sgl_conversion (I19) and
refined_havlak (I18). The reducible items R1, R4 and R6 are wording only.

DONE 2026-11-12 (U4 approved). Applied I2, I3, I9, I10, I11, I17, I18, I19, R1, R2 and R4. The
diff is in `verify/reviews/TEX_REVISION_M14.md`, the row decisions in `verify/reviews/M14_decisions.json`.
- Now verified or evidence_checked: jungle_dependence, obs:rate and record_churn_lower_bound.
  refined_havlak stays verified.
- Still partial, with the residual named in the row:
  - zero_record_cost: on the fall-through path, R_max >= 1 rests on the collapse_bridge
    hypothesis (reducible_delegation).
  - steensgaard_recursion: the cost clause is round M05.
  - sgl_conversion: rounds M01-M04.

### M14b Pseudo-code restructuring in the irreducible manuscript (FIXES I1, I4, I7, I13-I16) [L]
Rows: irred:alg:reparent, irred:alg:inc-driver, irred:alg:dec-driver, irred:thm:r5,
irred:thm:o5o6, irred:lem:normclimb, irred:prop:worst, irred:inline:repair_tail_preconditions,
irred:inline:complete_insertion, irred:inline:complete_deletion (all statement reviews against the
Lean model, which already implements the restructured algorithm).

Aim: the manuscript's algorithms become the proved Lean model. The proofs cited are the FIXES
entries' Lean theorems.

1. `alg:reparent`:
   - Phase 1 `all`: add the ancestors-or-self of `top` for a tree deletion (I4, `CandSet`), `y`
     and its J'-ancestors for an adopting insertion (I13, `CandSetIns`), and the stages of `y`'s
     chain from the walk's stop point upward for a non-tree deletion (I15, `DelSet.aff_iff_chain`).
   - Phase 3: a one-level propagateIrreducible (I16).
   - Phase 4 deletion: delete the eviction loop (I1, `del_evict_noop`) and seed the sweep with `x`,
     pushing only proper descendants of the outermost affected stage (I15, `nt_stale_cone`).
2. `alg:dec-driver`:
   - Replace the forward/back-cross loops by one call `unpropagateIrreducible(H[y],y,x,false)`
     (I14).
   - Replace the back/back-cross/tree branches and the whole dispatch tail by "walk once; set
     `all`; run Phases 2-4" (I4, I15: `tree_delete_exact`, `nontree_delete_exact`).
3. `alg:inc-driver`: delete the tree-edge branch after `reparentIrreducibles(y)`, i.e. the B(h)
   scan, the record filter and the resumption (I13, `tree_insert_exact`). The dispatch claims use
   the one-level walk (I16).
4. Proofs:
   - thm:r5(ii): the lift is pointer-only (I1).
   - thm:o5o6: cite `nontree_delete_exact`.
   - lem:normclimb(i): replace the argument with `liftAgrees_phase3` (I7).
   - Delete `repair_tail_preconditions`, or reduce it to a remark if no tail remains.
   - prop:worst proof: drop the "dispatch tail" sentences.
5. Optional sharper bound (I16). First prove in Lean the composition
   O(n^2 + m + (m+R_max)(n+R_max)), from `inc_cost_leI`/`dec_cost_leI` with W = 0,
   `claim_list_cost` and `phase1Run`. Only then restate prop:worst.
6. Rebuild both PDFs. Run `verify/migrate_sources.py` with a decision per changed row, then
   `inventory.py --check`.

Note: `lnf_irred.py` keeps the old structure. Python is not verified (user ruling); FIXES lists
the matching code changes for whoever maintains the artifact.

Accept: every listed row's statement review is exact against the revised text, or the row keeps
a precise residual.

### M15 Completion rows and final verification [L]
Rows: red:inline:completion, irred:inline:completion.

1. Regenerate `FINAL_REPORT.md` (`tools/final_report.py`).
2. **red:inline:completion.** It also asks for the "joint repair/caller edge-contribution
   invariant" in place of the refuted candidate equality. Check that `insertion_repair_lemma` /
   `deletion_repair_lemma` (FIXES R1) cover it, and cite them.
3. Once every other row is closed: the user runs the full server/CI verification (U3), which
   covers the root `LNF`, all `LNF.Audit*` parts, `check.py` and
   `inventory.py --check --require-complete`.
4. Then set both completion rows verified.

Accept: `inventory.py --check --require-complete` passes for both papers.

Outcome (2026-11-13): done. Every other row is closed, `--require-complete all` passes locally, and
both completion rows are verified/exact. U3, the integrated server/CI run, remains the user's
packaging step: it runs no new mathematics.

### M16 Rank fuel, chain-step and claim-list charging, per-term wording (closure) [L] — done 2026-11-13
Rows: irred:prop:worst, irred:inline:per_term_cost, irred:lem:normclimb, and the migrated rows
records_stage_induction, oracle_refinement and real_random_evidence.

- `PreRank.lean`: every climb and walk fuel is the preorder rank `prk` (a proper ancestor has a
  smaller rank, and every rank is below `n`), so `P = n` and the DFS-clock hypothesis is gone
  (`inc_paper_bound_n`, `dec_paper_bound_n`, `nontree_insert_paper_bound_n`).
- `ChainCost.lean`: the header-chain steps of every walk are charged, so the bounds use
  `scan = R_max + 1`. `IncCostI.nontree` pays the claim-list worklists, and `driverBound` adds
  them. `CostSplit`/`PerTermParts` name the parts (`IncPartsOf`/`DecPartsOf`).
- Manuscript (U4): `lem:normclimb` in post-state-chain form (FIXES I7), the Wei agreement stated
  as checked (I21), timings (I22), and the `per_term_cost` sentence replaced by what is proved
  (R6). Rows migrated by `verify/reviews/M16_decisions.json`.

### M17 Closure handoff: audit plumbing, proof links, delivery [L] — done 2026-11-14
Source: `verify/reviews/OPUS_CLOSURE_HANDOFF_20261113.md` (audit `CURRENT_AUDIT_20261113.md`).
Rows: irred:prop:worst, irred:inline:zero_record_cost, irred:thm:backend,
irred:inline:reducible_delegation, irred:alg:reparent, the new irred:alg:reparent4, and the
migrated path/scope/layout rows (`verify/reviews/M17_decisions.json`).

- Audit plumbing: the multi-name `#print axioms` lines are split into single selectors, and
  `CandSet` is registered. `register_roots.py` rejects malformed names and part lines.
  Theorem discovery is section/namespace aware (`audit_layout.theorem_names`), and an alias
  selector covers its target. All 532 uncovered theorems are registered (13,641 selectors).
  The layout test checks the receipt, frozen-witness preservation, claim roots, aliases and
  malformed-line rejection. W1: the frozen witness is excluded from the closure by name and
  receipt-checked (`MODULE_MIGRATION_PLAN.md`). The remote adapter pins were re-reviewed.
- A3 (`RecordObsBound.lean`): record observations are edges of the pre- or post-state, so
  `R_s = n(m+m')+1` is admissible. `inc_update_structural` and `dec_update_structural` are
  unconditional closed-form update theorems.
- A4 (`EncConf.lean`, `DfsDriver.lean`): the finite-carrier DFS backend output is encoded into
  `NConf`, the backend certificates are derived, and the result composes with the driver
  (`dfs_insert_driver`, `dfs_delete_driver`).
- Manuscripts (U4): Algorithm 4 split (I23); prop:worst `R_max >= 1`/`R_s` and the Phase-1
  charge `O(n^2 + n R_max)` (I24); measurement scope (I25); `lnf/audit/` paths and an overfull
  line (I26); reducible float (R7). Diff in `verify/reviews/TEX_REVISION_M17.md`.
- Artifact: three transcripts and `count_irred_suites.py` packaged; the quick runner
  reproduces the counts and dense churn.

## Open user decisions (do not block on these; continue other rounds)

- **U1. Module headers (resolved 2026-11-09).** The user added a temporary
  `AGENTS.md` exception: LNF proof and audit files use legacy headers until
  the migration in `MODULE_MIGRATION_PLAN.md` is verified. Do not migrate
  files during proof rounds.
- **U2. Audit split (RESOLVED 2026-11-14).** Both legacy-header audit parts
  executed successfully in the authorized U3 server run, including all 13,641
  selectors. `compiled_after_split` is true with a fresh receipt; frozen
  historical receipts and witness bytes remain unchanged.
- **U3. Final full verification (PASSED 2026-11-14).** The user-authorized
  `.78` run freshly compiled root `LNF` and the full active library, executed
  both audit parts and passed check.py with `--require-complete all`.
  The report matches the committed/live source, claims and manuscript hashes.
  See `verify/reviews/U3_CLOSURE_20261114.md`. This does not complete the
  separate module migration or authorize resuming the paused research Goal.
- **U4. Manuscript revisions (APPROVED 2026-11-12).** Both LNF papers are unpublished,
  so FIXES entries are revision notes, not errata. The user approved editing the
  manuscripts. Keep a pre-edit copy in `lnf_paper/private_history/`, and record the diff
  under `verify/reviews/`. Never run `inventory.py --refresh` after an edit, because it resets
  every row of the paper. Use `verify/migrate_sources.py OLD_RED OLD_IRRED --decisions D.json --write`
  with a reviewed decision for every row whose text changed.
- **U5. Out-of-scope status (RESOLVED 2026-11-13).** The user: "either way is fine". The
  inventory has an `out_of_scope` status that counts as closed. Such a row must carry an
  `OUT_OF_SCOPE` ruling note that names its pseudo-code counterpart (`inventory.py --check`
  enforces this). Five Python/runtime rows use it (M13).

## Effort guidance

- **Low** suffices for L01, L17, L19, L20 and L21 (bookkeeping, arithmetic,
  dispositions).
- **Medium** is needed for L02–L09 and L11–L16: new Lean definitions with
  omega-heavy cost proofs and multi-lemma compositions.
- **L10, and possibly L09,** may park even at medium. Rerun those rounds at
  high effort, or with a stronger model, after the medium pass.
