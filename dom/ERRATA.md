# Formalization notes (scope: the dissertation's decremental dominator algorithm)

**Scope.**  The only published artifact is the dissertation: Appendix `apx:algos`, Figure `alg:dec-idom`
("Decremental dominator update"), with the summary paragraph in `dissertation.tex` (section on dominators, IDF and
SGL repair).  `dominators.py` is read as pseudocode; code may be changed freely, and what is machine-checked is
the **algorithm**.  Entries below are therefore not errata of a published result.  They record (A) what is
verified, (B) one rational reconstruction that made the algorithm provable, (C) where the Lean model reads the
pseudocode slightly differently, (D) negative results that justified the reconstruction, and (E) notes about
baselines that are not in the dissertation.  The cost comparison is in `COMPARISON.md`; the line-by-line
correspondence with the printed pseudocode is in `PSEUDOCODE.md`; ready-to-paste text is in
`../dom_paper/dissertation/appendix_patch.tex` (private manuscript folder).

## A. What is verified (`dom/formal`, standard axioms only, no `sorry`)

* `sgl_dec_main`: for a deletion with `y` still reachable, discovery (`compute_idf`) terminates in `≤ 3n` steps with
  linear work and returns the affected set; the loop terminates for every pop order, makes `≤ |Aff|·n` parent
  changes and `≤ |Aff| + m_A(n+1)` pops, and when the worklist is empty every affected vertex has its new immediate
  dominator as parent; the tree and J-edge update (`sgl_tree_final`) is exact.
* `replay_total` (+ `detach_iff`): the unreachable-subtree case (`x = idom y`, `y` unreachable afterwards) is
  correct: the subtree is cut out, and the calls on its J-targets (each a decremental update of the same kind,
  `Dec.Ctx.ofRem`) leave the tree and J-edges of the surviving vertices equal to those after the deletion.
* `inc_correct`: the incremental update (insertion) and its linear discovery.
* The same statements hold for the baselines `SGL-ORIG` / `SGL-MON` (`sgl_orig_dec`, `sgl_mon_dec`).

## B. Rational reconstruction: the tree-iterative loop made provable (was "ERRATA 9")

The loop printed in Figure `alg:dec-idom` has no termination argument I could prove, and the natural potentials are
false (D below).  A **one-line change** makes it provable for every pop order:

> when a *resolved* `w` (one already in `changed`) is popped, replace its candidate `cand` by
> `LCA(cand, idom(w))` before the move test.

Nothing else changes (first resolutions, the monitor re-add rule, the final J-update).  Effects: every move goes
strictly up the tree, live chains only shrink, hence acyclicity, correctness, `≤ |Aff|·n` moves and
`≤ |Aff| + m_A(n+1)` pops.  It is a formalization improvement, not a bug fix of a published result: on random
insert/delete sequences the meet almost never changes a decision (identical work to the unpatched rule) and the
repaired code agrees with Lengauer–Tarjan on 307,024 random deletions.  The code change is in
`patches/dominators_tree_meet.patch`, **applied to `dominators.py` on 2026-11-12** with the user's authorization
(`METHOD_TREE_SGL` only; the file hash changed from `357db92f...` to `4cd9aa29...`, so the 2026-11-11
protected-source snapshot of `tools/organize_verification.py` no longer matches that one file by design).  After the
patch `verify_treesgl` recertifies the method per operation (61,211 ops oracle-checked, plus the original failing
n=320 configuration); the reference implementation is `verify/tree_meet.py`.
Benchmark re-run with the patched file: `data/dom_bench_results_treemeet_20261112.csv` (same sweep; n=40,160 from one quiet run, n=640 from a separate quiet run). The clamp changed a decision in 311 of 860,341 evaluations (0.04%) over the sweep's `treesgl` workloads (n<=160: 8 of 221,722; n=640: 303 of 638,619), and every treesgl median in the paper's tables (`rem/sgl`) stays within run-to-run noise of `data/dom_bench_results.csv` (e.g. general-mixed n=640: 4.27 -> 4.25; red-mixed n=640: 0.84 -> 0.86), so the committed CSV and the paper tables are left unchanged.

**What the repair does and does not buy** (see `COMPARISON.md`): it gives the loop a proof and worst-case upper
bounds; its pop bound is linear in `m_A` where the original set iteration's is `a²n`, but the *total cost* bound is
of the same order as the original SGL's, and all proved bounds are weaker than recomputing the tree in `O(m α)`.
No asymptotic improvement over the literature is claimed.

## C. Where the Lean model reads the pseudocode differently

1. **`compute_idf` level scan.**  The code restarts `GetNode` from `maxLevel` at every pop (an extra `O(n)` per pop);
   the Lean model (`Dom/Inc/PiggyBank.lean`) uses a monotone level pointer, which is the version with the proved
   bound `≤ 2·Σ(1+deg)` work and `≤ 3n` steps.  Correctness is unaffected.
2. **Extra J-edge before `compute_idf`.**  Insertion adds `(x, y)` to `jsucc` first (`JPlus`), deletion removes it
   first (`JMinus`); in both cases the edge ends in the start vertex `y`, so the closure is unchanged
   (`idfA_plus`, `idfA_minus`).
3. **Summary paragraph vs. figure.**  The paragraph in `dissertation.tex` describes a different, simpler procedure
   ("process affected in topological order of the dominator tree ... enqueue descendants only when `idom(x)`
   changes") than Figure `alg:dec-idom` (a worklist with monitors).  Only the figure is verified; the
   paragraph should be replaced (`../dom_paper/dissertation/appendix_patch.tex`).  **Decision (2026-11-11, user):** this mismatch is
   recorded here, in the formalization notes, and nothing else is done about it in this repository; the dissertation
   text is edited by the author.  Likewise `dominators.py` is left unpatched (the meet is `patches/dominators_tree_meet.patch`).
4. **Values are full dominator sets in the ORIG/MON baselines**; the code's z-relative sets are equivalent (proved at
   the fixed-point level: `rel_outside`, `rel_inj`, `relCnt_eq`).  The step-by-step run of relative sets and the
   `immDom` scan loop are *not* simulated: they belong to the baselines, not to the dissertation algorithm.

## D. Negative results behind the reconstruction (the printed rule, unpatched)

* It is not a monotone iteration: `chain(c)` can move sideways, `Σ|chain|` can increase (`verify/tree_research/
  tree_force.py`, `tree_deep.py`, instance `hand11` in `ub_laws.py`); the snapshot potential is false.
* The monitor re-add rule can leave a resolved *down-wanting* vertex unlisted (`hand11`, pops `3,4,5,7,8,9,2,7,8,10,
  5,11,9`); harmless, because every up- or side-wanting vertex is listed (proved), but the hypothesis "unstable ⇒
  listed" is unsatisfiable.
* The virtual-depth potential `κ` ("every moving pop lowers `κ`") is false on a 13-vertex instance (gather-exit:
  `ub_ctr1.py`, `ub_ctr2.py`); termination of the unpatched rule would need the unproved hypothesis TreeNRP (a vertex
  never acts to a parent it already had; zero failures in all checks).
* On every instance and every pop order tried, the unpatched rule is nevertheless correct, acyclic and terminating;
  the repair removes the need for TreeNRP.

## E. Baselines that are not in the dissertation

* README's `O(mn)` for the set-iterative loop is not established: the proved bound is `O(a²Δn²)` per deletion in the
  unit-cost model (`COMPARISON.md`).  Not a dissertation claim.
* The decremental coverage hypothesis of ORIG/MON is proved (`cover_hcov`, `Ctx.ofDel`): the level filter admits no
  cousins (`aff_idom`) and a child of `z` outside `{y} ∪ IDF(y)` keeps its dominators.
