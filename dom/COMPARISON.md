# Comparison: rebuild vs. original SGL vs. the dissertation's tree-iterative loop

Written 2026-11-11.  Everything here is either **proved in Lean** (`dom/formal`, standard axioms only), **measured**
(`verify/bench_rebuild.py`), or **cited from the literature**; the three are labelled.  Where a number is a proved
*upper* bound it is not claimed tight.

## Symbols (one deletion of an edge `(x, y)`, `z = idom y`)

| symbol | meaning |
|---|---|
| `n`, `m` | vertices, edges of the graph |
| `a` | `\|Aff\|`, the affected vertices (`{y} ∪ IDF(y)` at the level of `y`; all are children of `z`) |
| `m_A` | edges entering affected vertices (`a ≤ m_A ≤ a·Δ ≤ m`) |
| `Δ` | maximum in-degree of an affected vertex |
| unit-cost model | one set operation or one `lca` costs `O(n)` (`κ = (Δ+2)(n+1)` per pop); a monitor scan per move costs as stated below |

Earlier notes in this repository wrote "`O(m n³)` vs `O(m² n³)`" with `m` meaning different things on the two
sides; that is the source of the confusion.  Use this page.

## Table 1: worst-case upper bounds per deletion

| method | what it is | correct? | steps (pops) | moves | cost (unit model) | source |
|---|---|---|---|---|---|---|
| **Rebuild** (Lengauer–Tarjan; linear-time variants) | recompute all dominators | yes | – | – | `O(m·α(m,n))`; `O(m)` with the linear-time algorithms | literature (Lengauer–Tarjan 1979; Alstrup–Harel–Lauridsen–Thorup 1999; Buchsbaum et al. 2008) |
| **SGL-ORIG** = original SGL set iteration (`METHOD_SGL_ORIGINAL`) | iterate dominator *sets* of `Aff` to a fixed point | **proved** (`sgl_orig_dec`) | `≤ a(n+1)(a+1)+a` = `O(a²n)` | `≤ a(n+1)` | `≤ pops·(Δ+1)(n+1) + a²(n+1)` = `O(a²Δn²)` (`sgl_orig_cost`) | Lean |
| **SGL-MON** (`METHOD_SGL`) | ORIG with monitor-narrowed re-adds | **proved** (`sgl_mon_dec`) | same bound; never more steps than ORIG (`mon_sim`) | same | `≤ pops·(Δ+1)(n+1) + a²(n+1)²` = `O(a²Δn²)` (`sgl_mon_cost`) | Lean |
| **TREE** as published in the appendix (Fig. `alg:dec-idom`) | live parent tree, `lca` of resolved predecessors | correct on every run tested; **no bound and no termination proof** for the rule as written | none | none | none | Lean negative results: `κ` potential false (ERRATA §D) |
| **TREE-MEET** (one-line repair of the appendix rule) | the same loop, a resolved `w` moves to `lca(cand, idom w)` | **proved for every pop order** (`sgl_dec_main`, `sgl_tree_final`) | `≤ min(a + m_A(n+1), a + a·n(a+1))` | `≤ a·n` | `≤ (Δ+2)(n+1)·pops + (a+m_A)(n+1)·a·n` = `O(n²(Δ·m_A + a² + a·m_A))` (`tree_cost_pair`) | Lean |
| discovery of `Aff` (`compute_idf`, shared by all rows above) | piggy-bank IDF walk on the DJ graph | **proved** (`dec_discovery`) | ≤ `3n` steps | – | work `≤ Σ_t 2(1 + wt t)` = `O(n + m)` | Lean |
| detach case (`x = idom y`, `y` unreachable afterwards) | cut the subtree, then one call per J-target | **proved** (`replay_total`) | per call as above | – | per call as above | Lean |

### What Table 1 does and does not say

* **TREE-MEET vs. ORIG/MON.**  The *pop* bound of TREE-MEET is linear in `m_A`, ORIG/MON's is `a²n`.  So the
  worklist iteration is better by a factor up to `a` when the affected region is sparse (`m_A = O(a)`, i.e. bounded
  in-degree, which is typical of CFGs); when the region is dense (`m_A ≈ a²`) the two bounds coincide.  The
  *total cost* bound is **not** asymptotically better: each move of TREE-MEET is charged a monitor scan
  `(a + m_A)(n+1)`, and `a·n` moves give `O(a²n²)` already for bounded in-degree, the same order as ORIG/MON.  An
  earlier remark that TREE-MEET is "an `m`-fold improvement" was wrong as a statement about total cost and is
  withdrawn.
* **What the repair buys is a proof**, not a faster asymptotic: for the rule printed in the appendix nothing is
  provable (no termination argument; the natural potentials are false), for TREE-MEET everything is, for every
  pop order, and it behaves like the original rule in practice (the meet rarely changes a decision).
* **Versus rebuild:** every proved bound above is **worse than recomputing** (`O(m α)`).  Nothing here beats the
  literature; there is no published per-update bound for the SGL decremental loop to beat, and conditional lower
  bounds (`(mn)^{1-ε}` total time unless the OMv conjecture fails, arXiv 1704.08235) make a worst-case improvement
  over rebuilding implausible for any method.
* **The original SGL's own claim.**  The 1997 paper's abstract claims the incremental (insertion) algorithm is
  faster in the worst case than earlier incremental algorithms; I could not retrieve a stated worst-case
  *deletion* bound from it.  The row "SGL-ORIG" is our proved bound for the original set iteration, which is the
  fair comparison.

## Table 2: measured, wall-clock Python, ms per deletion (ratio to rebuild in parentheses)

Same random edge-deletion sequence and start graph for every method; each final tree/J-edge structure is checked
against Lengauer–Tarjan (`check_dom`) before a timing is reported.  `cfg` = a chain with forward skips and a few
back edges (structured-code-like, `m ≈ 1.4n`); `rand` = uniform random edges (`m ≈ 2n`).  Rebuild = Lengauer–Tarjan
plus the J-edge relation, run after every deletion.

| graph | rebuild | SGL-ORIG | SGL-MON | TREE | TREE-MEET | local recompute |
|---|---|---|---|---|---|---|
| cfg n=300 | 0.24 | 0.04 (0.16) | 0.03 (0.14) | 0.02 (0.09) | 0.02 (0.09) | 0.12 (0.48) |
| cfg n=3000 | 2.85 | 1.84 (0.65) | 2.05 (0.72) | 0.19 (0.07) | 0.18 (0.06) | 1.81 (0.64) |
| cfg n=5000 (seed 5) | 2.88 | 0.44 (0.15) | 0.33 (0.12) | 0.05 (0.02) | 0.05 (0.02) | 0.30 (0.10) |
| cfg n=5000 (seed 6) | 1.94 | 0.03 (0.01) | 0.04 (0.02) | 0.03 (0.02) | 0.02 (0.01) | 0.04 (0.02) |
| cfg n=10000 | 11.1 | 10.1 (0.90) | 11.2 (1.01) | 0.49 (0.04) | 0.70 (0.06) | 4.10 (0.37) |
| cfg n=20000 | 53.7 | 75.7 (1.41) | 86.2 (1.61) | 1.36 (0.03) | 1.27 (0.02) | 24.0 (0.45) |
| rand n=1000 | 2.25 | 4.94 (2.19) | 2.05 (0.91) | 24.6 (10.9) | 24.2 (10.7) | 3.11 (1.38) |
| rand n=3000 | 15.3 | 71.8 (4.70) | 11.6 (0.76) | 337 (22.1) | 338 (22.2) | 21.6 (1.41) |

(Seeds, sizes and the script: `verify/bench_rebuild.py N DELETIONS SEED [cfg|rand]`.  These are single runs on one
machine, Python, random-edge workloads; they show a regime, not a law.  Adversarial families exist where the tree
loops do far more work than rebuilding: `verify/tree_research`.)

## Is SGL obsolete because of rebuild?

* **In the worst case: yes.**  No proved bound for any SGL variant beats recomputing from scratch, even the discovery
  step alone is `Θ(n+m)` in the worst case, and on dense random graphs rebuilding (or MON) wins by a wide margin
  (Table 2, `rand`: TREE is 10–22× slower than rebuild).
* **On the inputs the dissertation targets (sparse, structured CFGs with small affected sets): no.**  The
  tree-iterative loop was 14–100× faster than rebuilding for `n ≥ 3000` here (ratios 0.01–0.07), while the original set iteration
  (ORIG, MON) had already lost most of its advantage at `n ≈ 10000`: its per-pop set operations scale with `n`.
  So the tree-iterative variant of the dissertation is the one that stays useful; the original SGL set iteration is
  close to obsolete as a deletion method.
* **How to present it.**  As a practical, locality-exploiting algorithm with a machine-checked correctness
  proof and proved worst-case upper bounds, *not* as an asymptotic improvement over rebuilding.
