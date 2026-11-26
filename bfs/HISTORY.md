# Historical design and review notes

This is the superseded design/review log, preserved for provenance.
It contains abandoned approaches, incorrect intermediate claims, old
benchmark numbers, and references to retired workflows. It is not the
current contract. In particular, its early flat-partition impossibility
argument is not valid; its list-based tree also failed the claimed
complexity bound. Read SPEC.md and README_ARTIFACT.md for current behavior.

---

# SPEC — Dynamic Lexicographic BFS: the partition, precisely

This document is the ground-truth specification for the agentic workflow
(`demo_lexbfs.py`).  Every analyzer / repair / judge agent receives it.
It replaces the informal "under-split / over-split" vocabulary with
definitions that are executable and testable.

---

## 0. Why the current approach cannot converge (read first)

The code in `bfs_lex.py` tries to maintain a **flat** ordered partition of
the vertices such that (a) nodes in a cell have "the same prior-preds" and
(b) nodes in a cell are freely permutable.  Both goals are unachievable by
any flat partition:

**Counterexample.** `V = {a, b, c}`, single symmetric edge `a<->b`, no other
edges, all three reachable from the root at the same level.  Take the order
`σ = a, b, c`:

- `swap(a,b)` → `b, a, c` is a valid lex BFS (b's pop pulls a to the front).
- `swap(b,c)` → `a, c, b` is **invalid** (after popping `a`, the front cell
  splits into `{b} | {c}`; `c` may not precede `b`).
- Native prior-preds: `pp(a)=∅, pp(b)={a}, pp(c)=∅` — grouping by native
  prior-preds equality puts all three in **different** cells (over-split:
  loses the a/b freedom), which is why `_fix_oversplit` exists.
- Any flat partition either merges `{a,b}` — fine — or `{a,b,c}` — wrong.
  Now add a fourth vertex configured so that `a`'s freedom depends on what
  refined the cell *before* `a` was popped: the permutability of a pair is a
  function of the whole **refinement history**, not of any per-vertex
  attribute.  Free permutability is not transitive, so "cells of freely
  permutable vertices" is not an equivalence relation.  No flat partition
  exists to be maintained.

The relation `u ~ v  iff  pred(u) ∩ V_{<m} = pred(v) ∩ V_{<m}` with
`m = min(σ(u), σ(v))` ("still co-cell when the earlier one was popped") is
the correct *pairwise* statement — note the **common prefix** `V_{<m}`,
NOT each node's own prior-preds — but on the example it gives `a~b`, `a~c`,
`b≁c`: not transitive.  The structure these pairwise facts generate is a
**laminar family (nested slices)**, not a partition.  That laminar family,
annotated with the pivots that created it, is the object to maintain.

This also resolves the "KEY UNSOLVED PROBLEM" comment in `bfs_inc.py`
(~line 174): the level-1 ordering information that "is lost and cannot be
recovered" from prior-preds is exactly the split history that the
certificate below records.

---

## 1. Definitions

Let `G = (V, E)` be a digraph given by `succ` / `pred`, with virtual root
`r`.  An order is a bijection `σ : V' → {1..n}` on the reachable set
(`bfs_int`), inverse `bfs_revint`.  Write `v_t = σ⁻¹(t)` and
`V_{<t} = {v_1, …, v_{t-1}}`.

### D1 — Validity by pivot replay (replaces `is_lex_bfs` as the oracle)

Maintain an ordered partition `Q` of the unvisited vertices.
Initially `Q = [{r}, V∖{r}]`.  For `t = 1 … n`:

1. **Front rule:** `v_t` must belong to the first cell of `Q`
   (reachability convention: replay stops exactly where `do_lex_bfs`
   stops — when the front vertex is unreached; unreached vertices are
   unconstrained).
2. Remove `v_t` from its cell (delete the cell if empty).
3. **Refine:** for each remaining cell `C` (in order) with
   `C ∩ succ(v_t) ≠ ∅` and `C ⊄ succ(v_t)`, replace `C` by the two cells
   `C ∩ succ(v_t)` , `C ∖ succ(v_t)` in that order (hits first), preserving
   internal order.

`σ` is a valid lex BFS order iff the replay never violates the front rule.

**Claim C1 (VERIFIED at M0, 2026-07-10):** replay-validity ⇔ `is_lex_bfs`
(the 4-point/exemption condition in `bfs_lex.py`).  This is the
classical LexBFS characterization, adapted to digraphs.

**M0 outcome — a real bug was found and fixed.**  The first run produced
88,141 disagreements, ALL one-directional (replay rejects, `is_lex_bfs`
accepts).  Root cause: `is_lex_bfs` iterated
`range(len(bfs_revint) - 1, 0, -1)`, so the vertex at the LAST position
was never examined as `a` — e.g. on `1→2→3` the invalid order `(1,3,2)`
was accepted.  With the loop corrected to `range(len(bfs_revint), 0, -1)`
the two oracles agree on **all 273,170** cases (every digraph n ≤ 4 ×
every root-first order of its reachable set) and on 1000 random digraphs
n ≤ 12 with shuffled and near-valid orders.  `check_replay` is ~40–60×
faster at n = 150.

Consequences: every prior empirical claim in `bfs_lex.py` that quoted
`is_lex_bfs` as ground truth (e.g. "adjacent-swap sufficiency proven on
65,536 graphs") was established against the buggy oracle and inherits
doubt — swap tests where the swapped pair touched the final position
were vacuously accepted.  `bfs_lex.py`'s own test suite DOES still pass
under the corrected oracle (re-verified), so the static algorithm's
outputs are genuinely valid; the doubt attaches to the *partition*
verifier claims, which M1 differential testing supersedes anyway.
Conventions pinned by the equivalence: candidate orders cover exactly
the reachable-from-root set with the root at position 1 (`is_lex_bfs`
alone does not enforce reachability or root-first; the replay does).

Replay costs `O(n + m)` with the existing `PartitionRefinement`
(each pivot does `O(outdeg)` split/move work) versus `O(n³)`-ish for
`is_lex_bfs`.  This alone makes exhaustive testing ~100× deeper.

### D2 — The certificate: pivot forest (THE "partition")

Run the replay of a valid `σ` and record every refinement event.  The
**pivot forest** `F(σ, G)` is the ordered laminar forest whose nodes are
cells:

- The root cells are `{r}` and `V∖{r}` (in order).
- When pivot `p = v_t` splits cell `C` into `(C∩succ(p), C∖succ(p))`, the
  two parts become the (ordered) children of `C`, and the split is
  annotated `pivot = p` (equivalently `time = t`, `side ∈ {hit, miss}`).
- Popping `v_t` out of its cell is also an event (annotation `pop`).

Properties (each is a testable assertion; verify at M1):

- **Interval property:** every cell is a contiguous interval of `σ`.
- **Size:** number of split events ≤ m + n; the forest is `O(n + m)`.
- **Slice recovery:** `slice(v)` = the cell containing `v` at time
  `σ(v)−1`; slices nest.
- **Flat views are derived, never primary:**
  - *Perspective A* (the old asserted invariant) = maximal runs where
    consecutive `v_i, v_{i+1}` satisfy
    `pred(v_i) ∩ V_{<i} = pred(v_{i+1}) ∩ V_{<i}`
    (in code: `prior_preds(v_i) == prior_preds(v_{i+1}) - {v_i}` — note
    the `- {v_i}`; comparing native prior-preds without it is the bug that
    spawned the `_split_asymmetric` patch).
  - The fringe of `F` at any time `t` is the live partition `Q_t`.
- **Permutability is answered by `F` + `succ`, not stored:** an adjacent
  swap `v_i ↔ v_{i+1}` is valid iff after re-running the replay's front
  rule locally on `slice(v_i)` with the swapped choice the front rule
  still holds — an `O(local)` check, no global `is_lex_bfs` call.

**The word "partition" in all prompts, code, and assertions now means the
pivot forest.**  `PartitionRefinement` remains the engine that represents
the fringe; it gains a parent/annotation layer (§2).  The three flat
notions previously in play are demoted:

| old notion | status |
|---|---|
| Perspective A (native prior-preds runs) | derived view of `F`; corrected with the common-prefix comparison; kept as a cheap invariant check |
| Perspective B (max interchangeability) | **dropped as an invariant** — not an equivalence relation; answered on demand from `F` |
| oracle swap-closure (`_verify_not_undersplit` + `_fix_oversplit`) | test-time heuristic only; must disappear from the algorithm's hot path |

### D3 — Correctness contract for dynamic operations

An update operation (`add_edge(x,y)` / `remove_edge(x,y)`) is **correct**
iff afterwards:

1. `σ'` is replay-valid on `G'` (D1), and
2. the maintained forest `F'` is *event-equivalent* to
   `build_certificate(σ', G')` built from scratch: same cell intervals,
   same pivot annotations (child order of equal-time events may differ
   only where provably immaterial — start with exact equality and relax
   only with a documented reason).

Differential testing of (2) is the workhorse: it localizes bugs to the
first divergent event, instead of the current binary "not lex BFS".

---

## 2. Required functions (the maintenance API)

To be implemented in a new module `lex_cert.py` (workspace file key
`lex_cert`), using `graph.PartitionRefinement` / `DLinkedList` as the
substrate.  Signatures are contracts; agents may add private helpers.

```
build_certificate(virtual_root, succ, pred, sigma=None) -> (F, bfs_int, bfs_revint, bfs_level)
    Replay (or run) lex BFS recording all events.  O(n+m).
    With sigma given: validate-and-record (raises ReplayError at the
    first front-rule violation, reporting (t, offender, front_cell)).
    Without sigma: behaves like do_lex_bfs but returns F non-destructively.

check_replay(sigma_int, sigma_revint, succ, pred) -> None | ReplayError
    D1 validity, O(n+m).  Replaces is_lex_bfs everywhere except in the
    C1 cross-validation tests.

locate(F, y, t) -> Cell
    The cell containing y at time t (ancestor walk from leaf(y)).
    O(depth); with level-ancestor shortcuts O(log n) if needed later.

reclassify_add(F, x, y, succ, pred) -> Relocation
    Edge x→y added, σ(x) < σ(y): in cell C = locate(F, y, σ(x)), y moves
    from the miss-child to the hit-child of x's split of C (creating the
    hit child if x previously split nothing there).  Then re-descend:
    for each pivot p that refined the hit path after time σ(x), test
    p ∈ pred(y) to find y's new leaf position.  O(depth + indeg(y)).
    Returns the interval [new_pos, old_pos] that must shift.

reclassify_remove(F, x, y, succ, pred) -> Relocation
    Dual: y falls from hit-side to miss-side; if y was the only hit
    member, the split event for (x, C) is deleted (cells merge).

repair_interval(F, lo, hi, succ, pred) -> None
    Re-run the replay restricted to positions [lo, hi]: external pivots
    (< lo) act on the interval exactly as recorded except for the changed
    edge; internal pivots re-refine.  Rebuilds the sub-forest and the
    sub-order.  Cost O(interval + incident edges) — this bounds the
    cascade when a relocation changes which vertices y pivots before.

derive_flat(F) -> ordered flat partition
    The fringe view for compatibility with bfs_inc/bfs_dec call sites
    (_derive_bfs_order_from_parts consumers).

validate_certificate(F, sigma, succ, pred) -> None | CertError   [tests only]
    Structural comparison against build_certificate from scratch (D3.2).

shrink_case(case_json) -> case_json                              [tool, mechanical]
    Delta-debugging: greedily remove vertices / edges / operations while
    the recorded failure (same error class) persists.  Agents debug 4-node
    graphs, not 11-node random soup.
```

Data layout note: extend cells (`DLinkedList.Node` wrappers) with
`parent`, `pivot`, `side`, and keep members only in leaf cells; interval
endpoints are implied by leaf order.  Do **not** store members at internal
nodes (blows up to O(n²)).

### What happens to the existing helpers

- `_dec_merge_adjacent`, `_dec_merge_level`, `_merge_equivalent_sets` →
  replaced by `reclassify_remove` (+ `repair_interval`).
- `_fix_exemption_pairs`, `_fix_inter_set_ordering`, `_fix_adjacent_swaps`,
  `_resolve_pending`, `_split_asymmetric`, `_fix_oversplit` → deleted from
  the algorithm; the phenomena they chased are all "the forest knew, the
  flat partition didn't".
- `_verify_not_undersplit` → survives only inside milestone tests.
- `is_lex_bfs` → survives only in the M0 cross-validation suite.

---

## 3. Milestone ladder (the workflow's success path)

Each milestone is one test file `tests/mN_*.py` with a JSON verdict, same
harness as today.  A milestone is *accepted* only if it and **all earlier
milestones** pass.  The judge's primary criterion is the highest accepted
milestone; minimality/locality are tiebreakers only.

- **M0 — replay oracle.  ✅ ACCEPTED (2026-07-10).**  `check_replay`
  implemented in `lex_cert.py` (reuses `PartitionRefinement` unchanged —
  the replay is `do_lex_bfs`'s loop with `pop()` replaced by a front-cell
  membership assertion); C1 verified: agreement with the corrected
  `is_lex_bfs` on (i) every order produced by `do_lex_bfs` for all
  digraphs n ≤ 4, (ii) *all* root-first orderings of all digraphs n ≤ 4
  (273,170 cases, both directions), (iii) 1000 random n ≤ 12.
  Found and fixed the `is_lex_bfs` last-position off-by-one (see §1).
  Acceptance test: `tests/m0_test.py` (36,970 checks, self-contained
  corrected reference, also detects oracle drift in a workspace).
- **M1 — static certificate.  ✅ ACCEPTED (2026-07-10).**
  `build_certificate`, `validate_certificate`, `derive_flat`,
  `cert_equal`, `Certificate.slice_members/cocell_at_pop` in
  `lex_cert.py`.  The forest is an annotation layer over
  `PartitionRefinement` (side-map live cell → forest `Cell`; event kinds
  rootsplit/pop/hit/miss; members only at leaves; empty-miss events are
  deterministic and kept, so no pruning and stable pointers).  Verified
  on all digraphs n ≤ 4 + 500 random n ≤ 14:
  (1) self-generating mode reproduces `do_lex_bfs`'s traversal
  byte-for-byte (order, bfs_level, tree levels) while preserving the
  full history — the "live partition preservation" problem dissolves;
  (2) given-order rebuild is event-identical (D3.2 comparator);
  (3) interval property: forest DFS leaf order == σ;
  (4) size ≤ 2(n+m)+3;
  (5) `derive_flat` == the independent common-prefix formula
  (convention pinned: the root is isolated by the rootsplit, not by its
  labels — the naive formula would merge the root with label-∅ peers);
  (6) slice recovery matches the label-class definition;
  (7) `build_certificate(order=...)` raises exactly where
  `check_replay` rejects (all orders, n ≤ 3).
- **M2 + M4 — decremental, ALL edges.  ✅ ACCEPTED (2026-07-10).**
  Solved together — the tree/non-tree distinction dissolved.  Key
  theorem-shaped fact: removing x→y changes ONLY y's label, hence
  exactly ONE forest event (pivot x's split of y's cell at T = σ(x),
  an O(1) hit→miss correction with 4 sub-cases incl. empty-miss), and
  every position ≤ T stays replay-valid verbatim.  Algorithm in
  `bfs_dec.py:do_dec_remove_edge_cert`: Pass 1 = fringe reconstruction
  at time T (`cell_at_time` walk per suffix vertex) + O(1) correction +
  y tree-parent pre-step; Pass 2 = resume the replay from T+1 with
  inline event recording, first-hit tree reparenting ("settled" =
  parent in prefix), level assignment, bfs_level stitching (truncate
  boundaries < T; decremental monotonicity makes this safe), lazy
  reachability, and unreachable cleanup.  Same scan+rewrite shape as
  the nolex reference; zero oracle calls; the old experimental helpers
  are deleted.  Verified: all single removals on all digraphs n ≤ 4;
  all ordered removal pairs n ≤ 3; full random-order teardowns n ≤ 3
  (state reuse, validated after EVERY op); 200 random n ≤ 12 + 60
  random n ≤ 18 full teardowns.  Validation per op: replay + fixed
  4-point, levels == BFS distances, parent == first prior-pred,
  bfs_level == fresh static, certificate event-identical to
  from-scratch rebuild, flat view == formula.  Perf: naive resume is
  3–4× faster than static rebuild (n=200–500); output-sensitive start
  (σ(y) + early splice) is the M6 upside.
- **M3 + M5 — incremental, ALL edges.  ✅ ACCEPTED (2026-07-10).**
  Exact mirror of M2/M4 through the SAME shared machinery
  (`lex_cert.fringe_at` + `lex_cert.resume_replay`, factored out of
  bfs_dec).  Adding x→y changes one event (y: miss→hit at T = σ(x));
  the prefix stays valid because a path through the new edge has
  length ≥ level(x)+2 > level(w) for any prefix w.  Incremental-only
  phenomena absorbed by the resume: newly reachable residue pops and
  tree-attaches; brand-new vertices enter via
  `Certificate.register_vertex` (splices onto the never-hit miss
  chain).  This forced a recording refinement discovered by the
  differential tests: **singleton-hit splits, though elided by
  split(), are now recorded as events (empty miss)** — otherwise
  registering a new vertex retroactively turns an invisible hit-all
  into a proper split and the forest diverges from a rebuild.  The
  empty-miss convention also resolved the miss-empties correction case
  (event remains as empty-miss, does not vanish).  bfs_inc.py rewritten
  (verbatim bfs.py nolex copy + `do_inc_add_edge_cert`); old WIP code
  deleted.  Verified (validation identical to M2/M4, after every op):
  all single additions on all digraphs n ≤ 4; all ordered addition
  pairs n ≤ 3; full edge-by-edge buildups from the empty graph n ≤ 3;
  brand-new-node growth from {root} alone n ≤ 3 (register_vertex incl.
  rootsplit surgery); 200 random buildups n ≤ 12; 150 mixed add/remove
  sequences n ≤ 10 + 2400 mixed ops n ≤ 18.  Perf: 3–4× vs static
  rebuild (naive resume).
- **M4 — decremental, tree edge.**  Compose with the nolex level
  restructuring: after the nolex pass computes new levels, run
  `repair_interval` per restructured level block; unreachable vertices are
  removed from `F` leaf-first.
- **M5 — incremental with level moves.**  Same composition for
  `do_inc_add_edge`; this retires the WORK-IN-PROGRESS block in
  `bfs_inc.py`.
- **M6 — instrumentation + benchmarks + manuscript.  ✅ ACCEPTED
  (2026-07-11), scoped deliberately.**  Hot path audited: no oracle
  calls, no convergence loops (already true by construction).  Added
  `lex_cert.RESUME_STATS` (zero-overhead-when-None) and `bench_m6.py`:
  event-set fingerprinting for true Δ (changed events + moved
  positions), scaling benchmarks, oracle timing.  Results
  (paper_data.json): dynamic beats rebuild 1.4–4× (decaying with n —
  the naive resume reprocesses Θ(n−T)); 76% of random ops are inert
  with verified Δ=0; median W=321 vs median Δ=34 (~9–13× headroom),
  Δ p90=1537 (genuine Θ(n) cascades exist, matching the lower bound);
  replay oracle 120× at n=300.  The fully output-sensitive rewrite
  (σ(y)-start reclassification descent + reconvergence splicing +
  order-maintenance positions) was scoped OUT after design analysis —
  it is a second paper's worth of machinery (forest chain surgery,
  event reuse at offset 0); documented as the future-work program with
  Δ as its target.  Manuscript delivered: `paper/dynlexbfs.tex`
  (compiles, 11 pp): impossibility of flat partitions, certificate +
  lemmas, one-event locality + prefix stability with proofs, uniform
  update algorithm + correctness theorem, Ω(n) explicit-position lower
  bound (two-block flip construction), verification methodology (incl.
  the oracle off-by-one retraction), experiments, chordal/interval
  applications, decremental O(nm) conjecture.

- **Review response round (2026-07-11).  ✅ COMPLETE.**  An expert
  review found two implementation-level complexity defects and several
  manuscript overclaims; all addressed.  Code: (1) `fringe_at` was
  Θ(n²) on nested pop-chains (star graph, T=1) — fixed by
  path-compressed memoized ancestor walks, restoring O(suffix +
  events>T), verified linear at n=2k/4k/8k; (2) `register_vertex`
  Θ(n) chain walk — fixed with cached `_residue_tip`, amortized O(1);
  (3) duplicate-insert detection moved before the fringe pass;
  (4) `cert_equal` made iterative (Θ(n)-deep chains); (5) extended
  RESUME_STATS (fringe_nodes/succ/pred/events).  Benchmarks: bench_m6
  Experiment B was INVALID (all "insertions" re-added present edges);
  replaced by `bench_paper.py` — valid present/absent pools, per-class
  reporting (inert/add/del, reach gain/loss), matched-state rebuild
  baseline, 8 graph families incl. chordal k-tree/interval/adversarial
  star, 3 seeds, GC off, metadata; metrics separated (P moved
  positions, E canonical event-fingerprint distance, W true work).
  Honest numbers (paper_data2.json): inert ops O(1) (1–4 µs,
  36–85% of random ops); non-inert median speedup only 1.2–1.7× vs
  matched rebuild (p10 < 1 on path/star — reported); cost tracks T/n
  quartiles; W/(P+E) headroom 2–4× on sparse, 10²–10⁴ on
  dense/structured; adversarial star moves P≥1969 positions every
  round at n=2000.  Manuscript (dynlexbfs_v2.pdf, 15 pp): lower bound
  replaced with the reviewer's star construction (old two-path proof
  was false); full replay⇔4-point proof with corrected variable
  orientation (a=u, b=v_t) + timing convention; "one event" renamed
  boundary decision locality with explicit downstream scoping;
  transposability proposition narrowed (witness fixed to r,c,b,a) and
  de-rhetoricized; pivot FOREST → pivot TREE (+ laminarity
  qualification); slice-tree separation proposition added (same
  order+slices, different pivot trees, common update distinguishes);
  related work covers Tedder–Corneil–Habib–Paul slice decomposition,
  Dusart–Habib, Crespelle TCS 2019 (citations web-verified); model
  paragraph (word RAM + hashing, expected time); data-structure
  representation section; prefix-stability deletion argument
  completed; level monotonicity + component-concatenation lemmas
  added with proofs; honest test counts (4,165 loopless digraphs,
  49,544 single-update cases, raw counts disclosed as self-loop
  robustness); P/E caveats (double-counting, representation
  dependence, O(1+Δ·polylog) phrasing); TikZ worked-example figure;
  oracle bug moved out of abstract into methodology; decremental
  conjecture now motivated with the monotonicity-failure caveat.

Falsifiability protocol: C1 and the interval property are *claims*.  If a
milestone test falsifies one, the failing case (shrunk) is committed to
`failing_cases/`, the claim is amended in this file with the
counterexample, and the definitions are revised **here first** — never by
adding a repair heuristic in code.

---

## 4. Workflow changes in `demo_lexbfs.py` (mechanical, do before any API run)

1. **Judge must see real evidence.**  `ws_map` sends the judge to `best/`,
   so `run_tests` never tests `repair_a/` or `repair_b/` — the judge
   currently arbitrates self-reports.  Fix: run the milestone tests on
   both repair dirs *in Python* after the parallel step and inject both
   JSON results into the judge prompt (or give the judge a
   `workspace: "repair_a"|"repair_b"` parameter on `run_tests`).
2. **Retarget the prompts.**  Replace the CORE INVARIANTS block in
   `ANALYZER_SYSTEM` (it teaches the falsified flat-partition doctrine)
   with a pointer to this SPEC (ship it as a `read_file("spec")` key and
   quote §1 inline).  Remove from `REPAIR_SYSTEM` the rules "never add
   separate phases" and the ≤5-line bias in `repair_a` *until M1 is
   accepted* — they currently forbid the correct architecture.  After M1,
   restore locality rules for M2+.
3. **Milestone-scoped iterations.**  `--target` becomes the milestone
   (`m0`…`m6`); the loop always attacks the lowest failing milestone.
   One milestone is an engineering task an agent can finish in 15 tool
   rounds; "make dynamic lex BFS pass" is not.
4. **Add tools:** `shrink_case` (mechanical delta-debugger, §2) and
   `certificate_diff(ws)` (first divergent event between maintained and
   from-scratch forest) to `ANALYZER_TOOLS` and `REPAIR_TOOLS`.
5. **Persist insights.**  Append the judge's `key_insight` and any amended
   claims to `agentic/insights.md`; feed the last ~20 entries into the
   analyzer prompt instead of the unbounded `history` string.
6. **Workspace files:** add `lex_cert.py` and `SPEC.md` to `WS_FILES` and
   `TARGET_FILE` so agents can read and patch them.
7. Minor: `MODELS["anthropic"]["fast"]` id is stale
   (`claude-haiku-4-5-20250505` → `claude-haiku-4-5-20251001`); judge with
   `max_tool_rounds=3` cannot run tests twice and still submit — raise to 6.

## 6. Review round 2 (2026-07-11) ✅ COMPLETE

Second expert review (after the corrected package): major revision, four
submission blockers. All 16 gate items addressed:

**Code (all fixed, full regression green):**
1. `resume_replay` cleanup sorted newly-unreachable vertices —
   Θ(n log n); replaced by a direct-address bucket pass over old
   positions (T, n_old], descending (children before parents): O(suffix).
2. `bfs_level` truncation scanned the whole list; now pops the tail
   from the end: O(1 + dropped boundaries).
3. `_residue_tip` staleness CONFIRMED as a real bug via the reviewer's
   4-step scenario (inert new-vertex arc caches tip → deletion collapses
   root event, detaching the cached subtree → next registration attaches
   to the detached node; certificate diverges from rebuild). Fix:
   resume_replay unconditionally invalidates the cache; register_vertex
   lazily recomputes by one root descent (O(chain) ⊆ O(n), amortized
   O(1) between structural updates). Invariant documented in code+paper.
4. New tests: exhaustive mixed ordered pairs add/del + del/add incl.
   toggles at n≤3 (23,040 pairs); exhaustive new-vertex/deletion/
   new-vertex sequences on loopless n≤3 (9,216); directed residue-tip
   regression; random suites bumped to n≤18 (buildups, teardowns, mixed).

**Benchmarks (bench_paper.py rewritten → paper_data3.json):**
GC ENABLED everywhere (cyclic certificates); dynamic vs rebuild in
separate fresh processes over identical precomputed op sequences;
common mutation untimed; full warm-up pass; 10 seeds; one summary per
run; across-run medians + bootstrap 95% CIs; within-run IQRs; peak RSS
per process (≤51 MB); mem ratio vs 2(n+m_current)+3 per run; W renamed
primitive-operation proxy; ktree-init/interval-init labeled as
directed-update workloads initialized from symmetrized graphs.
Results: inert 0.3–1.4 µs (33–91% of ops); non-inert speedup medians
1.1–1.9× with CIs; star del 0.94 [0.92,0.97] and path add 0.97
[0.83,1.24] = negative results; cost monotone in T/n; W/(P+E) 2–4×
sparse, 59–101 structured, 792 interval, 7.7e3 dense ER n=1000.

**Lower bound REPLACED (round-1 star proof was FALSE — reviewer's
counterorder r,u_{n-1},u_2..u_{n-2},u_1 moves only 2 positions):**
new construction = directed path r→x→z→w_1→…→w_k→y with shortcut x→y
toggled. With shortcut, only valid orders are (r,x,y,z,w…) and
(r,x,z,y,w…); without, unique path order. Every maintainer of explicit
positions writes ≥ n−3 per update, oblivious adversary, every round.
Adversarial benchmark rebuilt on it: P = 1997 = n−3 exactly, every one
of 40 rounds at n=2000 (~9.2 ms/op).

**Paper (dynlexbfs_v3.pdf, 19 pp):** Prop sep order list corrected
(valid post-deletion orders are (r,a,c,b) and (r,c,a,b), NOT
(r,a,b,c)); slice tree formally defined + projection proposition
S(σ,G)=π(F(σ,G)) with π explicit, framed as storage separation;
undirected transfer scoped (connected/connectivity-preserving
immediate; component layer with per-component rebuild otherwise);
new-vertex updates modeled as isolated-vertex-insert + arc-insert
(Remark); auxiliary-state lemma (settled/unsettled, 5 invariants) added
and cited by the correctness proof; complexity restated over U_T
(unpopped-at-T ∪ residue) with event-charge lemma
e_{>T} ≤ s + Σ deg_out, "expected O(n+m) for every update" (never
deterministic worst case); "batched memoized ancestor walks" (not
union-find path compression — parents unmodified); order-maintenance
discussion fixed (balanced sequence tree O(log n) ops; Dietz–Sleator
only for O(1) comparisons); registration cost honestly scoped;
provenance paragraph + citation of Morse–Kozsik arXiv:2604.12370
(verified; the nolex dynamic-BFS layer is from there, everything
LexBFS-specific is new); headline tempered (small constant → 10^4
range); test counts updated (all four pair combos, n≤18, 4th defect
credited to expert review); experiment section rewritten from
paper_data3 with CIs.

Remaining known gaps for a top venue (documented, not claimed):
output-sensitive or amortized theorem; real datasets; artifact
snapshot/DOI. Venue guidance from reviewer: TALG (needs the extra
theorem), SIDMA (structural recut), Algorithmica (best fit as-is),
TCS, JGAA (fallback).

## 7. Review round 3 (2026-07-11) ✅ COMPLETE

Third review: "credible, potentially publishable; one focused revision."
All must-fix + strongly-recommended items addressed:

1. LOWER BOUND RECAST: Prop 23 was too strong (a maintainer may cache
   both position arrays of the two alternating states and toggle a
   pointer in O(1)). Now: Theorem (order instability) — every valid
   order of G differs from every valid order of G+xy in >= n-3
   positions, both directions — plus Corollary scoped to a single
   in-place materialization of sigma/sigma^{-1}. P redefined as the
   Hamming distance between position maps (lower-bounds in-place
   writes only). All cross-references, abstract, findings, conclusion,
   bench docstrings updated.
2. PROJECTION FIXED: pop-event-only mapping missed singleton slices
   (pop_rest[v] is None => no pop event, slice = {v}). Now per-vertex:
   S_v = {v} u leaves(rest(v)) if pop event else {v}; dedupe; inherit
   inclusion order. Implementation already exposes this
   (pop_rest/slice_members) — paper-proof defect only.
3. Pair suites now validate after the FIRST op too (inc+dec).
4. Counts corrected: 23,202 mixed pairs (2+160+23,040 over n<=3),
   9,312 new-vertex sequences (96+9,216).
5. GC: controlled-construction protocol — explicit gc.collect()
   outside every timed region (post-warm-up del+collect; per-op
   collect; reb retains result then del+collect outside timer);
   rebuild warm-up = FULL untimed evolving sequence (matches prose).
6. Memory: dedicated instrumentation-free workers (dynmem/rebmem,
   3 seeds): dyn peak <= 48 MB (holds persistent cert) vs reb <= 27 MB
   (one cert at a time); cert-node ratio kept as structural measure.
7. Timing tables RERUN (paper_data4.json): medians 0.90–1.91x; path
   ADD now reliably below parity (0.90 [0.76,0.99]), star del 0.91
   [0.89,0.93]; path del 0.90 [0.82,1.17] = not distinguishable from
   parity (correct statistical wording used); inert 1–2 us, 34–93%;
   adversarial P = 1997 = n-3 exactly, ~8.0 ms.
8. FIGURE 1 REDESIGNED: two stacked full-width trees + event-trace
   table on a float page; verified by rendering to PNG (no overlaps).
9. Math: Lemma 4 base case (t=1 root; induction from t=2); prefix
   parenthetical fixed (non-inertness gives sigma(y)>T or y not in R);
   interval lemma qualified (reachable leaves empty-or-interval;
   extended leaf order); determinism up to residue-leaf order (single
   residue leaf argued: hit => reachable); size lemma proof (arc
   charging, hit side nonempty); cell_at_time walk charged O(e_{>T});
   registration exception in contribution bullet; reclamation = 
   iterative subtree walk to free list (ref counting insufficient:
   cycles), Python delegates to cyclic GC.
10. Tables emitted by the artifact as complete tabulars
    (paper/tab_classes_rows.tex, tab_headroom_rows.tex; \input inside
    tabular body breaks TeX alignment scanning — emit whole tabular).
    "consistent with the proved O(1) bound" wording.
11. Abstract shortened ~360 -> ~230 words; counts moved out.
12. Source terminology: pivot forest->tree, PATH-COMPRESSED->
    BATCHED-MEMOIZED, false decremental-monotonicity comment
    rewritten in bfs_dec header.
13. Cited Rong–Li–Yang arXiv:2605.04701 (verified) in related work.
14. Email fixed: morse@inf.elte.hu (user-confirmed).
Artifacts: dynlexbfs_v4.pdf (21pp, clean), paper_data4.json,
regression green (incl. first-op pair validation).
Reviewer verdict trajectory: reject -> major revision -> "one focused
revision"; venues: Algorithmica/DAM credible, SIDMA after recast,
TALG needs output-sensitive/amortized theorem.

## 8. Review round 4 (2026-07-11) -- COMPLETE

Verdict received: "technically credible and close to submission-ready;
Q1-submission level after one small final correction pass."

Three technical corrections:
1. prop:proj recast with IMPLICIT slice output (interval per node);
   new postorder proof (sigma-ranks, [L,R] intervals, mark, collapse
   equal-interval ancestor chains, attach to nearest marked ancestor);
   explicit Theta(n^2) remark for enumerated sets (path nesting).
2. One-vertex rootsplit convention fixed in def:ptree (V={r} => single
   root leaf, registration synthesizes rootsplit later) -- matches
   build_certificate; no code change.
3. check_replay(bfs_int, bfs_revint, succ, root=None): empty order
   ALWAYS rejected (reachable set contains root); explicit root
   checked at position 1; callers updated (bfs_dec._validate_state
   passes root=vr); test_empty_order() added to lex_cert __main__.

Benchmark protocol v3 (bench_paper.py -> paper_data5.json):
- pct(): statistics.median for q=.5, linear interpolation between
  closest ranks otherwise; bootstrap resamples same median.
- GC: automatic collection DISABLED inside each timed core call,
  re-enabled after; explicit collect outside; end-to-end (core +
  per-op reclamation) reported separately (speedup_e2e_*).
- static_order(): verbatim do_lex_bfs loop minus final assert;
  worker_rebord order-only baseline; third emitted table
  tab_order_rows.tex; emit int() truncation -> :g formatting.
Results: core sp 0.86-1.69 (star del 0.88 [0.86,0.89], path add 0.90
[0.76,0.94] below parity; path del 0.86 [0.69,1.11] spans parity);
e2e compresses toward parity, NO sign flips (path add 0.96 [0.91,0.99]
still below); vs order-only 0.62-0.98 on most families, >1 on layers
(1.19/1.04), interval-init del (1.10), ktree add (1.19); adversarial
P=1997=n-3 all 40 rounds, ~7.5ms; Tq 3026/2173/1385/660; peak RSS
<50MB dyn / <30MB reb.

Paper (dynlexbfs_v5.pdf, 23pp clean):
- prop:lb -> thm:instability everywhere; "escape" now names
  cor:inplace; abstract instability sentence per reviewer wording.
- "maximal common prefix" -> "common replay prefix through the
  selection of x" (abstract + contribution bullet).
- New prop:verify (certificate = canonical, independently checkable
  in O(n+m); recovers sigma, live partitions, slice tree).
- cocell_at_pop docstring: O(ancestor distance) general, O(1) for
  derive_flat's adjacent calls.
- Related work: FranciosaFG01 cited (TCS 250:201-217, 2001, verified;
  O(m*min{q,n}) total semi-dynamic BFS); paragraph on why monotone-
  level amortization does NOT transfer (permutation output, position
  changes propagate to untouched vertices, events non-monotone), tied
  to conj:decremental; LexBFS-vs-plain-BFS premium framing paragraph.
- Verification narrative trimmed ~1/3, self-evaluation sentence
  removed from conclusion, empty-order oracle fix disclosed.
- Table 3 (tab:order) e2e + order-only; findings rewritten from
  paper_data5; protocol paragraph updated (median def, GC v2, two
  baselines).
Regression fully green including test_empty_order.
User-side: artifact freeze (commit hash, logs, lock file, overlap
statement); venue call TALG(reach)/SIDMA(recast) per review.

## 9. Review round 5 (2026-07-12) -- COMPLETE ("nearly ready; fix root slice")

Three fixes:
1. Root slice: def:slicetree now sets S_r = R (standard LexBFS: all
   labels initially empty => first vertex's slice is the whole
   searched set; our rootsplit is a tie break, not a label event).
   prop:proj gains the v=r case (initial cell, interval [1,|R|],
   residue excluded); prop:sep proof notes S_r=R common to both;
   lem:cells slice clause scoped to v != r.  Slice tree wording made
   faithful to TedderCHP08: nodes labelled by first vertex,
   conventional tree recovered by attaching the label as first leaf
   child (trivial linear conversion).
2. prop:verify (ii): live partition for any SPECIFIED t in O(|F|)
   (fringe cut); all n partitions implicit; explicit enumeration can
   be Theta(n^2) output.
3. cert_equal: repr-string comparison -> set(x.members) !=
   set(y.members) (vertices are hashable dict keys).  Full regression
   rerun green (round5.log).

NEW asymptotic result (answers "any asymptotic angle?"):
cor:tight -- single-array model (one materialized sigma/sigma^-1 pair
updated in place; arbitrary preprocessing/aux state).  On the
alternating shortcut family every single-array maintainer, incl.
randomized, does Omega(n) writes on EVERY update (immune to
amortization); our algorithm does expected O(n) there (T=2, m=Theta(n))
=> per-update complexity Theta(n) in the model on the family; the
suffix bound of thm:complexity is worst-case optimal there.  Wired
into abstract, contribution bullet 4, findings (v).
Assessment recorded: no general output-sensitive bound is provable
for the CURRENT algorithm (dense-ER W/(P+E)~10^4 refutes it);
reconvergence splicing / amortized decremental O(nm) are sequel-scale.

Artifacts: dynlexbfs_v6.pdf (23pp clean); regression green.
Reviewer verdict: Q1-ready after these fixes; TALG defensible reach;
SIDMA most defensible strict-Q1; Algorithmica best topical fit.

## 10. Review round 6 (2026-07-12) -- COMPLETE ("accept with minor revisions")

Verdict: final-minor-revision stage; no new flaw found in pivot tree,
locality, resume correctness, suffix bound, or instability; after
these edits "freeze the artifact and move to journal selection".

Five edits, all applied:
1. thm:complexity SPLIT: registered-endpoint bound O(s + sum deg)
   stated separately from new-endpoint bound O(rho + s + sum deg),
   rho=0 while chain cache valid, rho=O(n) first registration after
   invalidation; suffix formula can be o(rho) so the bounds are
   deliberately separate; every update still expected O(n+m).  Proof
   gains a registration-term clause; abstract reworded ("for already
   registered endpoints ... vertex registration preserves the global
   expected O(n+m) bound"); contribution bullet 3 updated.
2. Model renamed SINGLE-MATERIALIZATION explicit-position: one mutable
   direct-entry materialization each for sigma/sigma^-1 (array OR hash
   map), contents change only by entry writes; aux state may not hold
   another complete materialization nor an indirection replacing the
   exposed maps -- formally excludes the two-version pointer toggle
   (scoping remark now says so).  cor:tight retitled; abstract says
   "tight ... for directly materialized position maps"; contribution
   bullet updated.  (Matches Python dicts, not just arrays.)
3. cert_equal: added len(members) check (duplicates detection).
4. slice_members docstring: NON-ROOT contract explicit (root's
   standard slice = R handled separately; method returns rooted-replay
   cell for root).
5. "extra events are exactly where updates splice in" softened in
   abstract + bullet 1 + related work ("include exactly the elided
   events that updates may need to splice into" / "may need to splice
   into").
Plus: prop:proj step (iii) reworded per reviewer (representative
propagates upward through intervening unmarked equal-interval nodes);
Table 3 overflow fixed (footnotesize + tabcolsep 3.5pt, verified
rendered); corollary first-line overfull fixed with discretionary
hyphens.

Artifacts: dynlexbfs_v7.pdf (24pp; only the pre-existing negligible
0.94pt bibliography overfull).  Regression green after cert_equal
change (round6.log).  NO benchmark rerun needed (reviewer-confirmed).
Trajectory: strong reject -> major -> "one focused revision" ->
"close to ready" -> ACCEPT WITH MINOR REVISIONS.
Next: freeze artifact (commit hash into paper), pick venue
(SIDMA safest strict Q1; TALG credible reach; Algorithmica best fit).

## 11. Review round 7 (2026-07-12) -- COMPLETE (READY FOR SUBMISSION)
Verdict: "ready to move to journal selection"; referee-style table all
Accept; remaining risk = venue significance judgment only.

Repo reorganization for packaging (same day):
- paper/ -> bfs_paper/ (manuscript, generated tab_*.tex, dynlexbfs_v8.pdf)
- NEW bfs/ package: lex_cert.py, bfs_inc.py, bfs_dec.py, SPEC.md (this
  file, moved from agentic/), all run logs (b/bench3/bench4/reg_*/
  round4-7.log), all paper_data*.json
- bfs.py, graph.py, bfs_lex.py, bench_paper.py stay in repo root
- moved modules insert repo root on sys.path (graph, bfs_lex);
  bench_paper/bench_m6 insert bfs/ and emit to bfs_paper/, save JSON to
  bfs/; docstring refs agentic/SPEC.md -> bfs/SPEC.md; smoke-verified.

Four micro-edits (all applied, dynlexbfs_v8.pdf, 24pp clean, only the
negligible 0.94pt conclusion overfull):
1. cor:tight + contribution bullet + abstract now say EXPECTED
   Theta(n) / "expected suffix-sensitive bound asymptotically tight"
   (lower bound deterministic, upper bound expectation over hashing).
2. "canonical order" removed: "a maintained LexBFS order and its
   event-level certificate"; premium paragraph reworded ("maintained
   state strictly richer", no universal complexity comparison).
3. prop:sep proof: "stored summaries (sigma,S) identical before the
   update, correct post-update summaries differ; distinguishing CACHED
   information ...; a maintainer lacking that event must rediscover it
   from the graph."
4. Chain-depth justification added in thm:complexity proof: at most
   one hit/miss per pivot on the unique residue-containing cell (label
   stays empty, never split apart) + one pop/rest per popped vertex =>
   depth <= 2|R|+O(1) = O(n), not O(n+m).
Plus abstract: inert O(1) scoped to already registered endpoints.

Final archival regression from the NEW layout -> bfs/round7.log.
Next (user): tag/commit freeze with hash cited in paper; venue pick.

## 12. Cleanup + artifact packaging (2026-07-12)
- bench_paper.py and bfs_lex.py moved INTO bfs/ (bfs_lex.py is NOT
  obsolete: it provides the two independent oracles -- is_lex_bfs
  four-point checker and do_lex_bfs reference -- that lex_cert
  validates AGAINST; deleting it would remove the second oracle).
- DELETED as obsolete: bench_m6.py (retired driver), find_undersplit.py
  (one-off dev search tool), old logs (b/bench3/bench4/reg_*/round5/
  round6.log), superseded data (paper_data.json/2/3/4).
- KEPT: round4.log (console of the run that produced paper_data5.json),
  round7.log (final archival regression, rerun from this exact layout),
  paper_data5.json.
- bench_paper.py paths: sys.path = own dir + repo root; saves
  bfs/paper_data5.json; emits ../bfs_paper/tab_*_rows.tex.
- NEW bfs/make_bfs_artifact.py: manifest-driven zip (fails loudly on
  missing files) -> dynlexbfs_artifact.zip in repo root; regenerates
  bfs/README_ARTIFACT.md (environment, the two reproduction commands,
  commit hash with dirty-tree warning, file inventory).  Manifest:
  graph.py, bfs.py (provenance), bfs/{lex_cert,bfs_inc,bfs_dec,bfs_lex,
  bench_paper}.py, bfs/SPEC.md, bfs/paper_data5.json, bfs/round4.log,
  bfs/round7.log, bfs/make_bfs_artifact.py, bfs/README_ARTIFACT.md,
  bfs_paper/{dynlexbfs.tex, tab_*_rows.tex (3), dynlexbfs_v8.pdf}.

## 13. Artifact audit round (2026-07-12) -- COMPLETE (gold path)
Referee: manuscript PASSES ("ready for journal selection"); artifact
needed 5 fixes for gold certification.  All addressed:
1. cert_equal now compares the COMPLETE certificate: node
   correspondence built during traversal; leaf + pop_rest matched
   through it (None explicit); residue as duplicate-free set.
   test_cert_equal_maps() pins 5 corruption cases.
2. _validate_state: tree vertex set == reachable set exactly
   (pred/succ/level key sets), children lists duplicate-free and equal
   to the derived parent map, root_succ likewise.
   test_validator_strength() pins 4 corruption cases.  FULL exhaustive
   suite rerun GREEN under the strengthened validators (round8.log) --
   the maintained state is exact, no stale nodes/maps anywhere.
3. make_bfs_artifact v2: refuses dirty tree (--allow-dirty stamps NOT
   CERTIFIED); stages without touching the repo; VERSION.txt +
   SHA256SUMS generated staging-only (kills the self-referential
   embedded-hash loop); README deterministic; raw/ required; archive
   sha256 printed.  Dev build verified: extraction clean, checksums 0
   mismatches, corruption tests pass from the extracted artifact.
4. GOLD raw data: bench_paper dumps complete per-op worker records to
   bfs/raw/*.json.gz (433 files: 10 seeds x 14 configs x dyn/reb/order
   + 3-seed mem workers + adversarial).  Full benchmark RERUN
   (round8.log, protocol v3 + symmetric memory workers).  paper_data5
   + tables + findings refreshed: core sp 0.86-1.71 (star del 0.86
   [0.84,0.87], path add 0.87 [0.67,0.98] below parity; path del 0.89
   [0.70,1.11] spans parity); e2e compresses toward parity, path add
   e2e CI [0.87,1.00] meets parity at upper edge (worded so); vs
   order-only 0.60-0.97 mostly, wins layers del 1.17 / interval del
   1.12 / ktree add 1.24, layers+ER-sparse adds at parity; Tq
   2999/2138/1334/657; adversarial P=1997 exactly, ~7.4ms; SYMMETRIC
   memory protocol: dyn peak now <33MB (was <50) vs reb <30MB.
   W/(P+E) values unchanged (deterministic instrumentation).
5. Wording: provenance "verbatim" -> inc verbatim / dec adapted with
   empty-boundary guard; "raw JSON" -> summaries + complete per-op
   records; validator description upgraded (exact tree set, complete
   certificate incl. maps, corruption tests); memory symmetry noted;
   Golumbic04 now cited (intro); dependency wording in README scoped
   to documented workflows, bfs.py labeled non-executable provenance
   snapshot.
Also: Type 3 fonts ELIMINATED (fontenc T1 + lmodern; v8 had 2, v9 has
0); graph.py escape warnings fixed (3 lines, semantics identical);
logs consolidated to round8.log; paper compiles as
bfs_paper/dynlexbfs_v9.pdf (24pp, only the negligible 0.94pt
overfull).
REMAINING (user): commit + tag (packager then produces the CERTIFIED
build; publish archive sha256 with release/DOI); license + optional
CITATION.cff before public archival; venue selection.

## 14. AI-use disclosure (2026-07-13)
Added per ACM AI policy, conservative-minimal per author instruction:
\paragraph{Use of AI tools.} at the end of sec:experiments (the
methods sections).  Scope disclosed per policy item 1 (conduct of
research): implementation + test suites, benchmark protocol design/
execution, reproducibility artifact, detailed development of results
-- all under author direction; problem formulation, inherited
dynamic-BFS layer, design constraints, and acceptance decisions are
the author's; accountability anchored in the sec:verification
machinery (two independent oracles, event-level differential
comparison, published code/data/logs); author takes full
responsibility.  Writing assistance NOT disclosed (exempt under
policy item 2).  Non-ACM venues may need rewording.
dynlexbfs_v9.pdf now 25pp, compiles clean.

## 15. Disclosure v2 (2026-07-13)
Venue-independent wording (ACM reference dropped; policy used only as
the tailoring template).  Both models named: Anthropic Claude Fable 5
(development, under author direction) and OpenAI GPT-5.6 via chat
interface (adversarial internal reviewer of drafts + artifact; its
findings drove the review rounds, each independently confirmed before
any change).  "expert review" -> "adversarial internal review" at the
two credit sites in the paper (lines ~1039, ~1491) so the disclosure
and the verification narrative are consistent -- a reader can no
longer assume human expert review.  dynlexbfs_v9.pdf 25pp clean.

## 16. Supplement reframing + oracle trim (2026-07-13)
- bfs_lex.py TRIMMED to exactly the two oracles (is_lex_bfs with the
  M0 fix, do_lex_bfs), ~100 lines; the abandoned flat-partition
  repair heuristics (mathematically inadequate: transposability is
  not an equivalence relation, manuscript Prop 11) removed with a
  provenance note in the module docstring.  Only these two functions
  were ever imported by the package.  Full correctness suite rerun
  GREEN on the trimmed module -> bfs/round9.log.
- Artifact reframed as SUPPLEMENT: manuscript .tex/.pdf dropped from
  the manifest (submitted separately); the three artifact-generated
  tab_*_rows.tex remain so every table cell can be verified; README
  retitled "supplementary artifact", pdflatex command replaced by the
  inputs-verbatim note.
- README gains "## Use of AI tools" section mirroring the paper's
  disclosure (Claude Fable 5 development under author direction;
  GPT-5.6 chat as adversarial internal reviewer, findings
  independently confirmed; author responsible).
- Manifest logs: round8.log (benchmark chain console) + round9.log
  (final suite on exact packaged sources).  Rebuilt dev zip: 1.20 MB,
  451 entries, checksums verified, manuscript confirmed absent,
  corruption tests pass from clean extraction.

## 17. BibTeX conversion + artifact relocation (2026-07-18)

* Inline `thebibliography` (21 entries) extracted to
  `bfs_paper/dynlexbfs.bib`; paper now uses
  `\bibliographystyle{abbrv}` + `\bibliography{dynlexbfs}` (abbrv
  matches the previous initials formatting; abbrv re-sorts
  alphabetically and renumbers -- standard).  Build chain (no perl:
  pdflatex, bibtex, pdflatex x2): 25 pp, 0 errors, 0 undefined
  citations, bibtex 0 warnings; the only log deltas vs v9 are the
  pre-existing `scit` substitutions + the known 0.94 pt overfull.
  Snapshot `dynlexbfs_v10.pdf`.
* `make_bfs_artifact.py` now writes to `artifacts/dynlexbfs_artifact.zip`
  (created if absent), alongside the other packaged artifacts; the
  existing dev zip was moved there and a rebuild verified the path
  (451 entries, NOT CERTIFIED @dadd2319 until the tree is committed).
