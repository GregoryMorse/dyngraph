# SPECLNF.md — Dynamic Loop Nesting Forests: Audit, Design, and Milestones

Status: audit complete (2026-07-11); **M0–M6 done (2026-07-12)**; M7 open.
Note: the DFS layer was rewritten iteratively (recursive → explicit stack) concurrently
with M6; the full `test.py lnf verify` battery, including the M6 views suite, passes on
the rewritten dfs.py (a transient `add_edge_after` crash observed mid-rewrite was fixed
before completion).
Scope: incremental/decremental Loop Nesting Forest (LNF) maintenance under single-edge
insertion/deletion, on top of the dynamic DFS jungle (`dfs.py`).

### Package layout (established at M0)

Root `lnf.py` is kept **frozen** as the pre-audit reference for diffing; all new work
happens in this `lnf/` folder (plain scripts, no `__init__.py`, so root `import lnf`
still resolves to the frozen file). Line references of the form `lnf.py:N` below refer
to the frozen root file.

- `lnf_common.py` — constants, LNF state init/node ops, graphviz rendering.
- `lnf_red.py` — algorithms 1–2 (reducible inc/dec Tarjan-style).
- `lnf_irred.py` — algorithms 3–4 (Havlak inc/dec) with the M0/M1 edits applied.
- `lnf_offline.py` — all offline oracles and conversions (Tarjan, Havlak, linear/reduced
  Havlak, Wei–Mao–Zou–Chen, SGL, modified SGL, Steensgaard, `steensgaard_to_sgl`,
  reducibility predicates).
- `lnf_verify.py` — `check_havlak`/`check_loops`, harness bindings, `verify_dyn_*`,
  `timing_*`, paper figure generators.
- `lnf_tests.py` — the reference papers' worked-example unit tests; runnable directly.
- `lnf_all.py` — facade re-exporting everything, API-compatible with root `lnf.py`
  (minus the M0/M1 deletions); used for drop-in equivalence testing.
- `../lnf_audit/` — fuzz/verification drivers (see §7); honor `LNF_MODULE=lnf_all`.
- `../lnf_paper/` (future, M7) — the two manuscripts (reducible, irreducible) land here.

Post-split verification (all green): `lnf_tests.py`; `verify_driver.py lnf_all red 1 12
100 0,1,2`; `... lnf_all irr 1 10 100 0,1,2`; `... lnf_all irr 1 14 100 3,4`;
`LNF_MODULE=lnf_all fuzz_reachable.py 0 300 10 20`; `LNF_MODULE=lnf_all
fuzz_interleaved.py 0 30 300 9`; root `python test.py lnf paper` and `python test.py
lnf verify`.

---

## 1. The four algorithms and their audited status

| # | Function | Direction | Graph class | Verdict |
|---|----------|-----------|-------------|---------|
| 1 | `do_inc_reducible_tarjan_lnf` (lnf.py:16) | insert | reducible | **Solid** in the reachable model (§3); broken for multi-source states (F2) |
| 2 | `do_dec_reducible_tarjan_lnf` (lnf.py:449) | delete | reducible | **Solid** in the reachable model, incl. arbitrary deletion order; broken for multi-source states (F3) |
| 3 | `inc_havlak_lnf` (lnf.py:202) | insert | arbitrary (Havlak) | **Solid** in the reachable model |
| 4 | `dec_havlak_lnf` (lnf.py:519) | delete | arbitrary (Havlak) | **Solid** in the reachable model, incl. arbitrary deletion order and interleaved ops; broken for multi-source states (F3) |

The live irreducible-repair routine is `reparent_irreducibles` (lnf.py:245 inc,
lnf.py:584 dec). The alternative `havlak_reparent_irreducibles` (lnf.py:322 inc,
lnf.py:676 dec) is **dead code in both directions** (call sites commented out at
lnf.py:380 and lnf.py:762) and is **demonstrably wrong** when enabled (F1). This
resolves the main open doubt: the "give-up-and-rebuild" variant is the buggy one;
the surgical variant is the one that survives every test we could throw at it.

### Maintained state (reverse-engineered semantics — to be documented as invariants in M4)

- `loopheaders[v]` — Havlak loop parent of `v` (0 = none). Forest edge of the LNF.
- `looptypes[v]` — `NONHEADER | REDUCIBLE | IRREDUCIBLE | SELF`.
- `loopcounts` — `[#SELF, #REDUCIBLE, #IRREDUCIBLE]`; `loopcounts[2] == 0` gates
  delegation to the cheap reducible-only algorithms (lnf.py:358, lnf.py:723).
- `loopentries[h]` — for an irreducible header `h`: `{reentry-node v: {external preds of v}}`.
  This matches exactly `reentryEdges` of the offline oracle `new_algo_loops`
  (Wei–Mao–Zou–Chen), which is what the verifier compares against, including dict equality.

The correctness oracle for the irreducible pair is
`adapt_offline_havlak(new_algo_loops(succ, dfs_int))` recomputed from scratch after
every single edge operation; for the reducible pair it is `do_tarjan_loops` plus the
offline reducibility predicate `do_tarjan_is_reducible`.

---

## 2. Evidence

All commands below were run against the current working tree. Fuzz drivers live in
`../lnf_audit/` (see §8); their ordered/interleaved generators were promoted to
first-class suites in `lnf_verify.py` at M2/M3.

### 2.1 What passes (live code paths)

| Suite | Config | Volume | Result |
|-------|--------|--------|--------|
| Harness replica, reducible pair | connected, n=12 | 3 seeds × 100 graphs (~72 edges each, add-then-LIFO-remove) | PASS |
| Harness replica, Havlak pair | connected, n=10 | 3 seeds × 100 graphs | PASS |
| Harness replica, Havlak pair | connected, n=14 | 5 seeds × 100 graphs | PASS |
| **Arbitrary deletion order** (not LIFO), Havlak pair | reachable model, n=8–10, 14–20 edges | 4 seeds × 300 graphs | PASS (new coverage — the repo harness never tests this) |
| **Interleaved add/remove**, Havlak pair | reachable model, n≤11, 300–400 ops/run | 90 seeds | PASS (new coverage) |

The reducible pair is additionally exercised inside every irreducible run via the
`loopcounts[2] == 0` delegation, so the arbitrary-order/interleaved evidence covers
algorithms 1–2 as well.

### 2.2 What fails

**F1 — `havlak_reparent_irreducibles` is incorrect (both copies), even on connected graphs.**
Enabling the inc copy (swap lnf.py:384 → lnf.py:380) fails the standard connected
verification within the first seed, e.g. `Adding Edge 2->10` with
`loopcounts = [2, 0, -1]` (a *negative* irreducible count) vs expected `[2, 0, 3]`,
plus wrong `loopheaders`/`loopentries`. Enabling the dec copy (lnf.py:761 → lnf.py:762)
fails on removals in every seed tried. Independent static proof that the dec copy has
never run: lnf.py:703 calls `dfs.do_isAncestor(w, find_loop_head(z, w))` — missing the
`dfs_int` first argument, a guaranteed `TypeError` whenever a back-edge predecessor with
a nonzero header reaches it. Additional defects found by inspection:
- lnf.py:330: bare `raise ValueError` — a leftover debugging assertion.
- lnf.py:718 (dec copy): `loopcounts[1] -= 1; loopcounts[2] += 1` executes on *every*
  non-ancestor worklist hit, double-decrementing on repeats (explains negative counts
  in the inc twin, which has the analogous unbalanced accounting through lnf.py:341–348
  racing with lnf.py:296–305 semantics).
- Deleting `loopentries[x]` outright during detach (lnf.py:337, lnf.py:700) loses entry
  information that the live variant carefully rewrites instead
  (lnf.py:314–315: filter entries to those still internal, recompute external preds).
- The inc and dec copies also disagree with each other (e.g. lnf.py:697 collapses
  `toploop` with a single `lca` vs the inc copy's ancestor-walk at lnf.py:332–333),
  so they were never one audited algorithm.

**F2 — Incremental reducibility probe wrong on multi-source states.**
Minimal counterexamples (root = 1; node first appearing as a *source* becomes a
separate DFS-jungle root under the virtual root 0):
- `add (2,1); add (1,2)` → offline: reducible 2-cycle; probe
  (`do_inc_reducible_tarjan_lnf(..., irreducible_is_error=False)`) says irreducible.
- `add (3,12); add (7,3); add (12,7)` → same disagreement.
This is the known FIXME at test.py:131.

**F3 — Decremental maintenance wrong on multi-source states (NEW: also affects the
irreducible suite that test.py:132 currently runs as if green).**
`verify_dyn_irreducible_lnf(output_dir, False)` fails in 5/5 seeds on a "Removing Edge"
step. Minimal counterexamples, all routed through `do_dec_reducible_tarjan_lnf`
(`loopcounts[2] == 0` at the failing op):
- `add (10,4); add (6,4); add (4,6); remove (4,6)` → loop `{4,6}` dissolved in the
  graph but `loopheaders[6]` stays 4, `looptypes[4]` stays REDUCIBLE.
- `add (7,9); add (10,6); add (6,7); add (9,10); remove (9,10)` → stale headers.
The same class reproduces on connected insertions whenever a *tree edge of a live loop
is removed before its back edge* and the loop body thereby becomes unreachable
(e.g. `add (1,4),(4,6),(6,4); remove (4,6)` fails; the LIFO order `remove (6,4)` first
succeeds). The repo harness removes edges in exact reverse-insertion order, which
structurally hides this entire class.

**F4 — `test.py lnf paper` crashes.** test.py:125 calls `lnf.test_inc_dec_graph_random()`
which does not exist (`AttributeError`). Also `paper_inc_dec_irreducible_lnf`
(lnf.py:1558) is an empty stub that test.py:124 calls.

### 2.3 Root cause of F2/F3 (they are one problem)

The incremental DFS layer (`dfs.do_inc_add_edge_dfs` / `do_dec_remove_edge_dfs`) never
merges or re-roots virtual-root components. A node introduced as a source stays a
direct child of virtual root 0 forever, even after an edge makes it reachable from an
older component. The offline oracle (`do_dfs`) instead re-derives virtual-root edges by
discovery: it only roots a component at 0 if no earlier source reaches it. The two
representations therefore disagree about which virtual-root edges exist, and with them
about edge classification (back vs cross) and even about *reducibility itself*: a cycle
reachable from two virtual-root children is a multi-entry (irreducible) region in the
dynamic jungle but a single-entry reducible loop in the fresh DFS. No LNF-level fix can
reconcile this — it is a semantics mismatch in the DFS contract, and it must be resolved
there (M3). Secondary LNF-level suspect once semantics are fixed:
the early return `if loopheaders[x] == 0: return` (lnf.py:463) bails before the
`x == loopheaders[y]` tree-edge case can dissolve `x`'s own loop; under the reachable
model this is unreachable-in-practice (the loop body would have to be unreachable),
which is exactly why it only misfires in multi-source states — revisit it under M3.

### 2.4 Minor code-level findings (fold into M0)

- lnf.py:409–411: when `loopentries[h]` empties, `looptypes[h] = REDUCIBLE;
  loopcounts[2] -= 1` runs unguarded — the author's own comment
  (`#need to check for NONHEADER, SELF???`) flags it. Fuzzing never violated the implied
  invariant (`h ∈ loopentries ⇒ looptypes[h] == IRREDUCIBLE`), and
  `unpropogate_irreducible` (lnf.py:562) does guard the same transition; make lnf.py:411
  match the guarded form and add a debug assertion for the invariant.
- Three near-identical copies of `loop_preds_actual` (lnf.py:216, 246, 585, 677) with
  subtle parameter differences (`find_loop_head` vs `find_loop_head_partial`, `(xt, z)`
  vs `z` payloads). At minimum name them distinctly; ideally unify under M4's hooks.
- `find_loop_head` in the inc pair re-walks header chains without memoization while the
  dec reducible pair memoizes (`curloops`, lnf.py:450–458). Free constant-factor win.
- Dead experiments: the two large commented blocks lnf.py:107–201 (superseded variants of
  algorithm 1), plus commented debugging scaffolding inside `inc_havlak_lnf`
  (lnf.py:378–388). Git history preserves them; delete.
- The probe/apply protocol (`inc_is_reducible` runs the full traversal read-only, then
  the harness reruns it mutating) doubles the work of every reducible insertion and
  calls `do_inc_add_edge_dfs` twice for the same edge (harmless today, but an implicit
  idempotence assumption on the DFS layer that should be stated or removed).
- Harness gaps (graph.py:1150): removals strictly LIFO; adds and removes never
  interleave; only dense `random_digraph` inputs (~n²/2 edges); n ≤ 12–14. The new
  fuzzers close the first two; M2 ports them.

---

## 3. The graph model decision (prerequisite for the paper)

Define the **reachable model**: every node with at least one incident edge is reachable
from the designated root; nodes become isolated before they are deleted. All four live
algorithms are empirically correct in this model — including deletion orders and
interleavings the original harness never tried. Everything broken is outside it.

For the paper (and M3) choose one:

- **Option R (recommended): commit to the reachable model.** State it as a precondition
  (it is the natural CFG model — compilers prune unreachable code), enforce it with a
  cheap debug assertion, and make the harness generate only model-conforming sequences
  (reachability-preserving deletion; cascade-prune otherwise). Cost: none. The
  "dynamic LNF" claim is scoped but honest, and dominators literature uses the same
  restriction.
- **Option V: canonical virtual-root maintenance.** Extend the DFS layer to merge a
  virtual-root component into an older component when an edge makes it reachable
  (essentially single-source incremental reachability from the virtual root), and to
  split on deletion. This makes the dynamic jungle agree with `do_dfs` discovery
  semantics and would genuinely fix F2/F3. Cost: decremental reachability is the hard
  direction (deletions may require discovering that a component is *no longer* reachable
  — this is dynamic single-source reachability, its own research problem). Recommended
  only as a stretch goal after the paper's core.

---

## 4. Milestones

**M0 — Hygiene (small, immediate). — DONE 2026-07-12.**
Done via the `lnf/` split (root `lnf.py` frozen, see layout above):
- F4 fixed: dead `test_inc_dec_graph_random()` call removed from test.py; the
  `paper_inc_dec_irreducible_lnf` stub stays, annotated as M7 work.
- lnf.py:409–411 transition guarded in `lnf_irred.py` (`if looptypes[h] == IRREDUCIBLE:`
  matching `unpropogate_irreducible`); full invariant assertion mode deferred to M4.
- Dead blocks lnf.py:107–201, debug scaffolding lnf.py:378–383/385–389, and the
  broken never-called `do_inc_is_reducible_tarjan_lnf` (lnf.py:1560–1566, wrong arity)
  omitted from the split.
- test.py:131–132 comments now truthful: both non-connected verifies FIXME'd (F2/F3, M3).
*Accepted:* `python test.py lnf paper` completes; `python test.py lnf verify` green;
all §7 suites green against `lnf_all`.

**M1 — Retire `havlak_reparent_irreducibles`. — DONE 2026-07-12.**
Both copies (inc: lnf.py:322–357, dec: lnf.py:676–722) and their commented call sites
(lnf.py:380, lnf.py:762) omitted from `lnf_irred.py`, per F1 (this also removes the
latent lnf.py:703 crash). If a rebuild-style fallback is ever wanted, the honest one is:
recompute `new_algo_loops` restricted to `subTree(lca)` — write it fresh against the
invariants of M4 rather than repairing that code. The F1 failure data is kept as a paper
anecdote (naïve local rebuild is *not* trivially correct).
*Accepted:* dead code gone from the package; connected suites still green.

**M2 — Port the adversarial fuzzers into the repo. — DONE 2026-07-12 (subsumed by M3).**
(a) arbitrary reachability-preserving deletion-order fuzz and (b) interleaved
add/remove fuzz are now first-class suites in `lnf_verify.py`
(`verify_dyn_irreducible_lnf_ordered`, 1000 iterations, fixed seed;
`verify_dyn_irreducible_lnf_interleaved`, 100 seeds × 300 ops), wired into
`test.py lnf verify`. (c) The F2/F3 minimal counterexamples are multi-source and thus
out of scope under M3's model decision — they remain documented in §2.2 and
reproducible via `lnf_audit/shrink_driver.py` as the model-boundary corpus. (d) Seeds
fixed in the suite defaults.
*Accepted:* both suites green at full volume inside `test.py lnf verify` (~23s total).

**M3 — Resolve the multi-source semantics. — DONE 2026-07-12: Option R adopted.**
The reachable model (§3) is now the stated precondition: enforced by
`check_reachable_model` (lnf_verify.py) after every operation of the M2 suites, and
documented in the `test.py lnf_verify` docstring. Multi-source graphs are out of scope
by definition — the old non-connected FIXME lines are removed from test.py rather than
re-enabled, since `graph.random_digraph(n, False)` generates model-violating sequences
by construction. lnf.py:463 revisited and kept: the early return is correct *given* the
model (if `x` heads a live loop, removing a body-sustaining tree edge would strand the
body unreachable, which the model excludes) — annotated in `lnf_red.py`. Option V
(virtual-root canonicalization in the DFS layer) remains a documented stretch goal.
*Accepted:* no expected-fail cases remain; FIXMEs removed; suites green.

**M4 — Invariants and correctness argument. — DONE 2026-07-12 (see §9).**
Invariants I0–I4 stated in §9 with two proved lemmas (the tree-path lemma and its
corollaries covering all forward/cross no-op and entries-only cases) and named proof
obligations O1–O7 for the remaining cases, of which O7 (Lemma R, the `reparent`
containment claim) is the paper's core obligation. The online checker is
`check_lnf_invariants` (lnf_verify.py): oracle-free structural validation of I2a/I3/I4
run after **every** operation of the ordered/interleaved suites, alongside full oracle
comparison (I1 + exact-E I3) — `check_havlak` generalized and actually wired in.
Negative-tested: seeded corruptions of headers, types, and the model are all detected.
*Accepted:* §9 written; assertion mode green at full suite volume.

**M5 — Complexity analysis and adversarial benchmarks. — DONE 2026-07-12 (see §10).**
Remediation (a) implemented as the change-bounded dec-reparent scan with an unbounded
measured separation on the leaf-removal adversary (173× at n=6400, flat vs Θ(n));
(b)–(c) consciously deferred to the manuscript work per the §7 posture. Measured
results, the honest dense-workload finding (dynamic ≥ offline recompute at n=400
dense), and the remaining cost inventory are in §10. Original inventory of
change-unbounded costs, i.e. work done even when the LNF does not change at all:

1. **`reparent_irreducibles` subtree scans** — every tree-edge insert with
   `loopcounts[2] > 0` scans `sorted(subTree(y))` (lnf.py:266); every non-back-edge
   delete scans `sorted(subTree(lca(x,y)))` (lnf.py:605): Θ(|subtree| log) per op even
   when no irreducible loop is anywhere near the edge.
2. **Root-path head-scans** — the tree-edge branches walk `dfs_tree.pred` to the root
   recomputing the back-edge-source set `b` over `pred[head]` at each step
   (lnf.py:390–397, 440–445; dec analogue lnf.py:787–810): Θ(Σ indegrees along the root
   path) per op.
3. **`find_loop_head` chain walks** — Θ(chain length), uncompressed (the dec-reducible
   copy memoizes per-op only, lnf.py:450–458; the Havlak copies not at all).
4. **`lca`/`allAncestors`/`isAncestor` on `graph.Tree`** — Θ(depth) linear walks.
5. **`loop_preds`/`loop_preds_actual` entry unions** — Θ(|loopentries|) per visited node.

Remediation plan, in increasing order of machinery (each independently useful):
- **(a) Interval-indexed irreducible registry** (small change, kills item 1): maintain a
  DFS-interval-ordered index (sorted list / balanced tree over `dfs_int`) of (i) heads
  with nonempty `loopentries` and (ii) nodes whose `loopheaders` is not a DFS ancestor.
  `allentries` collection becomes a range query over the subtree interval: O(k log n)
  for k relevant nodes instead of Θ(subtree). Both maintained sets change only where the
  core already writes, so upkeep is O(log n) per state write.
- **(b) Back-edge summaries on the DFS tree** (kills item 2): maintain per-node "has a
  back-edge source in my subtree targeting me/an ancestor" aggregates in a dynamic-tree
  structure (top tree / link-cut tree over the DFS tree), so the nearest-loop-forming
  ancestor is found in O(log n) instead of walking the root path.
- **(c) LNF as a dynamic forest** (kills items 3–4): header chains have nested DFS
  intervals, so `find_loop_head(x, head)` is a monotone predicate along the root path —
  representable as a binary-searchable path query in a link-cut/Euler-tour forest over
  the LNF itself: O(log n) per find, and link/cut are exactly the loop-create/dissolve
  operations the algorithms already perform.
With (a)–(c), per-op cost becomes O((‖δ‖ + 1) · polylog) where ‖δ‖ is the size of the
change region — the bounded-incremental-computation ideal (see §8). Without them the
honest claim is worst-case O(n + m) per op with instance-local behavior in practice.
Benchmarks: Ramalingam's quadratic generators (lnf.py:1375, 1391), long tree-edge chains
into deep loops, and the real CFG corpus (`get_real_cfgs`).
*Accept:* a complexity section with per-op worst-case, change-bounded (if (a)–(c)
adopted), and observed plots; known pathologies stated.

**M6 — The other three definitions as views over the Havlak core. — DONE 2026-07-12 (see §11).**
All three are genuine derivations from core state: reduced-Havlak as a single
union-find pass (no graph traversal); Steensgaard with the region top level, entries,
and all reducible structure taken from the core (transitive bodies = SCCs, entries =
`{m} ∪ keys(E[m])`) and recursive-SCC graph work confined to irreducible-containing
outermost regions; SGL via the Steensgaard view and the `steensgaard_to_sgl` converter
(equivalence with the SGL oracles now machine-checked). Cross-verified per op in
`verify_dyn_lnf_views` (lnf_views.py), wired into `test.py lnf verify` — 5250 states,
exact equality. Research payload: three canonicity findings culminating in the
measured fact that the common-entry reduced forest is **not** DFS-independent (§11.2).
*Accepted:* per-op oracle equality for all three views at full suite volume.

**M7 — Dominators for free + paper assembly. — IN PROGRESS 2026-07-12.**
Status update: the dynamic-dominators half already exists — `dominators.py`
`METHOD_LNF` consumes the core's `loopentries` in its idom recomputation
(dominators.py:157–180) and is green under `test.py dom verify`; what remains is
exposition (the Ramalingam-reduction framing). Manuscripts located: the reducible
paper (`lnf_paper/reducibleloopnestingforest.tex`, on arXiv) and the irreducible
material (dissertation §sec:lnf + appendix apx:algos). Revision items the audit
mandates (see final assessment):
1. **State the reachable model as a precondition.** The dissertation's "add a virtual
   root r★ with edges to each entry; all definitions apply verbatim" is true offline
   but is exactly what F2/F3 falsify for the *dynamic* algorithms — must be scoped.
2. Replace "random CFGs and exhaustive small graphs" evidence claims with the M2–M6
   suite volumes (arbitrary deletion orders, interleaved sequences, ~500k oracle-checked
   ops, per-op invariant checking) and cite the model-boundary counterexamples.
3. The locality propositions conflate "changes only within the region" (true) with
   "works only within the region" (false pre-M5(a): subtree scans; now candidate-bounded
   for dec, with the 368× adversary separation as evidence).
4. Qualify Havlak "canonically chooses single headers" with the §11.2 canonicity
   findings (headers/nesting inside irreducible clusters are DFS-dependent even after
   common-entry reduction; measured 29%).
5. Upgrade the correctness sketches: Lemma T + corollaries are now proved (§9.3);
   Lemma R (O7) is the honest open core and should be stated as such or proven against
   the M5(a) candidate formulation.
6. Refined Havlak (original paper's split construction) is now implemented
   (`refined_havlak_loops` + view + paper-anchored tests); note its trigger is itself
   DFS-dependent (the paper's own second figure applies a DFS1 split under DFS2).
Still open: `paper_inc_dec_irreducible_lnf` figure generator; real-CFG small-edit
benchmark (the dense-random counterweight, §10.2).
*Accept:* revised manuscripts incorporating items 1–6; figure generator filled.

---

## 5. Unified design for all four LNF definitions

Feasibility verdict: **one maintained core + three derived views**, not literally one
function with flags. The unification insight, already latent in the repo's offline code:

1. **All four definitions coincide on reducible graphs** (`check_loops` asserts
   SGL == Steensgaard == Havlak == Tarjan there, lnf.py:896–902). Views can only diverge
   inside irreducible regions.
2. **The dynamic Havlak core already localizes irreducibility changes**: the only places
   `looptypes` flips to/from IRREDUCIBLE or `loopentries` changes are
   `propogate_irreducible`, `unpropogate_irreducible`, and the two `reparent_irreducibles`
   bodies. These are precisely the hook points where each view updates its extra state.

Per definition:

- **Reduced-Havlak (Ramalingam).** Offline it is Havlak plus a partition merging
  irreducible headers along header chains touched by the same LCA-deferred cross/forward
  edges (`lin_havlak_loops`' `rlh` disjoint set, lnf.py:1030–1036), or equivalently
  merging irreducible parent-child headers sharing an entry
  (`havlak_to_reduced_havlak`, lnf.py:1072 — note this variant needs dominance, the
  `rlh` variant does not). Dynamic plan: maintain the merge partition keyed off
  `loopentries` deltas — a merge is created exactly when `propogate_irreducible` walks a
  header chain (merge the chain segment), and must be re-derived for the affected chain
  when `unpropogate_irreducible`/`reparent` shrink entries. Deletion breaks union-find
  merges, so store the partition as per-chain interval marks recomputed from
  `loopentries` for the touched headers only (the dynamic core already visits exactly
  those headers). This is the cheapest view and the DFS-independent one — lead with it
  in the paper.
- **Sreedhar–Gao–Lee.** Offline it needs the dominator tree (levels + J-edges); its
  irreducible loops are SCCs at the outermost dominator level of the region, and
  `steensgaard_to_sgl` (lnf.py:824) converts Steensgaard→SGL. The repo already maintains
  dynamic dominators (`dominators.py`, verified by `test.py dom verify`), so the dynamic
  view is: when the Havlak core touches an irreducible region, recompute the region's
  SGL flattening (SCC of the collapsed region at its top dominator level) locally —
  region = the header chain + `loopentries` scope the core just touched. Cross-verify
  against `modified_sreedhar_gao_lee_loops` which is already DFS-back-edge based and
  closest in spirit to the core.
- **Steensgaard.** Nested-SCC semantics (`steensgaard_loops`, lnf.py:1220 is literally
  recursive Tarjan SCC with entry-edge removal). Two dynamic routes:
  (a) piggyback the repo's dynamic SCC machinery (`sccreach`) applied recursively but
  *only inside the loop bodies the Havlak core touched* — bodies are available as the
  `worklist`/`loopbody` sets the core just computed; (b) derive from Havlak: Steensgaard
  bodies are refinements of Havlak bodies obtained by iterated removal of entry in-edges
  — `loopentries` gives the entry sets, so the refinement is a local fixed-point per
  touched region. Route (b) keeps everything inside one module; route (a) reuses audited
  code. Schedule last; it is optional for the paper's core claim.

Architecturally: give the core three callback slots (`on_irreducible_mark(head, v, w)`,
`on_irreducible_unmark(head, ...)`, `on_reparent(region)`) invoked from the three hook
points; each view registers its maintenance. Havlak = no callbacks. This is the honest
"one function, little details differ" — shared control flow, per-definition deltas of
tens of lines each, single fuzz harness comparing all four against their offline oracles
simultaneously.

## 6. Dominators for free

Ramalingam's construction ("On loops, dominators, and dominance frontiers"): collapse
each loop of the (reduced) LNF to a single node — the result is a DAG; compute DAG
dominators in linear time; expand loops back, attaching each loop body's dominator via
its header. Consequences here:

- Dynamic reduced-Havlak (M6 view 1) + incremental DAG dominator maintenance on the
  collapsed quotient graph ⇒ dynamic dominators. Edge operations that stay inside one
  loop body never change the quotient DAG — the LNF core tells us this *for free*
  (the op's `head`/`worklist` scope), giving a natural change-localization argument that
  standard dynamic-dominators papers (e.g. depth-based SGL updates in `dominators.py`)
  lack.
- Verification is cheap: the repo already has three dominator implementations to
  cross-check per-op.
- Note the direction dependency: use the `rlh`/entry-based reduced-Havlak (no dominators
  needed as input), *not* `havlak_to_reduced_havlak` (which consumes `dom_tree` — that
  would be circular).

This is the strongest "foundational" claim of the paper: one maintained structure
(Havlak core + entries) from which reduced-Havlak, SGL, Steensgaard, *and* the dominator
tree are all derived with locally-scoped updates.

---

## 7. Publication assessment (heads-up for the M7 manuscripts)

Honest read on strength, assuming the two existing manuscripts (reducible, irreducible)
match what the code does today.

**Novelty.** Dynamic (incremental *and* decremental) loop nesting forest maintenance
appears genuinely unpublished — the dynamic literature covers dominators (Sreedhar–Gao–Lee
incremental; Georgiadis–Italiano et al. experimental and partial theory), SCCs, and
reachability, but not loop forests, and not the four-definition landscape. A proper
related-work sweep is an M7 gate, but the core claim is credible. The "balanced inc+dec"
requirement is itself the interesting regime: incremental-only reducible LNF is close to
offline Tarjan with union-find (and could likely be proven O(m·α) total by the same
charging argument); it is supporting *deletions* that forbids plain union-find (no
un-union) and forces the header-chain-walk design — that tension is the story.

**Asymptotics, as coded.** No worst-case per-op improvement over recompute-from-scratch
can be claimed today: single ops are Θ(n+m) worst case (§M5 items 1–2), and offline is
already near-linear. Note also the unavoidable floor: one edge op can change Θ(n) LNF
entries (a back edge closing a giant loop), so worst-case per-op Ω(n) is inherent in the
explicit representation — meaning *worst-case per-op* is the wrong yardstick altogether.
The right frameworks, in order of paper strength:
1. **Bounded incremental computation (Ramalingam–Reps):** cost O(f(‖δ‖)) in the size of
   the change region. With M5(a)–(c) the algorithms plausibly reach O((‖δ‖+1)·polylog) —
   that is a theorem worth a top algorithms venue. Caveat to check early: Ramalingam–Reps
   also proved several maintenance problems *unbounded* in this model; verify LNF (and
   the dominator derivation) don't fall in that class before promising the bound.
2. **Amortized over op sequences** (e.g. insertion-only total O(m·α) for the reducible
   case; mixed-sequence bounds with dynamic trees).
3. **Empirical** (what exists now): instance-local behavior vs offline recompute.

**Venue fit.**
- As-is (correct + empirical only): strong fit for TOPLAS / CC / CGO / ACM JEA — the
  compiler audience values the four definitions, the entries maintenance, and working
  code; reviewers there won't demand change-bounded theorems.
- With M5(a) at least (cheap) and the bounded-incremental analysis: TALG / ESA / SEA
  territory; with the dominators-for-free reduction carried through dynamically (M7),
  it becomes a package — "first dynamic LNFs, change-bounded, dominators derived" —
  that could aim at SODA/TALG. Fully dynamic dominators with good provable per-op
  bounds is a recognized open area; even a special-case contribution (reducible CFGs)
  via the LNF route raises the ceiling.
- Split strategy: the **irreducible manuscript is the headliner** (novelty: four
  definitions, `loopentries`, dominators); the reducible one needs a tight theorem
  (e.g. the O(m·α) insertion-only bound + a matching deletion story) or risks reading
  as an engineering delta over Tarjan.

**Two spec-level issues reviewers will attack — fix before submission.**
1. *DFS-dependence:* the maintained Havlak forest is relative to the maintained DFS
  jungle, which depends on operation history. Either state the object as "Havlak LNF
  w.r.t. the maintained DFS" (and prove the DFS layer's contract), or lead with the
  canonical objects — reduced-Havlak (Ramalingam's point is precisely that it is
  DFS-independent) and Steensgaard (SCC-based, canonical) — with Havlak as the engine.
2. *Graph model:* the reachable model (§3) must be stated as a precondition, with the
  multi-source failure documented as out of scope (or fixed via §3 Option V).

**Breakthrough room vs "good as it gets".** No off-the-shelf data structure solves this
problem; the ingredients for the polylog change-bounded version are all standard
(interval indexes, top/link-cut trees, Euler-tour forests) but composing them around
`reparent_irreducibles` is real work and is where any breakthrough lives. Recommended
posture: keep the current structures as the implementation baseline (they are simple,
auditable, and empirically local), add M5(a) regardless (small and removes the known
hotspot), and pursue (b)–(c) only as far as the theory paper needs — not because the
implementation demands it.

## 8. Reproduction appendix

Fuzz/verification drivers written during this audit live in `lnf_audit/` (run from that
directory; they import the repo modules via a relative path). All of them test root
`lnf.py` by default and the split package when `LNF_MODULE=lnf_all` is set (or passed as
the module argument to `verify_driver.py`). Formal integration into `test.py` is M2.

- `lnf_audit/verify_driver.py` — faithful replica of `verify_dyn_{ir,}reducible_lnf`
  with module, kind, connectivity, node-count, iteration, and seed parameters.
  Reproduce F2/F3:
  `python verify_driver.py lnf red 0 12 100 0,1,2` (all fail),
  `python verify_driver.py lnf irr 0 10 100 0,1,2,3,4` (all fail on removals);
  connected equivalents (`... 1 ...`) pass.
- `lnf_audit/shrink_driver.py` — replay + delta-debug minimizer; produced the F2/F3
  minimal counterexamples above (`python shrink_driver.py irr 0 10 0`).
- `lnf_audit/order_test.py` — scripted add/remove sequences; demonstrates the
  LIFO-shielding effect (`[(1,4),(4,6),(6,4)]` with tree-edge-first removal).
- `lnf_audit/fuzz_reachable.py` — arbitrary reachability-preserving deletion orders;
  1200 graphs, 0 fails (`python fuzz_reachable.py <seed> 300 10 20`).
- `lnf_audit/fuzz_interleaved.py` — interleaved ops in the reachable model;
  90 seeds × 300–400 ops, 0 fails (`python fuzz_interleaved.py 0 50 400 11`).
- F1 reproduction (HISTORICAL — the hrp module copies were deleted per user directive,
  §14.2; regenerate via the sed commands below against frozen root lnf.py if ever
  needed): `sed 's/^    reparent_irreducibles(y)$/    havlak_reparent_irreducibles(y)/'
  lnf.py > lnf_audit/lnf_hrp_inc.py`, analogously
  `s/^    reparent_irreducibles(head, x)$/    havlak_reparent_irreducibles(head)/` for
  dec; `verify_driver.py lnf_hrp_inc irr ...` failed immediately, dec on removals.

---

## 9. Invariants and correctness argument (M4)

### 9.1 Specification

After every operation, the maintained tuple `(loopcounts, loopheaders, looptypes,
loopentries)` = (C, H, T, E) must equal
`adapt_offline_havlak(new_algo_loops(succ, dfs_int))`: the Havlak LNF **with respect to
the maintained DFS jungle**, carrying Wei–Mao–Zou–Chen re-entry edges. The object is
DFS-relative (§7 issue 1); the jungle itself is maintained by `dfs.py` and treated here
as a contract (I0). Notation: `subTree(h)` and ancestor tests are w.r.t. the current
DFS intervals; body(h) = the set `{x : H[x] = h}`.

### 9.2 Invariants (hold between operations)

- **I0 (precondition):** the reachable model (§3) holds, and `(dfs_tree, dfs_int)` is a
  valid DFS jungle of the current graph.
- **I1 (forest):** H is the Havlak forest w.r.t. (G, DFS): processing headers in
  reverse preorder, body(h) is the reach-under closure of h's back-edge sources
  (collapsed via innermost-loop representatives), and H[x] is the innermost header
  whose body contains x.
- **I2 (subtree locality):** body(h) ⊆ subTree(h). Consequently **I2a:** H[x] is a DFS
  ancestor of x, and DFS intervals strictly nest along every header chain. (Havlak's
  collapse records a non-descendant predecessor as an entry instead of a body member,
  so bodies never escape the header's subtree.)
- **I3 (entries):** for every h with E[h] ≠ ∅: E[h][v] is exactly the oracle's re-entry
  record — the set of predecessors f of re-entry node v such that f→v is a non-back,
  non-self edge with f **not** a DFS descendant of h. (v itself need not be a
  descendant of h: cross-edge re-entries can be recorded on non-descendants, which is
  what `reparent`'s LCA handling covers.) No empty inner sets or empty E[h] dicts are
  retained.
- **I4 (types and counts):** T[h] = IRREDUCIBLE ⇔ h ∈ E; any h with nonempty body has
  T[h] ∈ {REDUCIBLE, IRREDUCIBLE}; T[h] = SELF iff h's only loop is a self-edge;
  C = the multiset counts of T.

Machine checking: the structural parts of I2a/I3/I4 are validated oracle-free by
`check_lnf_invariants` (lnf_verify.py) after **every** operation of the M2 suites; I1
and the exact-E half of I3 are validated by full oracle comparison in the same suites.

### 9.3 Two load-bearing lemmas (proved)

**Lemma T (tree-path lemma).** If y ∈ subTree(x), then x reaches y in G via tree edges
alone. *Proof:* the DFS tree path x→…→y consists of tree edges, which are graph edges. ∎

**Corollary T1 (forward edges never change bodies).** Inserting or deleting a forward
edge x→y leaves H unchanged; only E (and hence T/C) can change.
*Proof.* Bodies are reach-under closures of predecessors, so a new pred-edge x→y can
only add x (and x's pred-closure) to loops whose body already contains y. Fix such a
loop h. If x ∉ subTree(h), Havlak records an entry, not a body member (I2). If
x ∈ subTree(h): y ∈ subTree(x) (forward edge), so by Lemma T the tree path x⇝y —
which stays inside subTree(x) ⊆ subTree(h) — already connected x to y before the new
edge; hence x was already in body(h), and the closure is unchanged. Deletion is
symmetric: the tree path survives removal of the forward edge. ∎
(This is why the code's forward-edge branches — inc lnf.py:366–369, dec
lnf.py:737–743 — touch only E.)

**Corollary T2 (no-op cases).** Inserting or deleting a forward or cross edge x→y with
H[y] = 0 changes nothing. *Proof:* bodies can change only for loops containing y (the
reach-under argument of T1) — there are none; and entries are only recorded on loops
whose region contains the entered node — again none. ∎
(inc lnf.py:366, dec lnf.py:734.)

### 9.4 Case analysis — insertion x→y (after the DFS layer processes the edge)

| Case | Action (lnf_irred.py) | Status |
|------|----------------------|--------|
| x = y | T/C update only | proved (trivial; oracle marks SELF unless already a header) |
| forward or cross, H[y] = 0 | no-op | **proved** (Cor. T2) |
| forward, H[y] ≠ 0 | `propogate_irreducible(H[y], y, x)`: walk y's header chain, record (x→y) as re-entry at every header not containing x, inheriting inner entries | bodies unchanged **proved** (Cor. T1); exact entry sets = obligation **O1** |
| back | head = y; reach-under from `loop_preds(x, y)`, then escalate the header chain (each enclosing loop can extend since the new edge closes paths into its body); entries propagated for non-descendant preds met en route | obligation **O2**: only loops on y's header chain (plus their new members) can change, because a new pred edge affects only reach-under closures of loops whose body contains y — then induct along the chain in reverse preorder |
| cross, H[y] ≠ 0 | `propogate_irreducible` along y's chain until the first header h with x ∈ subTree(h) (mirrors the oracle's deferral of cross edges to the LCA), then a back-edge-style extension at h | obligation **O3** (same shape as O2) |
| tree | `reparent_irreducibles(y)`, ancestor head-scan, entries cleanup along the root path | **O7** (Lemma R, §9.6) |

### 9.5 Case analysis — deletion x→y (classified on the pre-removal DFS; DFS updated first)

| Case | Action | Status |
|------|--------|--------|
| x = y | T/C only | proved (trivial) |
| forward | `unpropogate_irreducible` along y's chain for heads not containing x | bodies unchanged **proved** (T1 dual: the tree path survives); exact entry sets = obligation **O4** |
| cross / back-cross, H[y] ≠ 0 | unpropogate on heads not containing x; the innermost head containing x may lose members that reached its back-edge sources only via x→y — recomputed by survivor reach-under | obligation **O5** |
| back (y = H[x]) | recompute body(y) from remaining back-edge sources; members no longer reaching any source are lifted, with `newhead` ascending `dfs_tree.pred` (the lifted nodes' new innermost loop may be any ancestor loop, not just the header parent), un-propagating entries of dissolved regions; empty wl dissolves the loop | obligation **O6** — subtlest non-tree case: the tree-parent ascent + per-level wl recomputation must match the oracle for every enclosing loop |
| tree / other non-back | `reparent_irreducibles(lca(x,y), x)`, then lift `find_loop_head(x, head)`; the x-side sweep (lnf.py:662–675) un-propagates entries of nodes evicted from corrected loops | **O7** (Lemma R) |

### 9.6 Lemma R — the reparent containment claim (primary open obligation, O7)

When the DFS layer re-hangs a subtree (tree-edge insertion; some deletions), the moved
region's preorder intervals change, so DFS-relative facts — edge classes, the
descendant tests inside I2a and I3 — change **only** for pairs with at least one
endpoint in the moved region. Between the DFS update and `reparent`'s completion, I2a
and I3 are transiently violated, and those violations are precisely what the
`allentries` collection detects: heads with now-in-subtree entry sources; entry
records spanning the move (found via the LCA ancestor sets); nodes whose header is no
longer a DFS ancestor.

**Lemma R (claim).** `allentries` contains every node whose H/T/E value differs
between the old and the new DFS; and the reverse-preorder re-collapse over
`allentries` — with `find_loop_head_partial`'s `corrected`/`loopbody` discipline
preventing traversal through stale headers — restores I1–I4.

**Status:** open. Empirically supported by ≈500k verified operations (§2.1 plus the M2
suites); the F1 failure of the naive rebuild variant demonstrates that getting this
set wrong is fatal, i.e. the set really is the crux. Proof-sketch direction: a node's
Havlak attributes are determined by (i) the reverse-preorder collapse order, unchanged
outside the moved interval, and (ii) descendant tests between its predecessors/headers
and the headers on its chain — and each such pair changes classification only if its
tree paths cross the re-hung edge, which is exactly the LCA-path condition `allentries`
encodes. This argument should be written against the M5(a) index formulation (the same
set computed by range query instead of subtree scan), closing O7 and the M5 hotspot
together — that combination is the natural core of the irreducible manuscript.

### 9.7 What the checkers do not cover

`check_lnf_invariants` validates structure, not oracle equality; the suites' oracle
comparison validates equality but only over the generated distributions (dense-ish
random digraphs, n ≤ ~14). Neither validates the DFS layer's contract (I0)
independently — `dfs.py` has its own tests, but a joint adversarial DFS+LNF suite at
the model boundary belongs under M5's benchmark umbrella. Negative testing of the
checkers themselves (seeded corruption of H, T/C, and the model) is done and detects
all three classes.

---

## 10. Complexity: what was fixed, what was measured, what remains (M5)

### 10.1 The M5(a) change-bounded reparent scan (implemented in `lnf_irred.py`)

`dec_havlak_lnf` now accepts two optional hints, threaded from `bind_dec_dfs_lnf` /
`dec_is_reducible` (omitting them reproduces the legacy full scan, so the API stays
drop-in compatible):

- `cur_edge` — the `dfs.do_classify_edge` class of (x, y) on the **pre-removal** DFS;
- `moved` — for a tree-edge removal, the **pre-removal** `dfs_tree.subTree(y)`.

The dec `reparent_irreducibles` phase-1 scan over `subTree(top)` is replaced by:

1. **Non-tree removal** (`cur_edge ≠ TREE_EDGE`): `do_dec_remove_edge_dfs` is a
   no-op unless `dfs_tree.pred[y] == x` (dfs.py:126), so the DFS jungle is untouched,
   I2a still holds globally, and the non-ancestor-header condition cannot fire
   anywhere. Entry-record hits require `head ∈ loopentries`, so `loopentries` is its
   own candidate index: scan = `{h ∈ loopentries : h ∈ subTree(top)}`.
2. **Tree removal** (`moved` supplied): `do_dec_remove_edge_dfs` re-hangs **only**
   nodes in its `vc = subTree(y)` (dfs.py:129, guard dfs.py:98), and by pre-op I2a any
   body node of a moved header lies inside that subtree as well, so every
   non-ancestor-header hit is inside `moved`. Scan =
   `(moved ∪ {h ∈ loopentries}) ∩ subTree(top)`.
3. **No hints**: legacy full `subTree(top)` scan.

Equivalence: both reduced candidate sets are filtered to `subTree(top)` exactly as the
full scan is, and the two hit conditions are each proven confined to the respective
candidate set, so `allentries` is **identical** to the legacy computation — validated
by the full battery (oracle comparison per op, all green). Note the inc-side reparent
needs no analogue: it is invoked with `top = y` on tree-edge insertion, where
`subTree(y)` *is* the re-hung region, and the DFS layer's own restructuring cost
already covers it (dfs.py:80–86). Instrumentation: `lnf_irred.reparent_stats` counts
fast/moved/slow invocations and total nodes scanned.

The invariant making case 1 maximally effective — entry *nodes* are DFS descendants of
their header between operations (**I3b**) — is now also machine-checked in
`check_lnf_invariants` and held across the entire battery (≈500k operations), so
non-tree removals typically shrink to an early-return no-op inside reparent.

### 10.2 Measured results (`lnf_bench.py`; Windows, CPython 3.13)

**Leaf-removal adversary** (wide star + one irreducible region; removing the tree edge
to a leaf drives reparent's `top = lca` to the virtual root, so the legacy scan visits
the whole jungle while the truly moved set is the single leaf). Mean dec-LNF time per
removal, 200 rounds:

| n | legacy | M5(a) | speedup |
|---|--------|-------|---------|
| 400 | 129.4 µs | 9.4 µs | 14× |
| 1600 | 499.2 µs | 10.0 µs | 50× |
| 6400 | 1986.4 µs | 10.8 µs | 184× |
| 25600 | 9155.2 µs | 24.9 µs | **368×** |

(Rescaled after the iterative DFS rewrite removed the recursion ceiling.) Legacy grows
Θ(n); M5(a) is near-flat (2 nodes scanned per call). The separation is asymptotically
unbounded, and the workload is realistic (dead-code elimination removing a leaf block).

**Random reachable workload** (adds then arbitrary-order removals, m = 3n, 3 seeds).
Phase-1 scan volume per reparent call: legacy 70 / 139 / 276 nodes at n = 100/200/400
(Θ(n)); M5(a) 24 / 38 / 79 (≈3.5× less; still growing because moved subtrees grow on
dense random churn). Wall-clock per-op is unchanged on this workload — the DFS-layer
update and the remaining Θ(n) LNF components (§10.3) dominate there.

**The honest dense-workload finding.** At n = 400, m = 3n, arbitrary-order removals:
mean per-op dynamic ≈ 3.9 ms vs **offline from-scratch recompute (do_dfs +
new_algo_loops) ≈ 2.6 ms**. On dense random churn the dynamic algorithms lose to
recompute. Dynamic maintenance pays off on workloads with locality — small edits to
large, mostly-stable CFGs — which is exactly the compiler use case. The M7 experiments
must therefore lead with the real CFG corpus (`get_real_cfgs`) and small-edit
sequences, not dense random graphs; presenting the dense-random result anyway
(as the workload boundary) will preempt the obvious reviewer objection.

**Ramalingam quadratic family** (`generate_quadratic_counter_example`, incremental
build): total insertion time 0.46 / 3.2 / 25.5 / 208 s at k = 100/200/400/800
(n = 302/602/1202/2402, ~8× per doubling) — the dynamic algorithms inherit offline
Havlak's pathological family, through both the DFS layer and the LNF layer. (The
recursion-depth limitation originally noted here was resolved by the iterative DFS
rewrite; k = 800 runs at DFS depth ≈ 2400 without `sys.setrecursionlimit`.)

### 10.3 Remaining change-unbounded costs (M5 inventory items 2–5, unfixed)

Root-path head-scans (Θ(Σ indegrees along the root path) per tree-edge op),
uncompressed `find_loop_head` chains, Θ(depth) `lca`/`allAncestors`/`isAncestor`, and
Θ(|loopentries|) unions in `loop_preds*`. On dense random workloads these — plus the
DFS layer itself — are now the dominant terms. They are the (b)/(c) remediations
(back-edge summaries in a dynamic tree; the LNF as a link-cut/Euler-tour forest) and
are deferred to the manuscript phase per the §7 posture: the implementation stays
simple and auditable; the theory paper gets the polylog upgrade path with the Lemma R
proof written against the same candidate-set formulation (§9.6).

---

## 11. The four definitions as views over the Havlak core (M6)

### 11.1 What was built (`lnf_views.py`)

- **`reduced_havlak_view`** — Ramalingam's common-entry reduced forest derived from the
  maintained core `(C, H, T, E)` in a single union-find pass over core state: no graph
  traversal, no offline loop recomputation. The pass mirrors `havlak_to_reduced_havlak`,
  which by I1–I4 consumes exactly what the core maintains; on reducible states
  (`loopcounts[2] == 0`) it degenerates to a copy. This is the genuinely dynamic view
  and the M7 dominators feedstock. Current per-query cost O(n α(n)) (plus an order
  sort); a chain-incremental variant (merge flags are pointwise on header-chain pairs,
  so they change only where the core writes) is the specified upgrade.
- **`steensgaard_view`** — a real derivation, not a recompute. Three facts extracted
  from the core (each a consequence of I1–I4 plus Lemma T, and validated exactly by
  the suite): (i) every nontrivial top-level SCC equals the **transitive body** of a
  unique outermost Havlak header m — m is the SCC's minimum-preorder node, which is
  also Steensgaard's header choice; (ii) the SCC's entry nodes are exactly
  `{m} ∪ keys(loopentries[m])`, with external-predecessor sets given by
  `loopentries[m]` itself (any in-subtree predecessor of a body node is itself in the
  body, by Lemma T reach-under closure — so "external to subTree(m)" coincides with
  "external to the SCC"); (iii) purely reducible regions coincide with the core and
  are copied verbatim. Consequently the recursive-SCC graph work runs **only inside
  outermost regions containing an IRREDUCIBLE header**; everything else is core state.
- **`sgl_view`** — derived from the Steensgaard view via the offline
  `steensgaard_to_sgl` converter (whose previously-unvalidated equivalence with
  `sreedhar_gao_lee_loops` is now machine-checked on every suite state); on reducible
  states, the core copy. The converter's dom-level sweep is O(n); region-scoping it is
  the remaining upgrade.
- **`verify_dyn_lnf_views`** — per-operation cross-verification of all three views
  against `reduced_havlak_loops`, `sreedhar_gao_lee_loops` (plus the
  `modified_` variant, asserted equal), and `steensgaard_loops`, over interleaved
  reachable-model sequences; wired into `test.py lnf verify`. It also machine-checks
  the previously-unvalidated offline equivalence rlh == htorh (the two reduced-Havlak
  constructions) on every state. All green: 5250 states, exact equality throughout.

### 11.2 Canonicity findings (discovered by the DFS-independence probe)

The suite compares the reduced forest computed on two different DFS orders per state.
Three successively deeper facts emerged, each worth stating in the manuscripts:

1. **Representative naming is DFS-dependent.** The header of an irreducible cluster is
   its first-visited entry; e.g. on `{1→7,8; 7→1,5,7,9; 8→9; 9→8}` the loop {8,9} is
   named 9 under one order and 8 under the other. Canonical comparison must therefore
   compare **loop families**, not labeled forests.
2. **Direct-children encoding leaks the naming into the nesting.** An inner cluster
   participates in its enclosing loop only through its (DFS-elected) header, so even
   member sets of enclosing loops differ unless loops are compared as **transitive**
   member sets. Laminarity makes the transitive family lossless: containment uniquely
   reconstructs the nesting.
3. **Self-loop marks are absorbed DFS-dependently** (a node's single type slot drops
   its SELF mark when elected an (IRR)REDUCIBLE header), so canonical comparison
   re-derives self-loops from the graph. `canonical_loops` (lnf_views.py) implements
   the resulting canonical form: transitive (member set, type) families with
   normalized self-loops.

**Even then, the common-entry reduced forest is not canonical.** On the dense core
`{1↔2↔3↔4}`-like states, different DFS orders yield genuinely different nested
irreducible sub-loops ({2,4} vs {3,4}) that rlh does not merge because they share no
common entry vertex — exactly the gap the `reduced_havlak_loops` comment anticipated
("theoretically the minimal forest would also join irreducible loops which do not
dominate each other"). Measured rate: the canonical family differs between two DFS
orders on **29% of the irreducible-bearing random states** (1523/5250 overall states
probed at `test.py lnf verify` volume). Consequences:
- The paper must not claim DFS-independence for the common-entry reduced forest; the
  canonical object needs the coarser Undom merge (or SCC-style flattening à la
  SGL/Steensgaard). Formalizing that coarser merge — and whether it is exactly the
  loop forest of Ramalingam's reduced graph — is now a concrete M7 research item.
- For the dominators-for-free route (§6), the derivation must either use the coarser
  canonical merge or be stated relative to the maintained DFS.

### 11.3 M6 status

All three views are genuine derivations from the maintained core, cross-verified
per-op at full suite volume (5250 states, exact equality): reduced-Havlak as a single
core-state pass; Steensgaard with graph work confined to irreducible-containing
outermost regions (top level and all reducible structure straight from core state);
SGL through the Steensgaard view plus the converter. Remaining upgrades (deferred to
the manuscript phase with M5(b)/(c)): region-scoping the SGL converter's dom-level
sweep, and change-driven (rather than per-query) view refresh keyed off the core's
touched regions. The canonicity findings of §11.2 are the milestone's research
payload. CORRECTION (referee round 2): `verify_inc_dec_dominators_lnf` was a `pass`
stub, so the earlier claim that METHOD_LNF was verified by `dom verify` was vacuous.
It is now REAL: `lnf_verify.verify_dyn_dominators_lnf` maintains DFS + LNF core +
dominator tree/J-edges side by side on interleaved reachable sequences and
oracle-checks per op (8,634 ops across 50 seeds, green); dominators.py delegates to it.

## 12. DFS-layer change-summary interface (specification)

What the LNF layer needs returned from the DFS update functions — nothing more:

- **`do_dec_remove_edge_dfs` → `(edge_class, moved)`** where `edge_class` is the
  pre-removal `do_classify_edge` class and `moved` is its internal `vc`
  (the pre-removal `subTree(y)`) when the edge was a tree edge, else `None`/empty.
  Gain: **constant-factor** — `bind_dec_dfs_lnf`/`dec_is_reducible` currently
  recompute both (`subTree(y)` duplicates a traversal `do_dec` already performs).
  LNF changes needed: none — `dec_havlak_lnf` already accepts `cur_edge`/`moved`;
  the binds just forward the return value instead of recomputing. The reducible pair
  (`do_dec_reducible_tarjan_lnf`) has no use for it today.
- **`do_inc_add_edge_dfs` → `(restructured, moved)`** where `moved` is the set of
  nodes whose **tree parent changed** (with their old parents, or equivalently the
  old-root-path anchor per moved node). Gain today: none required — no LNF change
  needed to consume it, because the inc reparent's `subTree(y)` scan is already
  dominated by the DFS layer's own interval renumbering (moving y forces renumbering
  all of `subTree(y)`: Θ(|subTree(y)|) unavoidable in the explicit-interval
  representation). Its value is for the **next** stage (below) and for Lemma R: the
  inc restructure can re-hang nodes outside `subTree(y)`, and the exact re-hung set
  makes the inc-side candidate argument as rigorous as the dec side's.

  **PRECISION (referee round: paper Contract D2 now states this exactly).** The
  "re-hang outside subTree(y)" warning above means outside the **pre-update**
  T_J(y). The containment that holds — and that the paper's Contract D2 now
  asserts, with the rigidity lemma built on it — is: every changed-parent vertex
  of an adopting insertion lies in the **post-repair** T_J'(y) (which the LNF
  layer enumerates directly), and every changed-parent vertex of a tree-edge
  deletion lies in the **pre-deletion** T_J(y) (the reported moved set). Each
  direction uses the subtree the LNF layer can actually enumerate. Verified per
  operation in exhaustive_small (check_d2=True, fixed vertex set, mask 0
  included) and by the scratchpad proof probe (n<=4 full sweep: every DFS repair
  in both directions, zero violations). No exact changed-parent set is needed by
  the proofs; containment plus "parents outside M unchanged" suffices.

**Where the real asymptotic improvement lives.** Not in the info flag: per-op DFS cost
is Ω(|moved subtree|) as long as `dfs_int` is explicit integers that must be
renumbered. The upgrade path is: (1) replace `dfs_int` with an order-maintenance /
Euler-tour-tree representation so a subtree re-hang is an O(log n) splice and
`isAncestor` stays O(1)/O(log n) — a DFS-layer change behind the existing
`do_isAncestor`/interval-comparison abstraction; (2) only then does the LNF layer
become the bottleneck, and the change-summary (`moved` + per-node old parents) plus an
LNF-side body index (`loopbodies[h]`, maintained at every `loopheaders` write — this
is the step that touches all four algorithms, mechanically) makes `reparent` and the
head-scans change-bounded. Summary: flag now = constant factors + Lemma R rigor;
order-maintenance intervals + body index later = the asymptotic program (M5(b)/(c)).


---

## 13. Referee round 2 (irreducible paper) — actions taken (2026-07-12)

- **Dominator verifier (#6, confirmed)**: stub replaced by a real per-op verifier
  (above); wired into `test.py dom verify`.
- **Canonicity denominator (#7, confirmed)**: suite now reports irreducible-bearing
  states; default volume 1,523/3,079 = 49.46% (matches referee's reproduction); large
  volume (100×300) 8,457/15,447 = 54.75%. Paper upgraded to a THEOREM (explicit
  4-vertex counterexample) + measured-rate observation.
- **Exhaustive small-n (#8)**: `scratchpad/exhaustive_small.py` — every reachable-model
  digraph on n≤4 (39,987 graphs), two deletion disciplines, 1,390,060 oracle-checked
  ops, zero discrepancies. PORT TO REPO with the real-CFG replay scripts.
- **Clean ablation (#8)**: `lnf_bench.bench_leaf_removal` now compares the same
  implementation hints-off vs hints-on: 123.3/429.1/1886.8/7942.2 µs vs
  8.5/10.6/11.8/17.5 µs at n=400/1600/6400/25600 (15×/40×/160×/454×).
- **Real CFGs (#8)**: irreducible replay of 80 CFGs (1 with irreducible loops), 1,844
  insertions (939 per-op-checked), toggles 6.3×/7.2× vs recompute; reducible replay in
  progress. Scripts `bench_irr_realcfg.py` / `bench_red_realcfg.py` in scratchpad —
  PORT TO REPO.
- **DFS change-summary honesty (#3)**: paper contract now states D4 as caller-side
  (class + pre-deletion subtree, implemented) and explicitly does NOT assume an
  insertion-side re-hung set; that interface remains the prerequisite for Lemma R's
  insertion half (aligns with §12).
- **Claims reframing (#1)**: papers now present "algorithms + partial theorems +
  exhaustive/randomized validation" with correctness status stated up front; O1–O6 and
  Lemma R presented as precisely stated conjectures.
- **View dependencies (#5)**: reduced-Havlak view's dominator-ancestry input declared;
  dominator-free rlh derivation stated as open; SGL/refined labeled on-demand
  reconstructions.
- Both papers recompile clean; `lnf verify` + `dom verify` green.

---

## 14. Referee round 3 (artifact-backed) and the virtual-root generalization (2026-07-13)

**The reviewer's Critical Blocker 1 was correct and my F2 diagnosis was wrong.** On
`add (2,1); add (1,2)` the DFS backend reparents 2 under 1 correctly; (2,1) becomes a
genuine back edge; the false "irreducible" came from `do_inc_reducible_tarjan_lnf`'s
tree-edge PREcheck, which rejects any unabsorbed back edge into an ancestor. That
shortcut encodes: "an unabsorbed back edge was reclassified from a cross edge by a
re-hang, and the re-hung subtree's old entry PERSISTS as a real edge ⇒ second entry ⇒
irreducible." The persistence assumption holds for connected graphs (verified: the
connected analog that trips it is genuinely irreducible) but fails exactly when the
old parent was the VIRTUAL ROOT, whose edge is not a real edge. The user's design
intent (full virtual-root generality, no reachability restriction) was right.

**Fix implemented** (lnf_red.py, `do_inc_reducible_tarjan_lnf` rewritten):
multi-ancestor tree-edge processing, innermost first, each candidate loop validated by
its actual closure (escape from the header's subtree = irreducible) instead of the
precheck shortcut; tentative bodies recorded in a `newloopheads` OVERLAY (the
machinery the frozen lnf.py's commented-out variant had already sketched) and
committed only after all closures validate — fully atomic, and the read-only probe
mode shares the overlay path. Tree edges additionally run the enclosing-loop
extension of `loopheaders[y]` (the old dispatch sent tree edges with a loop-assigned
target ONLY to the extension branch, missing new inner loops — the shrunken
counterexample `[(12,9),(10,3),(9,4),(3,2),(9,10),(2,4),(7,12),(2,7)] + (4,3)` shows a
re-hang creating an inner loop at 4 whose entry 10→3 is irreducible; the closure at 4
catches it, the extension branch alone did not). The reviewer's missing-visited-guard
finding (Blocker 2) is also incorporated (`w' ∉ loopBody` in the closure), and the
"innermost first, each ancestor in turn" proof language now describes the actual
algorithm.

**Status after fix**: connected suites, full `test.py lnf verify` battery, and
exhaustive n≤4 (1.39M ops) all green — zero regression; former F2 insertion
counterexamples now PASS (model_boundary.py updated: 2 fixed cases asserted, 2
deletion-side boundary cases retained). Non-connected residual failures: 14/15 are
DELETIONS (both red and irr paths) plus one irr insertion case — the incremental
reducible algorithm is now general.

**Remaining open (deletion side)**: (a) `do_dec_reducible_tarjan_lnf` stale loops on
multi-source states (F3 class); (b) jungle-relative reducibility flips: the
decremental DFS's re-attach choices (locateNextTrigger) can leave a maintained jungle
under which the same multi-rooted graph is irreducible even though it was reducible
under the pre-update jungle — this is what breaks the harness's probe-UNDO path
("Removing Edge Condition"). The user's proposed semantics: ban
irreducibility-inducing DELETIONS symmetrically with insertions. Design options for
the general solution: (1) mirror the inc generalization in dec (closure-validated
per-ancestor recomputation with virtual-root awareness); (2) a DFS-layer contract
that re-attach choices are canonical/deterministic (user owns the iterative dfs.py —
natural place); (3) a dec probe (offline or overlay-based) enforcing the ban.
Item (b) also determines the papers' final model statement: reducibility of a
multi-rooted graph is JUNGLE-RELATIVE, so either the jungle is canonicalized or the
ban is stated relative to the maintained jungle.

**hrp apparatus**: user directive — obsolete, to be removed (lnf_audit/hrp_refutation.py,
manifest entries, paper mentions, remaining hrp references in this file are historical).

### 14.1 Session checkpoint (2026-07-13, continued): the road to zero failures

Progress this session, all with the reachable battery + exhaustive n<=4 as a green
regression gate throughout:

- **inc rewrite** (multi-ancestor, closure-validated, `newloopheads` overlay, atomic,
  visited guard): former F2 insertion counterexamples PASS.
- **dec guard fix**: the early return `loopheaders[x] == 0` fired before the
  `x == loopheaders[y]` dispatch case, skipping deletions where x itself heads the
  affected loop — replaced by "x neither belongs to nor heads a loop". Killed the
  first F3 case outright.
- **dec moved-set repair** (`moved=` pre-deletion subTree(y) plumbed through
  bind_dec_dfs_reducible_lnf, _red_seq_add's reject path, _red_seq_rem, and
  dec_havlak_lnf's reducible delegation): re-hung members' stale headers lifted; new
  loops discovered at re-attach ancestors (closure-validated, raising Irreducible for
  jungle-flips per the ban-symmetry semantics). ALL FOUR model-boundary
  counterexamples now PASS end-to-end (model_boundary.py needs its BOUNDARY_CASES
  moved to FIXED on next touch).
- **inc moved-lift** (tree branch step (0)): re-hung members' non-ancestor headers
  lifted in the overlay before any closure reads them (a header 2-cycle was observed
  without it).

**Remaining, with a minimal 3-edge counterexample for next session**:
`[(5,3),(3,5),(1,3)]` — inserting (1,3) reaches INTO a multi-source component and
re-roots its loop: in the new jungle the back edge reverses ((3,5) tree + (5,3) back)
and the header must MIGRATE from 5 to 3. Three precise defects to fix in the inc tree
branch: (a) the enclosing-loop extension reads RAW `loopheaders[y]` instead of the
overlay-lifted value (stale header 5 resurrects); (b) collapse SEEDS are never
ancestor-validated (node 1 was absorbed into the stale loop without any check);
(c) discovery walks only ancestors of x — it must also process potential headers
INSIDE the re-hung subtree T(y) in reverse preorder, since re-rooting can move a
loop's header to a subtree member. Together these constitute the full symmetric
"reparent for the reducible layer". The dec discovery likely needs the same T(y)
member scan. The irr dec path has its own remaining multi-source failure
("Removing Edge 2->7" seed 0) — the Havlak reparent generalization, after red is
closed. Suites to drive: `verify_driver.py lnf_all red 0 ...` and `... irr 0 ...`
until 8/8 PASS, treating probe rejections (both directions) as non-failures per the
design: rejection = the algorithms maintaining the reducibility invariant.

### 14.2 Session result (2026-07-13, continued): ZERO FAILURES ACHIEVED — all four
algorithms fully general (virtual-root / multi-source), both suites 8/8

**The reachable-model boundary no longer exists.** Every suite is green with the
rejection semantics ("an irreducibility-inducing edge op raises inside the reducible
algorithms and is undone bit-for-bit; testers count it as the algorithm AFFIRMING the
reducibility invariant"):

- `verify_driver.py lnf_all red 0 10 60 0..7` — 8/8 PASS (and connected 4/4).
- `verify_driver.py lnf_all irr 0 10 60 0..7` — 8/8 PASS (and connected 4/4).
- shrink_driver fuzz, red+irr, 8 seeds × 100 graphs each — 0 failures.
- wide fuzz n=20, both kinds × both connectivities × 8 seeds — 32/32 PASS.
- **exhaustive n≤4 REWRITTEN: every one of the 65,535 labeled 4-vertex digraphs
  (multi-source included — nothing is skipped anymore), both pipelines, two insertion
  orders, per-op oracle: 261,558 replays, 0 failures** (plus n=2,3 complete).
- model_boundary.py: now a 16-case regression corpus of delta-debugged minimal
  witnesses (each a distinct fixed defect class), all asserted PASS.
- reachable battery (`python test.py lnf verify`) unchanged green throughout.

**The design that closed it — the unified re-hang repair (`_rehang_repair`,
lnf_red.py), shared verbatim by inc (tree-adopting insertion) and dec (tree-edge
deletion re-attachment):**

A DFS re-hang of a region `moved` can reclassify edges so that loops on the moved
vertices' header chains are DESTROYED, SHRUNK, RE-ROOTED, or CREATED. The repair:

0. AFFECTED set = every header on any moved vertex's chain (plus moved vertices that
   are themselves REDUCIBLE headers). CLEAR: overlay-lift every vertex (moved, and —
   when affected is non-empty — globally) whose chain passes through an affected
   header or broken ancestry, to its nearest unaffected valid enclosing header. No
   closure may read stale membership: a member can survive in place while its loop
   dies or shrinks (the [(6,7),(9,8),(8,6),(7,9),(6,4),(4,6),(1,9)] witness: loop
   loses one of several back edges; blanket demote-time re-heading sent the member to
   the wrong loop).
1. RECOMPUTE/DISCOVER innermost-first (reverse preorder over moved ∪ affected): each
   candidate's loop is rebuilt from its CURRENT back edges by the closure-validated
   collapse (seed-validated too: every seed must lie in T(head)). Dissolution
   (no back edges), shrink, and re-rooting all fall out of the same recomputation.
2. Re-attachment-ancestor walk (parents of moved, walking up, innermost first) — for
   inc this is exactly x and its ancestors, for dec the re-attach parents.
3. DEMOTE affected REDUCIBLE headers not re-established by any closure (type/count
   bookkeeping; SELF if a self-loop edge remains).

Everything runs in the shared `newloopheads` overlay with `committed` records and is
atomic: any escaping closure aborts with NO state mutated (probe returns False /
raise ValueError("Irreducible")). The inc tree branch afterwards runs the (ii)
enclosing-loop extension reading `eff(y)` (never raw `loopheaders[y]`).

**The rejection/rollback protocol (lnf_verify.py):** `snapshot_dfs`/`restore_dfs`
capture the exact jungle (tree succ/pred/root_succ + intervals + revint). The
insertion probe (`inc_is_reducible`) applies the real DFS update, asks the LNF layer
read-only, and on rejection restores the EXACT pre-probe jungle; `dec_is_reducible`
(the harness rollback hook) is now a documented no-op. Deletions are symmetric:
`bind_dec_dfs_reducible_lnf` snapshots (tree-edge deletions only — nothing else
restructures the jungle), and a raising repair restores the jungle and re-raises;
harnesses restore the edge and count a rejection. `_red_seq_rem` returns False on
rejection; suite op-counts gained a fourth field [acc-adds, rej-adds, removes,
rej-removes].

**The oracle correction that unblocked verify_driver:** multi-source reducibility is
JUNGLE-RELATIVE, and a fresh from-scratch DFS can produce a structurally different
jungle than the incrementally-maintained one once the candidate edge changes
reachability. `check_is_reducible` therefore now probe-inserts the candidate edge
into the MAINTAINED DFS, evaluates offline Tarjan on that jungle, and restores
(post-rollback calls, distinguished by the edge's absence from succ, validate the
current state directly). Signature changed to take the (dfs_tree, dfs_int,
dfs_revint) triple; all callers updated (verify_driver, shrink_driver, lnf_verify
suites). graph.py's verification_algo_test also got a KeyError guard (removal-phase
edge whose node was deleted) — the removal wrapper in verify_driver restores a
rejected deletion's edge in succ/pred.

**The irr side closed with a two-line change**: dec_havlak_lnf's reducible delegation
(loopcounts[2]==0) now try/excepts the rejection and FALLS THROUGH to the Havlak
machinery — mirroring inc_havlak_lnf's existing pattern — because Havlak HANDLES
irreducibility rather than rejecting it, and the reducible routine raises before any
mutation. The historical "irr dec multi-source" failures (incl. "Removing Edge 2->7")
were dominated by the delegated reducible dec's defects, now fixed; the Havlak
reparent path passes all current suites. hrp apparatus deleted per user directive
(lnf_audit/hrp_refutation.py, lnf_hrp_inc.py, lnf_hrp_dec.py; manifest/runner/README
entries removed; §12/§14 hrp references in this file are historical record).

**Known costs to reflect in the papers' complexity sections**: the repair's global
clear scan is O(n) when `affected` is non-empty (only on jungle-restructuring ops
whose moved chains touch loops); the probe's snapshot is O(n) per probed insertion
and per tree-edge deletion; candidate recomputation is bounded by the affected
bodies' sizes. Sharper output-sensitive bounds (member lists, dirty-set clearing)
are future work — state honestly.

**bench_red_realcfg.py** fixed (node ids remapped BEFORE `_red_seq_state`, so node 0
never collides with the virtual root) and generalized: no reachability-deferral —
edges replay in corpus order through multi-source states with a maintained-jungle
per-op oracle (`_jungle_check`).

### 14.3 Post-zero-failures consolidation (2026-07-13): refactor, CFG-class exhaustive suite, backend-binding analysis

**Refactor of `lnf_red.py` (behavior-identical, verified digit-for-digit).** The
deletion-side moved-block duplicated the insertion side's overlay machinery
verbatim (`eff`/`flh_new`/`collapse_new` + inline commit). Extracted:

- `_make_overlay(pred, dfs_tree, dfs_int, loopheaders)` -> `(newloopheads,
  committed, eff, find_loop_head, collapse)` — the tentative overlay shared by
  both directions; collapse seed-validates and returns None on escape.
- `_commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)`
  — the single commit point (lift records, bodies, promotions, demotions).
- `_rehang_repair(moved, overlay, ...)` now takes the overlay as one tuple.
- `do_inc_reducible_tarjan_lnf` funnels every rejection through one local
  `reject()` (probe False / raise) and every acceptance through one `accept()`
  (probe True / `_commit_overlay`); trivial accepts are `return accept()` with
  an empty overlay (a no-op commit — identical semantics to the old fall-offs).
  Exactly ONE raise site remains in inc and one in dec.
- dec's non-tree dispatch (back-edge/back-cross shrink machinery) is NOT
  duplication — it is the decremental algorithm proper — and stays as-is.

Verification after refactor: ordered/interleaved suites digit-identical
(18634/1366/18634, 10984/2986/10604), 16-case corpus PASS, exhaustive n<=4
(44/1950/261558 replays) 0 failures.

**Why the decremental side was "easy": the backend symmetry.** Only two update
kinds restructure the jungle — insertion adopted as a tree edge (re-hangs T(y)
on the new jungle) and tree-edge deletion (re-hangs a subset of pre-deletion
T(y)). These are mirror images, and `_rehang_repair` consumes only the moved
set, so one repair serves both. This is a property OF THE BACKEND'S contract
(D1–D3), not luck; papers now state it.

**Backend-binding analysis added to both papers.** A digraph admits many valid
DFS jungles, so the maintained object is a function of update history + repair
policy. Correctness is backend-generic (all theorems relative to the
maintained jungle; any backend satisfying the contract substitutes without
touching a proof). Behavior is backend-specific exactly on: multi-source
states (both pipelines: component-root choice), and — for the Havlak pipeline
only — reachable states containing irreducible loops (Havlak forest is
DFS-dependent; canonicity section quantifies 54.8%). On reachable REDUCIBLE
states everything is graph-level and backend-independent (Hecht–Ullman;
unique LNF). Red paper: new paragraph after Contract D1–D3 + pointer in §2.2.
Irr paper: paragraph at end of the multi-source model subsection.

**Exhaustive CFG-class suite (`lnf_audit/exhaustive_noniso.py`).** Uses
`graph_enum.py` (repo root; the OEIS enumeration project) to replay EVERY
CFG isomorphism class (distinguished entry = replay root 1; self-loops
included) through both pipelines, two orders, per-op oracle — lifting the
exhaustive horizon from all labeled digraphs at n<=4 to all CFG classes at
n=5: 8 / 136 / 6,752 / 1,014,416 loopy classes (n=2..5; 32,404 simple at
n=5; enumeration ~150 s). Each class also classified by an independent
textbook T1/T2 oracle (`t1t2_reducible`), cross-validated against
`do_tarjan_is_reducible` on all 38,912 entry-connected labeled digraphs at
n=4 (`validate_t1t2`). Reducibility axis: 8/8, 116/136, 3,896/6,752 at
n=2..4 (n=5 from the long run). Runners: default = loopy n<=4 + simple n=5;
`--big` = full loopy n=5 (~1.5 h). Both manifests now package
`graph_enum.py` + `exhaustive_noniso.py`.

**Papers.** Irr paper gains a full section "Exhaustive Validation by CFG
Enumeration" (two families entry-pointed vs structural single-source +
loop-encoding bijection to A351052; exit dual with the virtual-exit paired-
edge caveat; labeled recurrence + Robinson cycle-index formulas incl. the two
new pointed identities; table of the six OEIS-submitted sequences; vertex-
augmentation generation; reducibility axis; n=5 Table-1 row), a contributions
bullet, abstract/conclusion updates. Red paper consumes + cites (companion):
experiments paragraph "Exhaustive CFG classes to n=5 via isomorph-free
enumeration" + contributions-bullet update. New bib entries: HechtUllman1974,
Robinson1995, OEIS (both .bib files). Both compile clean (24 pp / 17 pp,
0 bibtex warnings). Placeholders NONISO5RED / NONISO5REPLAYS in both .tex
files are filled from the n=5 run's final line before rebuild.

**Final n=5 numbers (2026-07-13 run, refactored code).** Full loopy family:
1,014,416 classes, 275,878 reducible (27.2%), 4,057,656 replays oracle-checked
per-op, 0 failures, 4,677 s. Runner-default simple family at n=5: 32,404
classes, 8,773 reducible, 129,614 replays, 0 failures, 130 s. Grand total
across n=2..5 (loopy n<=4 + loopy n=5): 4,085,196 replays — the number quoted
in both papers. Reducible-class counts 2, 8, 116, 3,896, 275,878 (n=1..5,
loopy) are a candidate seventh OEIS sequence (the reducibility axis), not yet
proposed. verify_driver red+irr, both connectivities, seeds 0-1: all PASS on
the refactored code.

### 14.4 The reducible counting theory: equivariant closed forms, elections, paper move (2026-07-13, third wave)

**Paper placement corrected (user decision).** The reducible sequences belong
in the REDUCIBLE paper. New section "Counting and Enumerating Reducible Flow
Graphs" (sec:redenum, before Experiments) in
`reducibleloopnestingforest.tex`: structural identities (2^{n-1} entry-edge
factor; reducibility-preserving loop-encoding bijection), the exact labeled
recurrences (R/S/W + display of the region formula), the equivariant
unlabeled system (orbit-transfer lemma stated as Lemma), election-based
reducibility of general digraphs, and a 20-row sequence table
(tab:redoeis). Abstract + contributions bullet updated; experiments
paragraph now points at sec:redenum. Irr paper's reducibility-axis passage
now defers to the companion (cites morse2026reducible). Compiles clean: red
27 pp, irr 17 pp. NOTE: the `program` package makes `|` active in the red
paper — use `\restriction`/`\vert` in math, never `|`.

**Root-dependence counterexample (user conjecture REFUTED).** Reducibility is
NOT root-free: 0->1, 0->2, 1->2, 2->1, 1->0 (strongly connected, every vertex
reaches all) is reducible rooted at 1 or 2, irreducible at 0 — both T1/T2 and
dominator oracles agree. Hence general digraphs need ELECTIONS: one header
per source SCC + virtual root. Decomposition: reducible w.r.t. election iff
every non-source SCC single-entry + region at its entry
(election-independent) and every source SCC region at its elected header;
elections independent across source SCCs. "some"/"every" = the two canonical
root-free notions; agree on DAGs; (D, election) PAIRS = sum_k D(n,k) EXACT
(drop the A-table from the labeled system; T appended as 4th element of
_reducible_labeled_system's cached seqs). graph_enum: _mask_sccs,
_mask_election_counts, _mask_general_reducible, _mask_election_reducible_vr
(ground truth), is_reducible_general, count_labeled/-nonisomorphic_
reducible_digraphs. Validated: every digraph n<=4 (loopy n<=3), every
election, against the virtual-root oracle; counts some
1,4,60,3008,449440 / every 1,4,54,1916,155840 labeled; 1,3,14,151,4034 /
1,3,13,103,1500 unlabeled; loopy 2,10,94,2176 / 2,10,86,1430 (n=5 loopy from
background job); pairs 1,5,100,6331,1078176,...

**THE EQUIVARIANT SYSTEM (unlabeled closed forms — the group-theory ask).**
For sigma fixing the root, the canonical SCC decomposition of a
sigma-invariant reducible flow graph is sigma-invariant, and the whole
labeled system transfers to BLOCK ORBITS: return map sigma^l|_B is a
header-fixing automorphism; NO intra-orbit cross edges (any such edge closes
a block-level cycle around the orbit); block acyclicity <=> orbit
acyclicity; root-reachability descends to orbits. Tables indexed by
MULTISETS of concrete sigma-cycle lengths (ascending tuples; binomials over
multiplicities choose cycles); kernels 2^{v'k} -> 2^{sum gcd(p,q)} (an
orbit's headers form ONE sigma-cycle of length exactly l); peeling I-E signs
count ORBITS; orbit content = l^{t-1} * f1(gamma) * Wfix(gamma minus a 1)
(f1 = fixed points available as headers; l^{t-1} = relative offsets modulo
simultaneous rotation). Burnside over cycle types of the n-1 non-root
vertices => EXACT unlabeled counts: _eq_B/_eq_D/_eq_A/_eq_dm/_eq_Am/_eq_W/
_eq_S/_eq_R + _reducible_unlabeled(n, kind in S|R|W, loops) in graph_enum.
n=16 in ~17 s cumulative. New terms: unl red CFG(6)=619,404 (n=7: 86,881,207);
unl red loopy CFG(6)=39,218,664; unl red SS(7)=1,375,537; NEW FAMILY unl
pointed regions 1,1,8,142,5155,367456,... Sink variants remain
enumeration-only (co-reachability breaks the decomposition — still open).
VALIDATION LAYERS: identity types reproduce R/S/W (n<=8); EVERY cycle type
n<=5 vs brute sigma-invariant enumeration (S/R/W; in-verify n<=4 via
_eq_brute_fix); Burnside sums reproduce all enumeration terms incl. SS(6)=
19,794 and loopy CFG(6)=275,878; bijection identity emerges unprompted.
DEBUGGING NOTE: partitions yield descending tuples, multiset code ascending —
all _eq_* normalize on entry (the one bug found: Afix's proper-subset test).

**OEIS: 26 proposals now** (18 + 8 new: unlabeled_reducible_strong,
labeled_reducible_elections, labeled/unlabeled some/every, unlabeled loopy
some/every). All 8 new vectors + the formula-extended prefixes searched
ABSENT via the JSON API. Three previously enumeration-only unlabeled
families upgraded to exact (nterms 13, bterms 20). verify_graph_enum: 61
checks green (equivariant identity/brute/regression/bijection + election
oracle/pairs/regressions added). Prototype with full derivation notes:
scratchpad red_unlabeled.py (mirror of graph_enum _eq_*).

**Exhaustive labeled reducible SS suite** (`lnf_audit/exhaustive_labeled_red.py`,
in red manifest + runner; n=4,5 default, 6 with --big): every labeled
reducible single-source digraph through both pipelines, 2 orders, per-op
oracle; count asserted == S(n) from the recurrence. n=4: 178 graphs/698
replays; n=5: 12,717/50,828, 0 failures. n=6 (S(6)=2,274,106, ~9.1M
replays) launched detached 2026-07-13 (scratchpad labred6.log).

### 14.5 Sink variants solved exactly; OEIS references (2026-07-13, fourth wave)

**All six exit/sink families now EXACT** (user pushed: "13 remaining no
closed form — keep applying group theory"). Key insight: co-reachability is
a SECOND, MIRRORED exact-subset inclusion-exclusion over the same assembly
tables — the set of blocks reaching the exit receives no cross edges from
the rest (an edge into a co-reaching header would extend co-reachability),
so it factors off self-contained, and the rest is root-reachable from the
combined vertex pool = the A-table's existing capacity parameter.
- Labeled: G2 (structural sink: t = out-free trivial block, to-t edge
  factors 2^v) and G3 (pointed exit inside a middle block, forced into the
  co-reaching part, comb(v-1,u-1)) tables inside _reducible_labeled_system;
  seqs now (R,S,W,T,R2,S2). R2 = 1,2,22,1038,142116,49149610,... S2 =
  1,1,2,30,1628,239946,86484212,... — ALL known brute terms reproduced
  first run (S2(6)=239,946 was the quarter-hour enumeration).
- Equivariant: _eq_G2/_eq_G3/_eq_S2/_eq_R2; Burnside over types of n-2
  (entry+exit fixed); kinds "R2"/"S2" in _reducible_unlabeled; loopy extra
  = 2 for R2 (entry+exit loopable), 0 for S2. All four unlabeled sink
  families reproduce every known term incl. n=6 values 10,310 (the A102599
  discriminator) and 162,390. New: unl CFG+exit(6)=2,072,900; loopy
  131,858,136; SS+sink(7)=734,912; loopy(7)=23,285,692.
- verify_graph_enum: sink checks added (per-type brute S2/R2 via extended
  _eq_brute_fix with exit=n-1; labeled formula=enumeration n<=4; 22-term
  regression). 63 checks green.
- REMAINING no-closed-form: ONLY the 6 election some/every graph counts;
  the assembly layer is solved (marked-source identity: weight per source
  block = V_mode(m) - c(m)); the missing piece is V_mode(m) = # strong
  digraphs with >=1 / all valid headers (no recurrence known; valid-header
  sets have no evident characterization — the 3-vertex counterexample has
  exactly 2 of 3 valid).
- OEIS proposals: 6 sink entries upgraded to exact (nterms 13, bterms
  20/30); REFERENCES added to all 26 via _proposal_refs (Hecht-Ullman 1972
  + 1974 + Tarjan 1974 for reducible; Robinson '95 where his algebra is
  used = all exact recurrences + general families; Harary-Palmer for
  unlabeled; Aho-Lam-Sethi-Ullman for general CFG families; arXiv link on
  reducible/election families). 102 REFERENCE + 20 LINK lines emitted.
- Red paper: sink rows exact in tab:redoeis (+ new 6th terms), sink
  derivation paragraph in subsec:redrec, equivariant subsection notes the
  entry+exit transfer; 28 pp clean.

### 14.6 The some/every kernel isolated; experimental framing (2026-07-13)

User asked to solve the remaining open problem (V(m)) or frame as
experimental. Result: PARTIALLY solved, precisely isolated, framed.
- MARKED-SOURCE IDENTITY (proved, telescoping product): weight each
  in-edge-free (marked) block of size m by V_mode(m) - m*W(m); sum over
  marked subsets = product of mode indicators over source blocks =>
  some/every counts are EXACT given V_mode(m) = # strong digraphs with
  >=1 / all valid headers.  Assembly layer fully solved; V is the kernel.
- V data (new sequences, OEIS-ABSENT): V_some = 1,1,17,1162,218969;
  V_all = 1,1,11,262,9789 (m<=5; m=6 needs 2^30 — out of Python reach).
  Distribution of #valid: {0:1,2:6,3:11} m=3; {0:444,2:492,3:408,4:262}
  m=4; {0:346111,2:105820,3:74160,4:29200,5:9789} m=5.  Pair sums
  reproduce m*W(m) exactly (45/3256/599865).
- SINK-HOP LEMMA (sound; machine-verified on all 220,133
  reducible-somewhere strong digraphs m<=5, zero violations): the header
  of every SINK block of the core decomposition at a valid h is itself
  valid => #valid is NEVER exactly 1 (the distribution confirms: no 1s).
  NOT complete: closure can be a proper subset (first at m=3:
  3-cycle + reverse chord has all 3 valid, closure only 2); Hecht-Ullman
  forbidden-subgraph criterion suggests no local characterization.
- graph_enum: count_labeled_strong_valid_headers(n, "some"/"every")
  (enumeration n<=5, full docstring records the theory); 2 new
  EXPERIMENTAL proposals (labeled_strong_some/all_valid_header[s]) => 28
  total, 8 experimental (6 election + 2 kernel) — print_oeis_proposals
  emits a STATUS experimental line (user will not submit those).
  verify: V regressions + pair-sum identity + never-exactly-one (n<=4);
  65 checks green.  Red paper subsec:elections: reduction + hop lemma +
  experimental framing paragraph (28 pp clean).
- Hypotheses tested & falsified along the way: "valid ⟺ on every cycle";
  "valid = headers of blocks with back edges"; hop-closure completeness.
  scratchpad: valid_headers.py (distributions), hop_test.py (lemma test).

### 14.6b V(m) attack record: three falsifications (2026-07-13)

User pushed to solve V(m) "once and for all". Systematic attack, all
candidate local characterizations of the valid-header set FALSIFIED by
machine search (keep this list — do not re-derive):
1. Top-level sink-hop closure: SOUND (220,133 graphs, m<=5) but INCOMPLETE
   (misses valid vertices; first gap m=3, 3-cycle + reverse chord).
2. Dominator-union rule (valid = union of Dom_h(sink vertices)): UNSOUND.
   Counterexample (code-verified): 0->1, 1<->3, 1->2, 2->1, 2->3, 3->0 —
   vertex 2 dominates sink vertex 2 yet is invalid (its out-edges 2->1,
   2->3 double-enter the cycle {1,3} of D-2 = the Hecht-Ullman (*) pattern
   rooted at 2).
3. Recursive sink-descent closure (descend into internal region sinks at
   every level): UNSOUND AND incomplete. Killer example: counterexample
   graph + edge 0->2 — validity of an internal sink flips based on an edge
   OUTSIDE its region, so NO decomposition-local rule can decide validity;
   the condition is the global per-vertex (*) forbidden pattern.
CONCLUSION: V(m) (hence the 6 election some/every families; the 4
unlabeled ones additionally need equivariant V) stays open and framed
experimental per user decision. Positive results standing: sink-hop
soundness (#valid never exactly 1), marked-source reduction (assembly
layer exact given V), V_some/V_all as new sequences (m<=5; m=6 needs
2^30 — beyond Python). jOEIS cannot help directly: it implements
sequences already IN the OEIS, and all of these are absent.

### 14.6c One more crack at V(m): new structure + OEIS leads (2026-07-13)

User requested one final creative attempt. NEW RESULTS (all machine-verified
m<=5):
- ALL-VALID EDGE BOUND: strong all-valid digraphs satisfy m <= |E| <=
  2(m-1) (tree density! max attained by doubled trees). Makes m=6
  enumeration FEASIBLE (sparse combos ~107M instead of 2^30) — job
  launched (allvalid6.py) scanning k=6..11 edges (k=11 must be 0).
- REVERSAL CLOSURE: the all-valid family is closed under edge reversal
  (rooted validity is not).
- Root-free characterization (via Hecht-Ullman forbidden subgraph):
  all-valid <=> no vertex has two internally disjoint paths to a cycle
  avoiding it <=> every vertex funnels through a single gate into every
  avoided cycle (Menger).
- UEE SUBFAMILY: "unique entry EDGE at every rooting" implies all-valid
  (sound, zero exceptions m<=5; proper subfamily): UEE = 1, 1, 5, 46, 629
  labeled. OEIS PREFIX HITS: A052873 (egf A = exp(xA/(1-xA)) — a
  forest-of-chains structure, exactly what UEE decomposition suggests) and
  A392997 (series reversion egf), diverging at the next term (11496 vs
  11516): UEE(6) discriminates — computed by the running job.
- Unlabeled all-valid = 1, 1, 3, 15, 96: OEIS prefix hit A109283 (column
  of a matrix-cube triangle, no combinatorial interpretation), predicts
  735 at m=6 — same job discriminates.
- N_j joint counts (valid at j designated vertices), derived from the
  valid-count distribution: N_2 = 1, 13, 548, 60139; N_3 = 11, 364, 28885
  — both OEIS-ABSENT. V_some = sum_j (-1)^{j+1} C(m,j) N_j; V_all = N_m.
If UEE(6) matches A052873: pursue bijection (UEE graph minus a vertex =
forest of chains of UEE pieces?) -> closed-form subfamily + OEIS comment
contribution. All-valid/V_all remain the target above UEE.

### 14.7 UEE closed form CONFIRMED; n=6 exhaustive run complete (2026-07-14)

**UEE THEOREM (six-term confirmation): labeled unique-entry-edge strong
digraphs = A052873 shifted by one** (1, 1, 5, 46, 629, 11496 at m=1..6;
egf A = exp(xA/(1-xA)); explicit closed form in
count_labeled_strong_uee = sum_k n^{k-1}(n-1)!/k! C(n-2,k-1)). m=6 value
by edge-bounded exhaustive enumeration; structure reading: set of chains
of regions, each hanging by a single edge, regions recursing — matches
the UEE decomposition. OEIS COMMENT-CONTRIBUTION CANDIDATE for A052873.
- Edge bound |E| <= 2(m-1) VERIFIED THROUGH m=6 (k=11 scan = 0);
  V_all(6) = 500,916 labeled; unlabeled all-valid = 1,1,3,15,96,812
  (A109283 prefix coincidence RESOLVED: 812 != 735). Unlabeled UEE =
  1,1,2,4,9,26 (A002773 prefix collision UNRESOLVED — m=7 out of reach).
- graph_enum: _mask_uee, count_labeled_strong_uee (closed form),
  count_nonisomorphic_strong_uee; 2 more experimental proposals
  (unlabeled_strong_all_valid, unlabeled_strong_uee) => 30 total, 10
  experimental; verify: UEE formula/implication/edge-bound checks; 66
  checks green. Red paper: all-valid structure + UEE closed form in
  subsec:elections.

**n=6 exhaustive labeled reducible SS run COMPLETE (2026-07-14): all
S(6) = 2,274,106 graphs, 9,096,316 replays oracle-checked per-op, 0
failures, 8,769 s; driver asserted enumerated count == recurrence.**
Red paper experiments: new paragraph "Exhaustive labeled reducible
single-source suite to n=6" (counting theory reconciled end-to-end with
the dynamic algorithms). Both artifacts rebuilt (dirty-tree warning
expected; git packaging still deferred). b-files: 30 files in oeis/.

### 14.8 One-back-edge lemma; OEIS contribution suggestions (2026-07-14)

Final crack round: NEW LEMMA (machine-verified, all all-valid strong
digraphs m<=5): at every rooting h, every block of D-h sends AT MOST ONE
back edge to h (entry-edge counts unbounded: max = m-1). Wired into
verify (one-back-edge-per-block check) + red paper elections passage +
the V_all proposal comments. Combined constraint set for all-valid now:
edge bound 2(m-1), reversal closure, one back per block, all blocks
recursively all-valid, UEE stratum closed-form; the identified hard core
is the FLAT case (all blocks trivial at some rooting: D-h acyclic), where
the recursion does not ground and the (*)-condition lives among the DAG +
back-edge choices — the concrete open kernel for any future attempt.
OEIS COMMENT-CONTRIBUTION SUGGESTIONS block added above OEIS_PROPOSALS in
graph_enum.py: (1) A052873 <- labeled UEE interpretation (n+1 nodes,
six-term verification); (2) A351052 <- CFG/loop-encoding interpretation;
(3) documented non-contributions: A102599, A109283, A002773 prefix
coincidences with the discriminating values. verify 66+ checks green;
red paper 28 pp; red artifact rebuilt.

### 14.9 THE FLAT CORE CRACKED STRUCTURALLY: cone-focus theorem (2026-07-14)

User pushed once more on the flat core. MAJOR RESULT — the local
characterization that the falsifications proved impossible for general
strong digraphs EXISTS for flat instances:
- CONE-FOCUS THEOREM (verified on ALL 438,776 (flat root, x) cases m<=5,
  ZERO mismatches): for D strong with flat root h (D-h acyclic) and any
  x != h: D-x has exactly ONE possibly-nontrivial SCC = the h-core S_x
  (all cycles pass h), its entry sources are exactly the dominance cone
  K_x = dominator-tree subtree of x, and: x valid <=> all K_x -> S_x
  edges target a single vertex e_x AND S_x is reducible at e_x
  (recursion stays flat: S_x - h is acyclic).
- FULLY-FLAT THEOREM: all-valid + flat at EVERY root <=> directed
  Hamiltonian cycle ((m-1)! of them; any chord makes a shorter cycle
  avoiding some vertex).
- s-t DAG REFORMULATION: splitting h into source s (out-edges) and sink t
  (back edges) turns flat rooted instances into single-source single-sink
  DAGs; all-validity = every dominator subtree's escaping edges focus on
  one through-part vertex + recursion — a series-parallel-flavored,
  well-posed DAG counting problem.
- New flat sequences (OEIS-absent): all-valid graphs with >=1 flat root
  1, 11, 214, 5829 (m=2..5); (all-valid, flat root) pairs 2, 21, 388,
  10285; flat-rooted strong graphs 1, 17, 838, 97469.
- Case analysis of the rooted decomposition (proved by hand, backing the
  compositional program): x=root and cycle-in-other-block configs are
  AUTOMATICALLY safe; only same-block detour configs (Case B: a per-block
  predicate on (B, g, exit vertex)) and assembly-level configs (Case D =
  the flat core) constrain.
REMAINING for V_all: turn cone-focus into a counting recurrence over s-t
DAGs (dominator-subtree focus discipline), then compose with the Case-B
interface-labeled regions. Scratchpad: flatcore.py, conefocus.py.

### 14.10 THE FLAT CORE COUNTED EXACTLY (2026-07-14)

The final step landed. Chain of results, each machine-verified:
1. FLAT MASTER THEOREM (10,285 pairs m<=5, both directions, zero
   exceptions): a flat-rooted strong digraph is everywhere-reducible IFF
   for every x != h the edges from the dominance cone K_x into the h-core
   S_x target at most one vertex.  The recursive reducibility clause of
   the cone-focus theorem is SUBSUMED — focus everywhere == all-valid.
2. GRAMMAR (derived from domination theory, confirmed against the mined
   dominator-forest shape data 42/36/19 at n=3): dominator forest of
   cones; one focus target per cone (UP or a sibling root; cross-cone
   edges only hit cone roots; one deep edge serves all nested cones =>
   foci tie along chains); sibling focus graph acyclic; each cone entered
   directly by the parent root or by >= 2 sibling foci (domination
   consistency); all cones reachable via direct + focus edges; root's
   own external-edge bit; every cone >= 1 external source.
3. EXACT RECURRENCE (graph_enum.count_flat_all_valid):
   F(n) = sum_j B(n,j)*W_top(j); B = anchored set-partition convolution
   with block content k*g(k); W_top(j) = # (acyclic foci, valid direct
   set) assemblies = 1, 3, 19, 177, 2211, 34663, 655075 (brute j^j —
   refined DP for j >= 8 is future work); IDENTITIES: W_in = 2*W_top
   (acyclicity forces >= 1 UP cone) => g(k) = 2*F(k-1): the whole flat
   core is ONE self-referential sequence.
   F = 1, 7, 97, 2057, 59081, 2146195, 94400349.
4. VALIDATION: F(1..4) = exhaustive classification (1, 7, 97, 2057);
   F(5) = 59,081 PREDICTED by the recurrence and CONFIRMED independently
   by edge-bounded enumeration of all 354,486 rooted pairs at m=6
   (pairs/6, remainder 0).  Both F and W_top OEIS-ABSENT.
5. graph_enum: count_flat_all_valid + _flat_assembly; verify: pairs =
   m*F(m-1) vs exhaustive (67 checks green); 31st OEIS proposal
   flat_everywhere_reducible (EXACT, submission-grade, 7 terms + b-file);
   red paper elections passage extended (28 pp clean); artifact rebuilt.
REMAINING for full V_all: compose the flat assembly with nontrivial
blocks (Case-B interface-labeled regions + the entry-multiplicity
structure across strata) — the machinery (equivariant-style content
plumbing) exists; the flat core was the unsolved kernel and is now
closed-form.  V_some additionally needs the some-mode analog.
Scratchpad: flatgrammar.py (shape mining), flatcount.py (recurrence),
flat6.py (F(5) confirmation), conefocus.py (theorem).

### 14.11 SEM: LOCAL CERTIFICATE FOR GENERAL ALL-VALIDITY (2026-07-14)

The flat characterization generalizes OFF flat instances to a complete,
decomposition-free local certificate for the everywhere-valid property.
Each result machine-verified:
1. SEM THEOREM (all 565,080 strong digraphs m<=5, zero exceptions):
   D reducible from EVERY root <=> for every vertex x, every SCC of D-x
   has <= 1 entry target (a vertex receiving an edge from outside that
   SCC, x's out-edges counted). Derivation: the per-root cone-focus
   dominance cones K_x^h, swept over all roots h, are exactly the
   non-reaching sets of the SCCs of D-x, and every edge entering an SCC
   leaves such a set -> the per-root focus discipline collapses to this
   single-deletion statement. Subsumes the Flat Master Theorem (flat =
   the special case D-h acyclic). This is the "impossible" local rule the
   three falsifications (sink-hop / dominator-union / sink-descent) were
   circling -- possible ONLY because the universal 'every root' quantifier
   is what a single-deletion certificate can encode.
2. V_some NEGATIVE: the existential 'some root' notion admits NO
   non-recursive local certificate (top-level single-entry-somewhere is
   necessary but not sufficient: 192 mismatches m=4, 190,830 m=5).
3. RET COMPOSITION (both directions, all strong digraphs m<=5, zero
   exceptions): at any reducible root h, contract blocks (SCCs of D-h) to
   vertices -> the contraction is flat-rooted-at-h and everywhere-valid;
   augment each block B with ONE return vertex r (header <- r; r <- every
   B-vertex emitting an external edge). Then D everywhere-valid <=>
   contraction everywhere-valid AND every augmented block everywhere-valid.
   The earlier Model-B (one w_tau per external target) FAILED; the single
   return vertex is the correct boundary. Block admissibility is MONOTONE
   (downward-closed) in the exit set -> the full V_all composition is a
   well-posed colored substitution (flat skeleton x return-augmented
   blocks), the remaining step to closed-form V_all.
4. W_top CLOSED FORM (replaces j^j brute; matches brute j<=7): the
   assembly focus map is an acyclic function = a rooted forest on j nodes,
   and the direct-sets T are FORCED (leaves + indeg-1 in T; indeg>=2 free,
   factor 2). So W_top(j) = sum over rooted forests of 2^{#nodes >=2
   children} = j! [x^j] exp T(x), T(x)=x(2e^T-1-T). W extends to
   1,3,19,177,2211,34663,655075,14501217,368173639,10548797631,...;
   F EXTENDS to n=12: 1,7,97,2057,59081,2146195,94400349,4878534673,
   289774878445,19453825021811,1456773879858881,120392221385600521.
5. UEE = A052873 UPGRADED from 6-term coincidence to a FORMULA IDENTITY:
   our closed form = A052873's egf exp(xA/(1-xA)) to order 22 (verified in
   verify_graph_enum to order 14). OEIS-comment note strengthened.
graph_enum: _mask_all_valid_local (SEM), _wtop_table (EGF),
_flat_assembly_brute kept as reference; count_labeled_strong_valid_headers
"every" now uses SEM. verify: SEM==every-root + RET composition (all strong
m<=nmax), W_top EGF==brute (j<=6), UEE=A052873 identity (order 14). Paper
29 pp (SEM theorem + RET composition + W EGF + F to 7 terms + UEE order-22
identity in subsec:elections). flat proposal nterms 10 / bterms 12.
REMAINING: the colored substitution for full closed-form V_all (blocks'
exit-set-indexed contributions Q(k,exits), downward-closed); V_some has no
local shortcut (recursive only). Scratchpad: genmaster.py, sem.py,
compose2.py (RET), gadget.py (monotone), wdp.py (W EGF), uee_id.py, some.py.

### 14.12 SESE COLLAPSE: V_all = Flat(C) + GROUP-THEORETIC V_some (2026-07-14)

The colored substitution of 14.11 COLLAPSED. The exit-set family per block is
not merely downward-closed -- its Mobius coefficients a_z vanish for z>=2
(machine-verified k<=5; the block-transfer BT_k(o) is CONSTANT in the
out-degree o). Structural reason: the return vertex r would get two entry
targets if two block-vertices emitted external edges, so SEM forces a SINGLE
exit vertex. Hence every block is SINGLE-ENTRY-SINGLE-EXIT (SESE): all
external in-edges hit the header g, all external out-edges leave one vertex e.
The out-degree marking then dissolves (exactly one real edge per condensation
edge), and V_all becomes a plain species composition:

  sum_m V_all(m) x^{m-1}/(m-1)!  =  Flat( C(x) ),
  Flat(y)=sum_b F_flat(b) y^b/b! (F_flat=count_flat_all_valid, F_flat(0)=1),
  C(x)=sum_k C_k x^k/k!,   C_k = # SESE all-valid blocks (B,g,e).

Machine-verified to reproduce V_all=1,1,11,262,9789,500916 (m<=6), matching
the SEM enumeration exactly (`count_all_valid_flat_composition` in graph_enum,
verify check "V_all = Flat(C) species composition == SEM enumeration"), and
with C_6=8667936 it EXTENDS to V_all(7)=32615491 (the composition is affine in
C_6 with unit slope: 32615491-8667936 = 23947555 = C_6-free part, an
independent confirmation). V_all = 1,1,11,262,9789,500916,32615491.
C = 1,4,81,2800,137025,8667936 (`_sese_block_count`, edge-bounded,
|E(B)|<=2(k-1), practical to k=6: k=5 ~13s, k=6 ~46min; C_5,C_6 seeded in the
cache, k<=4 still enumerated for verify; C_5,C_6 also confirmed by back-solving
m=6,7).
C itself is self-referential: C(x) = x*Phi(C(x)) with Phi the EGF of the
flat-with-one-return-node counts FRE = 1,2,19,310,7297,225666 (a flat all-valid
skeleton plus a return node r with outdeg 1 to root, indeg 1, A-r strong;
`flat_return_counts`, extracted from C, the 6th term 225666 coming from C_6).
So V_all reduces ENTIRELY to flat-world enumeration through FRE.

FRE CLOSED -- THE RETURN-ATTACHMENT THEOREM (2026-07-14, later the same day):
FRE_b counts flat all-valid instances on b atoms plus a return node r (indeg
exactly 1 -- from the flat root h or from an atom u -- sole out-edge r->h,
D-r strong; intrinsic enumeration reproduces 1,2,19,310,7297,225666
exhaustively for b<=5, `fre_intrinsic.py`; at b=5: caseT=59081=cfav(5),
caseA=166585, T+A=intrinsic=225666 exactly). Splitting on r's parent: (T) r under h is ALWAYS
admissible and contributes exactly cfav(b) (r joins every h-core entry-free);
(A) r under atom u is admissible IFF every cone on u's dominator chain (top
cone root down to u itself) has focus UP -- the r->h edge exits each chain
cone, forcing its focus to h, and the SEM sweep shows no other condition
(equivalence with attachability machine-verified on ALL (structure,u) pairs
b<=4, e.g. 2057*4 at b=4; deleting r always lands back in a cfav structure --
P4, zero violations). Threading the marking through the closed W_top
machinery (T=yB(T), B(t)=2e^t-1-t, assemblies e^T, marked UP cone = marked
forest root = B(T)e^T, rooted-cone EGF G=x(2F-1), chain = terminal rooted
cone G or continue with factor 2xP) collapses to the closed system

  tau = x(2e^tau - 1)(2e^tau - 1 - tau),   F = e^tau  (= cfav EGF),
  Phi = F + tau*F*(2F-1)/(2F-1 - 2*tau*F)  (= FRE EGF),

validated with ZERO free parameters: F reproduces cfav=1,1,7,97,2057,59081,
2146195; the marked part reproduces FRE_b-cfav(b)=0,1,12,213,5240,166585; Phi
reproduces ALL SIX extracted FRE terms including 225666 (equivalent to the
independently enumerated 46-min C_6=8667936). Hence C=x*Phi(C) and V_all =
Flat(C) are CLOSED TO ALL ORDERS: FRE_6..=8667295, 398284314, 21325203553...;
C_7=672150829, C_8=61709208800...; V_all(8)=2580756032, V_all(9)=240495307065,
V_all(10)=25800274705420... (`flat_return_closed`, `sese_block_counts_closed`,
`count_all_valid_flat_composition` now all-orders; verify guards: closed FRE
== block extraction, closed C_k == enumeration k<=6, V_all(7..9), intrinsic
b=2 anchor; exhaustive premise runs b<=4 full + b=5 count in fre_intrinsic.py,
fre_closed.py). OEIS proposals updated: labeled_strong_all_valid_headers no
longer experimental (full 260-char DATA), NEW proposals sese_all_valid_blocks
and flat_plus_one_return.

V_SOME, GROUP-THEORETIC FRAME (`valid_header_distribution`): the direct
existential has no local certificate (14.11), but the S_m-action on
root-subsets gives a clean inclusion-exclusion. Let N_j(m) = #strong digraphs
with EXACTLY j valid headers, and R_s(m) = #strong digraphs reducible from a
FIXED s-subset of roots = (1/C(m,s)) sum_j C(j,s) N_j. Then
  * N_1 = 0 ALWAYS (never exactly one valid header -- the sink-hop lemma is
    now a hard fact of the distribution; verified m<=5),
  * V_all(m) = N_m = R_m,  R_1 = the closed-form 'regions' count,
  * V_some(m) = sum_{j>=1} N_j = sum_{s>=1} (-1)^{s+1} C(m,s) R_s(m),
    anchored by the two SOLVED endpoints R_1 (regions, closed) and R_m
    (=V_all=Flat(C)). N_j data: m=3 [1,0,6,11]; m=4 [444,0,492,408,262];
    m=5 [346111,0,105820,74160,29200,9789]. R_s: m=5 [119973,60139,28885,
    15629,9789]. Verified in verify_graph_enum (N_1=0, V_all=N_m,
    V_some inclusion-exclusion, n<=nmax); `reducible_from_fixed_root_set`.

  MOMENT-ANCHOR RESULT (the sharp statement of what is and isn't closed): the
  s-th binomial moment is sum_j C(j,s) N_j = C(m,s) R_s. THREE moments are
  closed to ALL orders -- 0th: sum_j N_j = A003030(m) [all strong digraphs];
  1st: sum_j j N_j = m*W(m) [W = R_1 = region recurrence]; top: N_m = V_all
  [= Flat(C)] -- plus N_1 = 0. For m<=3 these DETERMINE the whole distribution
  (hence V_some) with NO enumeration (m=3: N_3=V_all=11, 2N_2+3N_3=3W(3)=45 =>
  N_2=6, N_0=S-17=1, V_some=17). For m>=4 it is under-determined by EXACTLY
  (m-3) intermediate binomial moments R_s (1<s<m) -- the open kernel.
  Equivalently V_some(m) = A003030(m) - N_0, N_0 = everywhere-irreducible
  strong digraphs = 0,0,1,444,346111 (m<=5). The intermediate R_s admit NO
  local certificate (rs_local.py): "SEM at each fixed root" agrees with true
  pair-reducibility on only 692/1606 strong digraphs at m=4 (single-root SEM
  886/1606) -- SEM is the all-valid (A=V) condition and does not restrict to
  fixed subsets. Structural probes: D[val(D)] strong <=> all-valid (H1=H2),
  but val(D) need NOT induce a strong subgraph; partial-SEM certificates
  (predicate B necessary, reachS sufficient) bracket but do not equal R_s.
  TWO MORE NEGATIVES (2026-07-14, rs_hop.py/rs_mine.py): (1) sink-block-header
  hop closure UNDER-generates val(D) (6/17 failures at m=3 already, 480 at
  m=4) -- iterating "headers of sink blocks are valid" from one valid root
  does not reach all valid roots; (2) h2-validity within the region
  decomposition at valid h1 is NOT a function of h2's nesting-chain features
  (12/15 chain-feature classes MIXED at m=4) -- the exact obstruction is the
  single-entry condition on the rotated SCC S* = {v on a cycle through h1
  avoiding h2}, which depends on avoid-h2 reachability ACROSS SIBLING blocks.
  Contrast: the all-valid marked kernel (FRE) IS chain-determined, which is
  precisely why it closed. A two-root grammar needs transfer states of the
  form "reaches a back-edge source avoiding the chain" -- well-posed, open.

  CORE REDUCTION THEOREM (2026-07-15, rs_core.py/rs_core3.py -- the sharpest
  positive structure on the open R_s, machine-verified): let D be strong with
  valid header h1 and M a marked vertex set (h1 not in M). Collapsing every
  maximal M-free block of the h1-region-decomposition (strong single-entry
  region avoiding all of M) to its entry vertex preserves h1-validity AND the
  validity/invalidity of EVERY marked vertex, both directions (C1: 9768+19536
  checks m=4 full, 141144+553720 checks m=5 strided, ZERO violations for
  |M|=1 and |M|=2). Why it works: an M-free block is strong, so its internal
  avoid-M reachability is FULL -- the sibling-block obstruction lives
  entirely in the skeleton arrangement, never inside clean blocks; exit
  edges may emanate from ANY internal vertex without affecting marked
  validity. FIBER FACTORIZATION (verified EXACTLY, fiber by fiber, on every
  labeled core: 456 cores at m=4 / 33433 at m=5 for s=2, 364/24465 for s=3,
  zero mismatches): grouping R_s instances (roots 0..s-1 all valid; h1=0,
  M={1..s-1}) by labeled core, each fiber = prod over inflatable positions v
  (singleton clean blocks) of sum_a C(free;a) W(1+a) (2^(1+a)-1)^outdeg(v),
  W = region series (count_labeled_reducible_strong), the (2^k-1) lifting
  each core out-edge to a nonempty vertex subset. Hence R_s = sum over
  SELF-CORES of these weights; the open kernel is EXACTLY core enumeration:
  multi-root-valid strong digraphs where every level of the h1-decomposition
  is a flat skeleton of singletons plus the chain blocks -- "flat + one fat
  atom" iterated, the same shape whose s=... all-valid analogue closed as
  C=x*Phi(C). Data: labeled self-cores (fixed roots) s=2: 1,13,434,32122
  (n=2..5) of R_2 = 1,13,548,60139; s=3: 364,23863 (n=4..5) of R_3 =
  364,28885; canonical 2-core classes 1,13,222,5526. Also falsified en
  route: per-root reversal invariance (valid(D) != valid(D^R) on 6 strong
  digraphs at n=3 already -- family-level closure does not descend to
  roots). Permanent: core_collapse / core_inflatable_degrees / core_fiber in
  graph_enum.py + verify guard (m=4: collapse invariance, exact fibers,
  R_2=548 over 456 cores, R_3=364). The self-core grammar called for here
  was found the next day -- see PEEL THEOREM below.

  PEEL THEOREM AND THE SELF-CORE TOWER GRAMMAR (2026-07-15, tower1/2/4/4g.py,
  sc_dp.py -- the grammar that closes R_2 through n=6). Structure first:
  every s=2 self-core is a TOWER of flat levels -- the marked blocks form a
  nesting chain; level j has entry e_j, singletons S_j and (below the
  innermost, which is fat) a portal b_{j+1}; downward edges go exactly one
  level deep (to the portal entry, forced by single-entry), exits from any
  depth may hit any shallower level, and each level's condensed skeleton
  ({e_j} u S_j u {b*}, b* absorbing the whole subtower) is flat and strong.
  Verified exhaustively: all 32122 self-cores at n=5 dissect this way
  (strata: depth 1..4 = 11650 / 9042+6618 / 3348+1164 / 252+48,
  m innermost as entry or single). h1-validity is FREE on towers (flat
  levels are reducible at their entries); the whole content is m-validity.
  FALSIFIED on the way: m-validity is NOT a function of per-exit-edge
  source-class decorations -- every per-edge marginal (trivial / ids /
  m-dominated / avoid-b reach) MIXES valid with invalid at n=5 (258-1785
  mixed groups) because the cone of m spills into shallower levels
  depending on the joint lift. What IS true is sharper:

  PEEL THEOREM (machine-verified on EVERY strong 0-valid digraph with the
  probe in a fat top-level block, n<=5: 81,528 instances, zero exceptions --
  NO self-core hypothesis): x valid in D  <=>  (C1) D with x's block B
  collapsed to one vertex is reducible AT THE COLLAPSED VERTEX, and (C2) the
  return-augmented block B^r (r fresh, u->r for every u with an exit,
  r->entry(B)) is reducible at x. B^r is again strong, entry-valid, with r a
  clean singleton -- the theorem ITERATES down x's nesting chain, bottoming
  out in flat graphs. Consequence: the subtower's exits matter only through
  (i) WHICH level vertices receive one (C1 side: target sets T_j = out(b*))
  and (ii) WHICH subtower vertices emit one (C2 side: per-vertex minimum
  exit level f(u), the r in-edges) -- the bipartite fine structure between
  the two sides cancels, exactly resolving the marginal falsification.
  Exit-pattern count per level for fixed decorations:
  L(t,a,b) = sum_v (-1)^(t-v) C(t,v) 2^(va) (2^v-1)^b (t=|T_j|, a=#deeper
  f<j, b=#f=j), with coverage inclusion-exclusion; g-bit [exists deeper
  f<j] feeds b*->r edges in the mid-level flat conditions. GRAMMAR = per-
  level alphabet tables of flat strong skeletons (A: level 0 reducible at
  b*; M: mid level + lit set + g; FS/Is: innermost, m=entry automatic /
  m-in-S tested; FL: depth-1 flat stratum) composed over compositions of n
  with label multinomials and f-histograms. Reproduces SC = 1, 13, 434,
  32122 EXACTLY, stratum by stratum (13 strata), and yields
  SC(6) = 5306624 (FL[6] = 1901303 flat two-rooted graphs, 88s; the one
  gotcha found by strata validation: the innermost block must be FAT --
  t_k >= 2 -- else depth-k 'm=entry' towers double-count depth-(k-1)
  'm=single' ones). R_2 CLOSES through n=6 by the CORE REDUCTION fibers:
  R_2(n) = sum_c C(n-2,c-2) sum_{cores size c} fiber(degs, n-c) =
  1, 13, 548, 60139, 16481768 (n=2..6) -- R_2(6) was behind a 2^30 wall.
  n=7 needs the flat two-rooted stratum FL[7] (a DAG-enumeration problem,
  the natural next closure). Permanent: peel_conditions,
  count_labeled_selfcores, count_labeled_strong_two_valid,
  enum_zero_valid_strong, valid_header_distribution_by_regions in
  graph_enum.py; verify guards (PEEL at m=4: 471 instances; grammar ==
  enumeration n<=4; R_2 fibers == moments n<=4; region sweep distribution
  == enumeration m=4) ALL GREEN.

  V_SOME(6) CLOSED (2026-07-15, wgen.py -- the some-family OEIS cascade):
  the region-composition sweep materializes each of the W(6) = 43,242,106
  zero-valid strong digraphs on 6 vertices exactly once (blocks from the
  reducible-region catalog <=5, acyclic condensed arrangement, block-level
  strongness; 0-validity free by construction; validated at n=4/5 where it
  reproduces W, N_j, R_s, and the self-core counts exactly, n=5 in 2s) and
  tests the five other roots: full distribution N_j(6) = 637205380, 0,
  50360340, 33528000, 10758240, 2421900, 500916.  TRIPLE cross-validation:
  N_6 = 500916 = V_all(6) (closed composition, independent theory);
  sum j N_j = 6 W(6); R_2(6) = 16481768 == the tower-grammar fiber sum AND
  the sweep's direct root-pair count AND its self-core count 5306624 ==
  count_labeled_selfcores(6).  V_SOME(6) = 97,569,396 (n=7: see the FLAT
  MARKED MASTER GRAMMAR block below -- the flat stratum is now closed; the
  remaining blocker is R_3..R_6(7)).  All R_s(6) now known: 43242106,
  16481768, 5539914, 2025432, 904566, 500916 (s=1..6).  CASCADE: labeled
  some-election a(6) = 178152672 (assembly with the V_some kernel now fed
  through n=6); unlabeled some a(6) = 255792; unlabeled some_loops a(6) =
  16090454 (Burnside).  ALL FOUR remaining some-family proposals
  de-experimentalized with 6 terms: labeled_reducible_digraphs_some (fn
  switched to the exact assembly), unlabeled some, unlabeled some_loops,
  labeled_strong_some_valid_header (1, 1, 17, 1162, 218969, 97569396).
  Possible further OEIS candidates flagged but NOT proposed (user's call):
  N_0 everywhere-irreducible (0, 0, 1, 444, 346111, 637205380), R_2
  (1, 13, 548, 60139, 16481768), self-cores (1, 13, 434, 32122, 5306624).
  [2026-07-15 later: all three ADDED as proposals on the user's
  instruction -- labeled_strong_no_valid_header, labeled_strong_two_valid_
  headers, labeled_reducible_selfcores; the self-core entry now carries
  9 closed terms, see the next block.]

  FLAT MARKED MASTER GRAMMAR -- THE TOWER ALPHABET CLOSED TO ALL ORDERS
  (2026-07-15, fl_data/fl_formula/dag_tables/closed_tables/sc_closed.py):
  the "flat two-rooted stratum" that blocked everything is DEAD, and with
  it the whole alphabet of the self-core tower grammar.
  * PEELING RECURSION (machine-verified on every flat strong digraph
    n<=5, zero mismatches): for FLAT strong D (entry h) and mark x,
    reducibility at x peels deterministically -- the h-SCC C of D - x is
    the only fat component, its entries must hit a single target y,
    recurse on (C, y) until y = h or |C| = 1.
  * MASTER DECOMPOSITION: a valid instance splits UNIQUELY into L >= 1
    shells (portal x_i + cone K'_i + limbo Y_i) around a flat-strong core
    at h, with a fully rigid discipline: cones are single-sourced at
    their portal, receive nothing, shoot only the next portal (shooter
    set contains the cone sinks); limbo forms level DAGs with
    portal-shooters containing sinks (forward coverage) and pool-hits
    covering sources (reverse coverage; pool = core + deeper limbo);
    portals with empty limbo need a pool hit; cones can never shoot
    shallower levels (their exits would close a cycle through the portal
    descent), and global flatness is automatic.  EVERY coverage
    condition is sources/sinks algebra: S >= sources / R >= sinks, so
    the counts close through joint (src,snk)-refined labeled-DAG tables
    (dagss, ssd single-source, msk3 marked-sink with only-out-is-r
    count, ssmsk3 single-source + marked sink), each verified against
    exhaustive DAG classification n<=5.
  * FS(n) flat strong CLOSED: 1, 1, 9, 265, 21777, 4577041, 2335257369,
    ... (matches _sc_flat n<=6).  FL(n) flat marked CLOSED: 1, 8, 187,
    11650, 1901303 (exact, stratum by stratum, vs brute), FL(7) =
    791098172 (was behind a 15.5G wall), FL(8) = 804006388319, ...
  * A/M/Is DECORATED TABLES CLOSED: A = level-0 cone refined by source
    outdeg; M/Is place the return vertex r (out-edge only to h) in
    exactly three spots -- core interior, last-cone sink-shooter, last
    portal -- and the requirement that the level F = F' - r be strong
    kills the portal case, forces only-out-was-r cone vertices into the
    h-shooter set, and in the core reduces to an IE over only-out-is-r
    interiors (saved by R-membership or a pool shot; pools shrink by the
    banned set; at core size 2 the entry itself must shoot a shell).
    Verified KEY BY KEY vs brute: A s<=4 (the full 4,577,041-graph
    flat(6) enumeration), M s<=3, Is s<=4.  GOTCHAS that bit: msk
    free-target count must exclude r's own coordinate; shapes generator
    must force core = remaining vertices; F-strongness is NOT local to
    the r-factor (limbo-in-F vertices get promoted into the F'-core by
    shooting r -- discovered via a 14-instance diagnostic).
  * CONSEQUENCE -- SELF-CORES CLOSED TO ALL ORDERS: count_labeled_
    selfcores now runs on the closed alphabet (verified == brute tables
    small, == mask enumeration n<=5, == sweep at 6): SC = 1, 13, 434,
    32122, 5306624, 2093306860, 2036018293028, 4766252188002868,
    25914187249646215088 (n = 2..10; 9/10 cached in the function, the
    histogram recursion cost grows steeply -- future optimization: DP
    over suffix pools instead of explicit f-histograms).
  * graph_enum.py: new _fmm_* section (refined DAG tables + closed
    A/M/Is/FL/FS), _sc_table now closed with _sc_table_brute kept as
    the reference, count_labeled_flat_strong / count_labeled_flat_marked
    public, four new verify guards (refined tables vs DAGs n<=4, closed
    vs brute alphabet, A-totals == FL identity s<=6, SC(5)/SC(6)
    anchors).  labeled_reducible_selfcores proposal: 9 terms.
  * STILL OPEN (the one remaining kernel of V_some): the intermediate
    moments R_s for s >= 3 -- multi-root cores are TREES of flat towers
    (marks in sibling blocks peel independently by the peel theorem, but
    the joint lift/label algebra is unbuilt), and R_2(n) for n >= 8
    additionally needs the fiber DEGREE refinement of the grammar (the
    inflatable positions' out-degree multisets; the kernel
    phi_d = sum_a W(1+a)(2^(1+a)-1)^d x^a/a! is geometric in d, so a
    j-marked-degree refinement with j <= n - c is the plausible route).
    R_2(7) obtained without it: the n=6 sweep tallies the size-6
    self-core degree multisets (deg6_sweep.py; 91 classes, now the
    _SC_DEGS6 constant in graph_enum.py; sweep re-verified two-valid ==
    16481768 and self-cores == 5306624 on the spot), fibers + SC(7) give
    R_2(7) = 11,215,157,605 (proposal labeled_strong_two_valid_headers
    now 6 terms).

UNLABELED FAMILIES VIA BURNSIDE (2026-07-15, burnside_run.py): the closed
labeled kernels make the identity term of Burnside's lemma free; non-identity
conjugacy classes enumerate sigma-fixed digraphs (2^(arc orbits), edge-bounded
by |E|<=2(n-1) for the strong families, scanned with slack 2 + zero-witness
asserts). Engine: count_nonisomorphic_by_burnside + _mask_election_fast (fast
two-color election checker, mask-verified vs _mask_general_reducible n<=4).
Cross-checks ALL green: n<=5 == canonical enumeration for every/some; loopy
a(5)=44390/124038 (once half-hour runs) reproduced in seconds; all-valid
a(6)=812 and UEE a(6)=26 == edge-bounded enumeration. NEW TERMS:
unlabeled every-election a(6)=42806, loopy a(6)=2620490; unlabeled strong
all-valid a(7)=7444; unlabeled UEE a(7)=78 -- which RESOLVES the A002773
prefix coincidence (simple matroids have a(7)=101 != 78; confirmed against
OEIS). Proposals updated: every/every_loops/all_valid/uee no longer
experimental (6/6/7/7 terms); some_loops gains a(5)=124038 (stays
experimental -- identity term needs the open V_some kernel); every-election
a(7) would need 2^31 unbounded property tests (out of reach).
Scratchpad: recon.py (RET model m<=5), markdata.py/sese.py (C_k, SESE),
ctest.py/fre.py/fre_probe.py (C=x*Phi(C), FRE), compose_egf.py (Flat(C)),
holo.py (holonomic search, negative), fre_transform.py (FRE not a flat-series
transform), valdist.py (N_j/R_s), vsome_probe.py/rs_local.py (moments,
non-locality), hset_probe.py (val(D) not an induced SCC), valstruct.py,
fre_closed.py (closed Phi, zero-parameter validation), fre_intrinsic.py
(premises P1-P4 exhaustive b<=4, b=5 seal), rs_hop.py (hop closure falsified),
rs_mine.py (chain features mixed), tower1.py (tower dissection), tower2.py
(per-edge marginals falsified), tower4.py/tower4g.py (peel theorem, general),
sc_dp.py (self-core grammar DP), rs6.py (R_2 fibers), nm.py (N_j n<=5),
wgen.py (region-composition sweep, n=6 distribution), fs_closed.py (FS via
src/snk DAG algebra), fl_data.py (peeling recursion verified, shell strata),
fl_formula.py (FL closed, stratum-exact), dag_tables.py (refined DAG tables
+ brute checks), closed_tables.py (closed A/M/Is, key-exact), sc_closed.py /
sc_more.py (SC(7..12)), deg6_sweep.py (size-6 core degree multisets, R_2(7)).

### 14.14 TREES OF TOWERS: every intermediate moment R_s closed at n<=7; V_some(7); the paper split (2026-07-15, GRAND FINALE II)

THE LEVEL-CONJUNCTION THEOREM (the multi-root master; machine-verified on
EVERY 0-valid strong digraph with n<=5 and EVERY marked subset of sizes 1..3
-- 1,679,622 marked instances, ZERO mismatches): for strong D reducible at h
and ANY mark set M, all marks are valid iff at every node of the BLOCK TREE
(nesting tree of marked fat blocks of the recursive h-decomposition) the
return-augmented level quotient (children collapsed to entries; r -> entry;
u -> r for every level vertex with an exit) is reducible at every singleton
mark and at every child entry.  Joint validity of arbitrarily many marks
factors through per-level FLAT multi-marked conditions -- the sibling-chain
algebra that blocked R_s for s>=3 is gone.  Supporting valid-tree facts
(verified on all 3,196,791 multi-valid flat strong instances k<=6, zero
exceptions): PORTAL VALIDITY (every portal of a valid mark's peel chain is
itself valid), TAIL MERGE (two valid chains coincide once they share a
portal: the valid set of a flat strong digraph is a TREE of portals rooted
at the entry), NO ORPHANS (FN_0 = 0 through k=7: every flat strong digraph
has a valid mark besides the entry).  Negative finding that motivated the
level route: single-mark shell decompositions do NOT overlay into a global
partition (role conflicts: a vertex can die at different portals in
different chains; 107,136 conflicts at k<=6), and the naive synchronized
joint peel is falsifiably WRONG (cross-branch edges are entries of the
individual peels) -- the block-tree quotient is the correct joint object.

MULTI-MARKED LEVEL TABLES (flat_tables.c, OpenMP, 19 s): for every level
size m<=6 and configuration (J children, sigma singleton marks), the count
of flat strong levels keyed by child out-degrees t_c (root tables R) resp.
(q = |Rm| over owned vertices, per-child (t_c, g_c)) for return-augmented
non-root tables M, condition = reducible at every mark and child entry.
Embedded as _TT_TABLES_RAW (compact 77-line constant) in the code; verified
against an independent Python re-enumeration (m<=4 in the suite) and against
the chain tables A/M/Is/FS/FL of _sc_table_brute; the fully-marked return
column M(m,0,m-1,q=1) reproduces the RETURN-ATTACHMENT series FRE =
2,19,310,7297,225666 -- five closed theories touching the same tables.

FLAT VALID-SET DISTRIBUTION AT 7 (flat7_sweep.c, OpenMP: ALL 2,335,257,369
flat strong 7-vertex digraphs materialized as (DAG on {1..6}, S >= sources,
R >= sinks), 6 reducibility tests each): FN_j(7) = 0, 730327572, 963165180,
498924920, 123188340, 17505162, 2146195; mass == FS(7) and first moment ==
6*FL(7) = 6*791098172 (zero-free-parameter confirmation of the flat marked
master grammar).  Hence FL_p(7) = 227087635, 60482690, 16193805, 5063722,
2146195 (p = 2..6) -- the depth-0 strata of the size-7 cores.

THE TREE-OF-TOWERS GRAMMAR (count_labeled_s_cores): s-cores counted by
composing the level tables over block trees -- label multinomials, ordered
children / J!, per-node q-histograms over ancestor depths, coverage lifts
L(t_c, a_c, b_c) per (node, child), g_c == [child subtree exits deeper]
consistency; flatness of the level quotients is exactly SCC-maximality, so
the generated objects are cores with no exclusion step.  VERIFICATION
LADDER (all green): s=2 == count_labeled_selfcores for n<=7 (chain vs tree
implementations, agreeing at 2,093,306,860); s<=5, n<=5 == mask
enumeration; n=6 == the extended region sweep; SC_n(n) == V_all(n) (SESE
species composition -- disjoint theorem chains agreeing at SC_7(7) =
32,615,491); R_s(6) via fibers == swept distribution moments (s=3,4,5).
SC_s(6) = 5306624, 3140415, 1685664, 904566, 500916 (s=2..6); SC_s(7) =
2093306860, 934031063, 369440345, 148613769, 65873023, 32615491 (s=2..7).

R_s(7) VIA FIBERS (sizes<=5 mask degree data; size-6 from the extended
sweep deg6_sweep_s.py -- every 0-valid strong 6-graph, validity bits of all
5 marks, every all-valid subset core-collapsed, R_s(6) recomputed en
passant as a check): R_s(7) = 36640758987 (=W(7)), 11215157605 (== the
chain-grammar R_2(7), computed independently), 2766199583, 658667279, 179544075,
65873023 (pure cores: one free vertex leaves no fiber room), 32615491
(=V_all(7)).  Binomial-moment inversion N_j = sum_s (-1)^(s-j) C(s,j)
C(7,s) R_s then gives the FULL VALID-HEADER DISTRIBUTION at 7:
N_j(7) = 3425019051819, 0, 51914968434, 34227141060, 9976352120,
1688683920, 232802724, 32615491, with N_1(7) = 0 and N_7(7) = V_all(7) EMERGING from
seven independently computed moments (the strongest single check of the
whole wave), and V_SOME(7) = 98,072,563,749 (election-some a(7) = 171091681880).  Some-family proposals bumped to 7
terms (labeled_strong_some_valid_header, labeled_strong_no_valid_header,
labeled_reducible_digraphs_some); labeled_flat_strong ADDED as a proposal
(FS = 1,1,9,265,21777,4577041,2335257369,...; closed all orders).

STILL OPEN (documented in both papers): R_2(n>=8) and R_s(n>=8) need the
degree-refined grammar (level tables refined by free-singleton out-degrees
+ lifts refined to (1+x)^z polynomials -- the identified route); the flat
multi-marked tables in CLOSED form (the joint shell discipline of crossing
peel chains) would remove the m<=7 ceiling entirely.

THE PAPER SPLIT (referee-driven; user decision: ONE additional paper): the
counting/enumeration theory moved OUT of the reducible-LNF manuscript into
enum_paper/reducibleflowgraphenumeration.tex ("Exact Enumeration of
Reducible Flow Graphs and Root Elections", 14 pp, theorem/proof-bound with
a PROOF-STATUS LEDGER separating proved statements from certified theorems
with explicit scopes; orbit-transfer lemma now has a full proof; the
"polynomial-size" Burnside claim corrected to partition-indexed).  The LNF
paper's Section "Counting..." replaced by a 2-paragraph companion summary
(sec:redenum label preserved; 32 -> 25 pages, 0 errors).  CODE SPLIT:
graph_enum.py moved to rfg_enum/core.py (single source of truth) with 10
curated facade modules (definitions, reducibility_oracles,
labeled_recurrence, equivariant_recurrence, election_reducibility,
all_valid, some_valid, enumeration, oeis, verification) and a root shim
graph_enum.py (sys.modules alias -- ALL existing imports keep working,
including private helpers; package deliberately NOT named enum/ to avoid
shadowing the stdlib).  Verify suite: 100 PASS.

Scratchpad artifacts this wave: explore_fl2.py (FL2 brute + chain crossing
data), verify_level_conj.py (THE theorem, 1.68M instances), joint_peel.py
(J1 falsified), joint_discipline.py / joint_pieces.py / valid_tree.py
(overlay tallies, portal validity, tail merge, role conflicts),
tree_grammar.py (grammar prototype + verification ladder), fiber_check.py
(R_s(5),R_s(6) fiber checks), flat_tables.c / flat7_sweep.c (the C sweeps),
deg6_sweep_s.py (extended size-6 sweep), fill_degs.py (constant emitter).

Addendum: the long-running SC driver from the previous wave delivered
SC(11) = 319,172,882,606,379,084,552,292 (71 min); cached in
count_labeled_selfcores._big, selfcores proposal now 10 terms (n = 2..11).
SC(12) still computing at session end (suffix-pool DP remains the identified
optimization for deeper terms).

### 14.15 THE FOCUS-ORBIT THEOREM: multi-marked flat tables CLOSED -- no structural open problems remain (2026-07-15, GRAND FINALE III)

THE FOCUS-ORBIT THEOREM (machine-verified on EVERY flat strong digraph with
k<=6 and every vertex -- 22,973,127 (D,x) pairs over 4,599,093 graphs, ZERO
mismatches; vc1.py): for flat strong D (entry 0) and any x != 0, with
K_x = the dominance cone of x, x is a valid header IFF all edges leaving
K_x hit a single vertex e_x AND (e_x = 0 or e_x valid).  Validity is LOCAL:
the valid set = the vertices whose focus orbit x -> e_x -> ... reaches 0.
This kills the joint-shell-discipline problem that closed table generation
was thought to require: no nested-subgraph recursion survives.

STRUCTURE (parse2.py: every rule verified on ALL 99,026 multi-marked
instances k<=5, zero violations; the provable parts proved in the paper):
cones of the orbit closure are LAMINAR; cone interiors receive only from
inside; every cone escape lands in the 0-SCC of D-x (an escape into a dying
vertex closes a 0-avoiding cycle -- so no vertex of K_x shoots x); nested
outward escapes TIE to the enclosing focus; per-level quotients are DAGs
where cone nodes have OUT-DEGREE EXACTLY ONE (focus target = sibling root
or level exit), frees are unconstrained fillers, portals (unmarked orbit
nodes) are f-targeted, and exactness of domination = "fed from the root
avoiding each single cone node"; on the return-augmented tables r is NEVER
a focus target (F-strongness kills it), r's feeders are level-local, the
r-chain is exit-tied, and at most ONE child can shoot r (the no-multi-g
fact visible in the swept tables).  The false starts are instructive: the
naive tree-of-shells overlay of the chain discipline FAILS (the triangle
0->1->2->0 has mark 2 fed through mark 1 -- marks nest inside cones), and
the discipline only stabilizes in dominance-cone vocabulary.

THE CLOSED GRAMMAR (rfg_enum/core.py _ff_* section): level assemblies
(acyclic quotients with the above conditions) enumerated exactly per
(c cones, ff frees) by _ff_asm_brute (definitional Python) or
ff_asm_kernel.c (C, shipped in rfg_enum/), cached in
rfg_enum/ff_asm_tables.json (360 configs); _ff_levelG composes them
recursively with label multinomials; root escape bit free unless the root
has no other out-edge in F.  DELIVERABLES CLOSED TO ALL ORDERS
(assembly-bounded): FL_p(k) for all k, p (count_labeled_flat_p_marked_
closed); FN_j(k) for all k (flat_valid_header_distribution now closed
beyond the swept constants); the FULL R/M level tables (m, J, sigma) with
degree keys t_c and return keys (q, g_c) (_ff_R_table/_ff_M_table);
count_labeled_s_cores now accepts ANY n (m<=6 raise removed).

VERIFICATION LADDER (all green): closed FL_p == brute k<=5 (all p), ==
chain master grammar at p=1 through k=8 (804006388319), == the k=7 sweep
constants p=2..6, == the all-valid series at p=k-1; FN_j inversion
reproduces _FN_FLAT at k=6,7 EXACTLY with FN_0 = 0 emerging; closed tables
reproduce ALL 75 swept _TT_TABLES_RAW configurations KEY BY KEY.  Suite:
104 PASS (3 new guards: assemblies vs definitional enumeration; closed
FL_p; closed tables spot configs).

STATUS AFTER THIS WAVE: the two former open problems of 14.14 are
(1) closed multi-marked tables: SOLVED (this section); (2) degree-refined
fibers for R_s(n>=8): reduced to a MARKER REFINEMENT of the same assembly
kernel (the fiber kernel is geometric in the degree; the kernel gains a
per-free out-degree key and the lifts gain (1+x)^z polynomials) -- a
computational task, not a structural conjecture.  The remaining evaluation
frontiers, documented in the paper ledger: the degree marker, and a
refined DP for WIDE level assemblies (same frontier as W_top j>=8; the
shipped brute caps near c+ff ~ 6, OpenMP reaches 7).  Paper updated:
enum_paper 15 pp, 0 errors (new subsec "The focus-orbit theorem", Cert +
proved Prop + ledger rows; abstract + conclusion honest: "no structural
obstruction remains, only evaluation frontiers").

Scratchpad artifacts: vc1.py (THE theorem, k<=6), parse2.py (structure
rules, zero violations), joint_tree.py (the falsified naive overlay + the
FL_p count test that exposed it), ff_grammar.py (closed FL_p/FN),
tt_closed.py (closed tables, 75/75), asm_kernel.c (level assemblies).

### 14.16 THE DEGREE-REFINED CLOSURE: V_some(n) BY THEOREM FOR EVERY n -- n=8 computed (2026-07-15, GRAND FINALE IV)

The two evaluation frontiers left by 14.15 are CLOSED.  Every count in the
enumeration theory -- R_s(n), N_j(n), V_some(n), FL_p/FN_j(k), the election
families -- is now a finite closed computation at EVERY order.

**1. The layered assembly DP (any width).**  Two facts make level
assemblies exact at any width, replacing the 2^(ff(ff-1)) brute kernel:

* DOMINATOR REDUCTION (proved; gate: reproduces the brute kernel
  key-by-key on every brute-feasible config -- the complete 367-config
  width<=6 corpus; the 374 width-7 tables are DP-only, validated by the
  n=8 anchors): in the assembly DAG fed from the
  virtual root z, "every node reachable avoiding each single cone, and
  avoiding none" == "every node reachable AND no node's in-neighbourhood
  is exactly one cone".  (dom(v) = {v} u INTERSECT dom(u); inductively
  dom(u) n cones <= {u}, so the intersection acquires a cone exactly when
  pred(v) is that cone.)
* Unique longest-path layering: in-edges from strictly earlier layers,
  >= 1 from the previous layer.  DP over layers with frees as (zone,
  state) classes, forced f-map edges, and a signed regime algebra
  (U / no-prev / none) per picker that keeps per-free choices
  independent.  f-maps enumerated once per (c, ff, rflag) with full-S_c
  orbit sharing, bucketed by (exitmask, targeted); embits filters buckets.
  Width 7 = seconds (vs 2^42 subsets).  rfg_enum/core.py: _FFDP,
  _ffdp_solve; ff_asm_tables.json extended 360 -> 741 configs.

**2. The degree refinement ((1+x)^v lifts).**  The core-reduction fibers
consume the out-degree multiset of the inflatable positions = exactly the
FREES of the grammar (level fillers + portal roots; marks/children/block
entries never inflatable).  Free degree = in-level degree (incl. escape
edge) + exit edges resolved by coverage lifts.  Pipeline, all in core.py:

* refined assembly DP (refined=True): per-free (non-r out-degree, shot-r)
  multiset in the keys; escape resolved (forced +1 at 0, else x2 splits
  +0/+1).  Verified vs refined definitional brute: all 71 configs
  c+ff <= 4 + spot width 5; marginals == plain everywhere.
* refined level tables _ffd_levelG / _ffd_R_table / _ffd_M_table:
  fmul = multiset of (deg, rshot) over fillers AND portal roots (portal
  root degree = d - rd + escape bit, its r-bit -> rshot flag); q splits
  into HARD shooters (entry + sigma-marks).  Verified: refined brute
  re-enumeration all 37 tables m <= 4; marginals == all 75 swept tables.
* refined tree-of-towers _ttd_W / _ttd_children / _ttd_lift: exiters
  tracked as open partial degrees per shallowest depth; the coverage
  lift sum_v (-1)^(t-v) C(t,v) 2^(va) (2^v-1)^b upgrades per free to
  (1+x)^v (pass-through) and (1+x)^v - 1 (mandatory, settles).
* count_labeled_s_core_degrees(n, s): closed inflatable-degree multisets
  of s-cores, any n.  VERIFIED: == mask enumeration for ALL sizes <= 5
  (10 tables), == the swept size-6 tables _SC_DEGS6 (5,306,624 cores) and
  _SC_DEGS6_S (s=3..6) KEY-BY-KEY; totals == count_labeled_s_cores at
  every order (size 7: 297/165/75/27/7/1 classes for s=2..7).

**3. n = 8, all green (the conspiracies).**
* FL_p(8) closed; FL_1(8) = 804006388319 == the chain master grammar.
* FN_j(8) = 0, 889079374582, 1158843750372, 590780531320, 139267768360,
  16734526788, 1255289854, 94400349 (FN_0 = 0 emerges; sum = FS(8);
  first moment = 7 FL_1(8)).
* SC_s(8) = 2036018293028 (== count_labeled_selfcores(8), disjoint chain
  grammar), 705675136953, 201205611636, 54068586405, 15899201644,
  5781167610, 2580756032 (== V_all(8), SESE species -- disjoint chains).
* R_s(8) = 71615803974814 (=W), 18504875088260, 3637166085498,
  617003653560, 100096039842, 19442242360, 5781167610, 2580756032 (=V_all).
* N_j(8) = 63298823751268336, 0, 117447119092912, 77560608974016,
  21891032376080, 3165795335360, 292898568816, 25603292624, 2580756032:
  N_1(8) = 0 EMERGES from alternating sums of 16-digit moments,
  N_8(8) = V_all(8), sum = A003030(8).  **V_some(8) = 220385638395840.**

**4. Latent bug fixed in _tt_W / count_labeled_s_cores**: the per-term
division by J! is only guaranteed on the SUM over the J! orderings of the
table key (terms are equal across orderings); n=8 s=5 produced the first
odd term and the assert caught it.  Accumulate-then-divide; all n <= 7
results unchanged (the assert had held there, so they were exact).

**Code**: core.py sections _FFDP/_ffdp_solve, _ffd_*, _ttd_*,
count_labeled_s_core_degrees; count_labeled_strong_two_valid /
count_labeled_strong_s_valid / valid_header_distribution /
count_labeled_election_exact now ANY n (assembly-bounded), all raises
removed; _tt_distribution(n) general.  some_valid.py facade extended.
Suite: **107 PASS** (three new guard families).  OEIS proposals extended
to the eighth terms (labeled_strong_some_valid_header,
labeled_strong_no_valid_header, labeled_strong_two_valid_headers,
labeled_reducible_digraphs_some).  Paper: new subsection "The
degree-refined closure and the eighth order" (Prop. domred proved,
ledger rows, abstract/conclusion: NO frontier remains).

Scratchpad artifacts: asm_dp.py (the DP, both modes), refined_check.py,
lvl_ref.py, towerd.py, drive8.py/r8.py (the n=8 runs), deg7_tables.json.

## 14.17 THE PROOF SESSION: 8 OF 9 CERTIFIED THEOREMS PROVED; n = 9 COMPUTED; PROPOSALS AT FULL TERM COUNTS (2026-07-15)

**The dominator calculus** (new paper section, all proved from the
Hecht-Ullman DAG+back-edge characterization + the dominator-chain
property + directed ear decomposition):
- **cycle header**: reducible <=> every cycle carries an on-cycle vertex
  dominating it (both directions; the back-edge head d of any back edge
  on C dominates all of C via the "arc from w to the C-predecessor of d
  avoids d" trick).
- **subgraph header**: every strongly connected vertex set of a
  reducible flow graph has a header dominating it (ear induction; the
  two candidate headers both dominate the ear's anchor, hence are
  chain-comparable).
- **unique entry**: every edge into an SCC T of G-h targets T's header
  (last-T-vertex/SCC-maximality argument), so first-entries are forced.
- **hierarchy theorem**: reducibility at h <=> the recursive
  unique-entry-target hierarchy exists; blocks are standalone reducible
  with dominance restricting exactly; every cycle avoiding h contains
  the header of its minimal block.  ((ii)=>(i) by explicit T1/T2
  collapse; (i)=>(ii) by the three lemmas; machine-checked in exact
  form, proof_probe.py T1, n <= 5 zero exceptions.)
- **detour lemma**: exit detours re-enter at b with B-free interior;
  D-paths <-> B^r-paths preserve B-sequences; dominance transfers.
- **quotient + unquotient lemmas**: for y outside a block B, (G,y)
  reducible <=> (G/B,y) reducible (given (G,h) reducible).

**Upgraded to full theorems in the enum paper** (each formerly
Certified): SEM (sufficiency = hierarchy construction from the local
condition; necessity = unique-entry at root x); RET (both directions;
(<=) by induction on #blocks with a per-root cycle check incl. the
y = h_B and condensation-image-root cases); sink-hop/N_1 = 0 (4-case
cycle check at the sink-block header); PEEL (both directions -- the
crux, Lemma "escape": every return path of an exit target passes h,
else SCC-merge into B; the (=>) r-domination case d = b closes via
"x->exit avoiding b + detour prefix to h avoiding B => x reaches h
avoiding b, contradicting b dom_x h"); LEVEL CONJUNCTION (unfolding
peel down nesting chains + unquotient to collapse siblings; mark-at-
entry case via peel(i) at x = b + the RET y=h_B cycle check); CORE
REDUCTION (level quotients see only the collapsed point => inflation
by pointed regions with nonempty out-edge lifts preserves everything;
fiber = prod_a C(rem,a) W(1+a) (2^(1+a)-1)^outdeg); FLAT MARKED MASTER
(= focus orbit + flatness); FOCUS ORBIT (both directions: focus =
unique entry target of T_h at root x; e_x-validity via cone/co-cone
wall facts (co-cone never re-enters T_h -- proof_probe T2); orbit
strictly ascends the topological order of D-h, forcing termination
at h).  Machine probes that guided the proofs: proof_probe.py (T1
hierarchy, T2 co-cone, T3 gap scenario = zero instances, T4 SEM
self-duality n <= 5), peel_probe.py (frequency table revealing
"h not in T' => b reaches no exit purely", provable by the escape
SCC-merge), sese_probe.py.

**SESE stays the ONE certified statement** (single-exit blocks): scope
EXTENDED to m <= 6 by edge-bounded scan (all 500,916 SEM digraphs =
V_all(6) as sanity, zero two-exit blocks; sese_probe.py, 745 s).  The
tempting local lemma "SEM => out-degree-1 vertices have in-degree 1"
is FALSE at n = 6 (counterexamples found), so no degree-local proof;
V_all (and only V_all + every-election) remains conditional on SESE.

**Paper**: reducibleflowgraphenumeration.tex now 23 pp (was 16), 0
errors/0 undefined refs: new Section "The dominator calculus"; all
theorem upgrades in place; ledger rewritten (everything StProved
except SESE StCert m<=6); abstract/methodology/contributions/
conclusion rewritten ("with one explicitly flagged exception...
ended as a proved theorem"); biblio + BangJensenGutin2009.

**n = 9 BY THEOREM** (vhd9.py, 8 parallel fiber assemblies over disk
degree tables, ~10 min): R_{2..9}(9) = 71659592269891951,
11904891424654929, 1608291345026777, 181930724846817, 19128212271333,
2510515460477, 593680000873, 240495307065; N_1(9) = 0 and N_9(9) =
V_all(9) = 240495307065 EMERGE; sum = A003030(9); V_some(9) =
1103491661163503409; N_0(9) = 4399307486714939105871; R_2(9) extends
labeled_strong_two_valid_headers to 8 terms.  Distribution cached in
core.py _TT_DIST_BIG.

**Persistent caches NEW**: rfg_enum/s_core_degree_tables.json ({n,s}
degree tables; sizes 6-8 all s + size-7 seed; _deg_disk() reader,
count_labeled_s_cores fast-path = table sum) and
rfg_enum/ffd_asm_tables.json (refined assembly tables; _ffd_disk()).
Sweep driver deg_sweep.py + merge_tabs.py (scratchpad); size-9 refined
tables in flight (hours); size-10 refined ~days => n = 10 dist needs
those + SC(10,s) plain (~1-2 h each): out of session scope, pure
compute.

**OEIS proposals**: descriptions REWRITTEN concise with explicit
FORMULA lines (V_some: inclusion-exclusion a(n) = sum (-1)^(s+1)
C(n,s) R_s(n) + inversion; N_0 = A003030 - ...; elections-some:
two-color assembly formula; R_2: fiber formula; selfcores trimmed).
Term counts now: 14 proposals at nterms=13/bterms=20 (all cheap closed
families incl. elections-every 7 s for n=20, flat_everywhere, sese
blocks, flat_plus_one_return); V_some/N_0/elections-some 9 terms;
R_2 8 terms; selfcores 10 (SC(12+,2) plain too slow this session);
unlabeled Burnside families UNCHANGED (obstruction = 2^31 fixed-
digraph scans, not theory); unlabeled all_valid/uee(8) attempt via
edge-bounded Burnside launched (b6fdxlkm8).

## 14.18 THE SESE THEOREM PROVED — the paper is 100% theorems (2026-07-15)

The last certified statement fell.  **Unique-return lemma**: D strong,
x a vertex with D−x strong and indeg(x) ≥ 2 ⟹ D is irreducible at one
of x's in-neighbors.  Proof by ROOT SWITCH, entry-side calculus only:
let ℓ be any out-neighbor of x, U the in-neighbors.  (1) Choose u2 ∈ U
such that ℓ reaches some u1 ∈ U∖{u2} inside T−u2 (ℓ ∈ U: any u2 ≠ ℓ,
u1 = ℓ; else a shortest-path-into-{u,u'} descent shows one of any two
members of U works).  (2) Root at u2; the SCC S of x in D−u2 contains
x, ℓ, u1 via the cycle x→ℓ⇝u1→x.  (3) S∖{x} is nonempty (ℓ) and
PROPER in T (misses u2), so strongness of T gives an edge t→s into
S∖{x} from outside S.  (4) Root edge u2→x and t→s are two entry
targets of the SCC S — contradicts Lemma uentry at root u2. ∎
**SESE theorem**: block with two exit sources ⟹ its return
augmentation S^r (everywhere-valid by RET) violates the lemma at x=r.
**Corollary (reversal closure)**: SESE(D) = SEM(D^R), so
everywhere-valid digraphs are closed under edge reversal — now proved.

Machine verification: probes/sese_proof_probe.py — exhaustive m ≤ 5
(1,326,975 pure-form instances: constructed second entry target
present AND independent T1/T2 oracle confirms irreducibility at the
constructed root, zero failures) + 745,433-strong n=6 random sample
(2,034,438 instances, zero failures) + Step-1 standalone on all strong
T with all (ℓ, U).  First probe run flagged 18M "failures" — a PROBE
bug (entry_targets skipped the root's out-edges, which uentry counts);
the oracle check P2c was green everywhere even then.

One-edge perturbations (probes/edge_perturb_probe.py, exhaustive
n ≤ 5, all roots, zero failures): deletion monotonicity (cycles
persist, dominance grows — one-line corollary of cychead; 6,399,934
deletions) and back-edge insertion (v dom u ⟹ G+uv reducible via
last-use path split; 3,520,430 insertions); NOT necessary (2,879,504
reducibility-preserving insertions violate dominance; smallest: add
h→b to the 3-cycle).  Exact insertion characterization + the
some/every-addable/removable counting families left open in the paper
(subsec One-edge perturbations in sec:calculus).

Paper updated: certified env REMOVED (lem:uret + thm cert:sese +
cor:reversal + cor:edgedel/edgeadd), thm:vall unconditional, ledger
all-StProved, abstract/methodology/contributions/conclusion rewritten,
appendix of complete term tables (appendix_terms.tex, generated by
enum_paper/gen_appendix_terms.py: all proposals to full bterms depth +
R_s(m) triangle + N_j(m) distributions m ≤ 9).  n=10 distribution
runs on dfe3.elte.hu (128 cores/256GB; local OOM: c=9 buckets need
9^9 permuted keys ≈ 30GB — fits there; serial, checkpointed
vhd10_partial.json).

## 14.19 THE TENTH ORDER (2026-07-15, dfe3.elte.hu)

R_s(10) computed on the 256GB/128-core server (serial checkpointed
vhd10_server.py; R_9 = 3487s carries the shared-table warmup, later
roots 14-158s; total ~68 min): interior moments 634942314079024083632,
92008584537345383838, 10529128133556109836, 950140182386313210,
68944189052703224, 4502453981541314, 379590349918176, 69823787408974
(s=2..9).  Inversion: N_1(10)=0 and N_10(10)=V_all(10)=25800274705420
EMERGE, mass = A003030(10), all N_j >= 0.
**V_some(10) = 12235217113786469618740**,
**N_0(10) = 1190421470100700898825780556**,
elections-some(10) = 20849362842306986719040 (39.5s local from seeds).
core.py: _TT_DIST_BIG[10] + _RS_BIG (interior R_s(10) seeds consulted
by count_labeled_strong_s_valid); two_valid proposal fn switched to
the fiber-assembly path (grammar stays as n<=9 cross-check); proposals
some/N_0/elections-some 10 terms, two_valid 9.  Paper: tenth-order
block + captions + abstract + conclusion (n=10, three new orders).
Provenance archived in probes/dist10.json + vhd10_server_R.json.

### 14.20 Referee-response revision of the enumeration paper (2026-07-16)

A referee-style assessment (reject-and-resubmit: excellent evidence,
insufficient formal completeness) was addressed end-to-end. Paper now
60pp, 0 errors / 0 undefined refs / 0 overfull.

MATHEMATICAL ADDITIONS (all with complete proofs):
- NEW SECTION "The dominator toolkit" (sec:toolkit) BEFORE the labeled
  section: cychead/subhead/uentry/hier moved up; thm:decomp REPROVED as
  a corollary of the toolkit (root-SCC case + hierarchy case, converse
  via thm:hier(ii)=>(i)); prelim reducibility definition now cites
  Tarjan1974Testing precisely (retreating edges = dominance back edges;
  DFS-invariance a consequence, not the definition).
- LABELED SYSTEM WRITTEN OUT (subsec:assembly): pointed regions c(m) =
  mW(m); B (block layers, min-label anchor), D (acyclic assemblies,
  Robinson-style source-layer sieve, kernel 2^{v'(k-k')}), A^{(a)}
  (reachable assemblies, exact-subset sieve, kernel 2^{(v-v')K'}),
  D-hat/A-hat (marked sink expansion of prod(2^{|s|}-1)), thm:labeledsys
  (S(n), R(n), O(n^7) ops on O(n^2)-bit ints), exit variants E/F
  (co-reachability sieve props G2table/G3table for S-down/R-down);
  validation paragraph separated from proofs.
- EQUIVARIANT SYSTEM WRITTEN OUT (subsec:eqtables): multiset binomials,
  kappa = sum gcd kernels, cont(l,gamma) content, prop:eqsystem
  (B/D/A/dm/Am/W_fix over cycle multisets with proofs by canonical-set
  orbit restriction), thm:eqburnside (fix_S/R/W + exit families +
  self-loop factors).
- V_ALL FULLY PROVED (the referee's "prevents acceptance" item):
  lem:flatsem (flat SEM: escapes of K_x, all landing in S_x by an
  A-cycle argument; senders confined to K_x); thm:flatgrammar
  (cone-focus grammar BIJECTION both directions: forest+focus+direct
  set+beta bits <-> flat instances; reconstruction edge semantics via
  resolved targets rt(K)); prop:flatclosed (W_top = weighted rooted
  forests, B(t)=2e^t-1-t, T=yB(T), W_in=2W_top since acyclicity forces
  an UP root; g(k)=2F(k-1); G=x(2F-1); tau=x(2e^tau-1)(2e^tau-1-tau),
  F=e^tau, unique formal solution); lem:sinkdel (sink deletion + return
  deletion via cor:edgedel); lem:retattach (return attachment: r under
  h always valid; r under u iff all-UP chain — SEM check per vertex);
  prop:phiclosed (Phi = F + P with P = tau F(2F-1)/(2F-1-2tau F) by
  marked-chain EGF M = G + 2x M B(tau)e^tau DERIVED — matches the
  implementation formula exactly); thm:vall PROVED (RET + SESE
  substitution without multiplicity, C = x Phi(C) via B^r condensation
  = FRE object, exit recovered recursively).
- EDGE BOUND PROVED (thm:edgebound, was "verified through m=6"):
  flat case |E| <= 2n by <=1 direct edge per cone + <=1 escape per
  vertex; general case strong induction via the composition (skeleton
  <= 2b + blocks standalone all-valid by sink deletion, each 2(k_i-1));
  doubled trees attain (SEM one-liner).
- V_SOME ENUMERATIVE LAYER FORMALIZED: lem:lift (L(t,a,b) and
  sh(p,m,r) coverage sieves), prop:fmmdag (DS/SS/MS/SMS source-peeling
  DAG tables), prop:fsclosed (FS(n) = sum DS * 2^.. * 2^..), cert:fmm
  restated with the shell partition defined and proof via focus-orbit
  + wall facts; def:towers + thm:towers (tree-of-towers bijection via
  levelconj); def:levelasm (level assembly: f-maps, free DAG, direct
  set, double-coverage via prop:domred, exit bits) + prop:closedtables;
  lem:layers (longest-path layering) + prop:ffdp (the DP: states,
  pick-regime sieve, verification gates); lem:reflift (degree-refined
  lift polynomial identity, per-source factorization).
- LEDGER HONESty: new status \StAlg; abstract/methodology/contributions
  rewritten (structural theorems proved; two pipelines = "algorithm
  specified and verified", moment pipeline StCond on those); ledger
  table rebuilt with per-row statuses and caption.
- RELATED WORK: four paragraphs (interval analysis Allen1970/Knuth1971;
  graphical enumeration HararyPalmer1973/Robinson1973/Liskovets/Wright;
  species Joyal1981/BLL1998 with the no-multiplicity point; Cooper1996
  predicate-junction flowgraphs compared explicitly; OEIS absence =
  evidence not proof). New bib entries: Cooper1996, Allen1970,
  Knuth1971, Robinson1973, HararyPalmer1973, Joyal1981,
  BergeronLabelleLeroux1998.

ARTIFACT:
- verify_tiers(level) + CLI (python -m rfg_enum.core quick|standard|
  full|seeded) with SUMMARY line (checks/elapsed/caches); quick = 11
  identity+seed checks in ~60s, standard = 107-assert suite (~3 min),
  full = nmax=5, seeded prints PROVENANCE.md.
- rfg_enum/PROVENANCE.md: every seeded constant (C_5/C_6, _SC_DEGS6,
  _TT_TABLES_RAW, _FN_FLAT[7], _RS_BIG/_TT_DIST_BIG 9+10 with
  dfe3.elte.hu details, SC(11)) with generator/machine/runtime/checks.
- README rewritten: two zip variants documented (slim excludes
  ffd_asm_tables.json — the referee-caught mismatch), tiers, authorship
  matched to manuscript (Gregory Morse; companion paper Morse&Kozsik).
- make_supplement.py ships PROVENANCE.md + dist10.json +
  vhd10_server_R.json + vhd10_server.py (copied into probes/).

SERVER (dfe3.elte.hu, screen sessions, per user instruction after a
16.7GB local process was found): burn8 (edge-bounded Burnside n=8
all_valid/uee), sc2probe (SC(11..13,2); SC(10,2)=25914187249646215088
delivered locally first — CONFIRMS the paper's self-core series entry),
sc12 (selfcores SC(12), SC(13); the local run had reconfirmed SC(11)).
All local heavy Python processes killed. Multi-day jobs; check
~/dyngraph_ref/*.log.

NOT DONE (user decisions): paper split (referee recommends splitting
rooted-enumeration from elections/kernels — the formal completeness
fix is identical either way); actual authorship choice; git commits;
OEIS submissions.

### 14.21 Second referee round: Resolution A + native scans (2026-07-16)

Verdict received: "major revision, bordering on reject-and-resubmit" —
a large improvement over round 1; the residual blockers were the
V_some evaluators' formal completeness (Resolution A: theorem-grade
algorithm appendix preferred over narrowing the claim), the 22-page
term dump, terminology overloading "closed", and artifact defects
(slim quick tier not quick, runpy warning, generating sources not
shipped). All addressed this session:

- ALGORITHM APPENDIX (enum_paper/appendix_algorithms.tex, App. A,
  ~7pp): complete specifications of every StAlg row. A.1 layered
  assembly DP: state (C_prev, C_old, F_prev, F_old, u, rho-bar),
  signed transition regimes (U/P/N with dir bits, fresh-free
  U0/U1/P0/P1 multinomial splits), boundary rules (first layer,
  no-prev-frees cancellation), NEW lem:layersieve (per-node
  inclusion-exclusion identity: U-P leaves >=1-prev-edge configs, N
  subtracts the exactly-one-cone config, only possible at cones with
  |P(j)|=1 since only cones emit f-edges) and NEW prop:ffdpcorrect
  (unique layering + sieve + class-aggregation exactness + memo
  soundness + termination), complexity O(3^c f^3) plain /
  partition-indexed refined, f-map orbit bucketing. A.2 degree
  refinement: (delta, beta) classes, terminal escape resolution
  (forced +1 at delta=0), marginalization gate. A.3 level-table
  master formula eq:levelmaster (slot tuples (s,m,x,e,r), lambda
  label factors, assembly convolution, /c! after ordered
  accumulation; FL_p closed formula eq:flpclosed). A.4 tree-of-towers
  evaluator: W(sz,mk,e,depth) node states keyed by exit signature
  fvec (= minimum-exit-level histogram), eq:ttW + eq:ttchild
  (compatibility bracket g_j = [a_j>0], lifts L(t_j,a_j,b_j) with
  a_j = sum fvec[<depth], b_j = fvec[depth]), eq:sccore top level,
  J!-division note. A.5 shell-chain evaluator: shapes
  (kappa_i, gamma_i), pools p_i = c + suffix gammas, eq:fmmmaster
  (multinomial x FS(c) x prod cone/limbo/portal-hit factors from the
  SSD/DS refined DAG tables). A.6 equivariant exit tables E^eq/F^rho
  written out with kappa kernels + fix formulas for S-down/R-down.
- MAIN TEXT: abstract 578w -> ~290w; two-color telescoping recurrence
  DISPLAYED in thm:twocolor (B-tilde/D-tilde tables, kernel
  2^{v'(k_u-k_u')} = unmarked-headers-only); prop:domred proof now a
  full topological induction (z included, dom(v) cap C subset {v}
  invariant, both directions); thm:labeledsys arithmetic vs bit
  complexity (O(n^7 M(n^2))); terminology fixed (closed functional
  system / exact all-orders algorithm / computed through n=k,
  stated in sec:ledger); ledger rows point to App refs, caption
  defines StAlg as "exact algorithm: structural reduction proved,
  specified in appendix, cross-validated"; validation sentences moved
  out of cert:fmm/prop:closedtables/prop:ffdp proofs into Validation
  paragraphs; subsec:focus retitled "exact multi-marked tables".
- TERM APPENDIX CUT 88.8KB -> 19.7KB: gen_appendix_terms.py rewritten
  (260-char OEIS DATA windows, >=4 terms; 6 unrestricted CFG baseline
  families dropped from the paper; R_s + N_j triangles kept in full
  through m=10); NEW enum_paper/sequence_data.json (all 37 families,
  full depth, machine-readable, shipped). PDF 60pp -> 51pp, 0 errors /
  0 undefined refs / 0 overfull, 991,532 bytes.
- NATIVE BURNSIDE SCANS (the user's C/GMP directive): burn_scan.c
  (n<=8, uint64 masks) + burn_scan9.c (n<=9, __uint128_t, stride-9
  bits) + burn_combine.py — OpenMP weighted-orbit DFS with task
  parallelism (depth-3 cutoff), bitmask Kosaraju SCC oracles for
  strong/SEM/UEE. Validated: n=6 class-by-class == Python
  _burnside_class_data, n=7 endpoints 7444/78 == recorded proposal
  terms, burn_scan9 == burn_scan PART-identical at n=7,8. RESULT
  n=8 in 100s on dfe3 (Python projection: DAYS): unlabeled
  all_valid(8)=74085, uee(8)=267 (loopy 17564850 / 54154), witnesses
  zero in every class. Seeded in count_nonisomorphic_by_burnside._big;
  proposals unlabeled_strong_all_valid / _uee extended to 8 terms.
  n=9 scan RUNNING in screen burn9c on dfe3 (last class 2,1^7,
  multi-hour; combiner chained -> COMBINE-DONE in burn9c.log); the
  Python burn8 screen kept as full independent confirmation; sc12 +
  sc2probe kept in Python (bigint tower grammar port judged
  high-risk, reviewer explicitly says native rewrite not required
  for validity).
- ARTIFACT: _TT_DIST_BIG[7]/[8] seeded (paper values) => quick tier
  0.1s in BOTH variants (reviewer's slim-package hang fixed;
  verified by extracting rfge_supplement_slim.zip fresh and running
  there); NEW entry point python -m rfg_enum.verification <tier>
  (no runpy double-import warning); ALL generating sources shipped
  in probes/ (flat_tables.c, flat7_sweep.c, sc_closed.py,
  deg6_sweep.py, deg6_sweep_s.py, burn_scan.c, burn_scan9.c,
  burn_combine.py) and PROVENANCE.md rows point at them (no more
  "git history"); zips renamed rfge_supplement_slim.zip (1.3MB, 45
  files) / rfge_supplement_full.zip (34.6MB, 46 files), old
  rfge_supplement.zip removed; README rewritten (honest tier
  timings, native-kernel policy, sequence_data.json).
- SUITE: 107/107 PASS in 269s after all core.py edits.
- FOLLOW-UP when burn9c lands: extend the two unlabeled proposals to
  9 terms (seed n=9 in _big + PROVENANCE row), regenerate appendix +
  PDF + zips. User decisions still open: paper split (reviewer now
  says not mandatory), archive/DOI for the zips, commits, OEIS
  submissions.

### 14.22 Third referee round: minor revision -> accept (2026-07-16)

Verdict: "Minor revision, followed by acceptance." Q1-caliber;
"specialist breakthrough or landmark contribution in flow-graph
enumeration and rerooting structure." Readiness 9/10. All items
addressed same day:

- LEMMA 9.10 (lem:sinkdel) WAS FALSE AS STATED (referee found the
  directed-triangle counterexample: unique in/out edges but D'-r not
  strong). Fixed: hypothesis "D'-r strongly connected" added, proof
  rewritten (strongness justifies the edge-deletion reachability),
  counterexample recorded in the proof. Both use sites already
  satisfied the hypothesis (prop:phiclosed assumes it; thm:edgebound's
  B_i is strong by def:seseblock -- now cited explicitly). No
  downstream value affected.
- A.6 equivariant-exit notation was ill-typed (mu treated as
  containing the exit cell). Fixed with \bar\mu = \mu ⊎ {1_e},
  F^rho indexed by V containing 1_e, fix_{R↓} display corrected.
- Prop 10.6 (prop:fmmdag): SS/MS/SMS recurrences now DISPLAYED
  (SS peel, sh^bullet marked kernel, MS two-case align with shifted
  arguments, SMS described exactly); transcribed from _fmm_ssd/
  _fmm_msk3/_fmm_ssmsk3.
- A.4 tree-of-towers: lambda label factor now explicit
  (binom(sz-mk, sing+1-e) binom(mk-e, sigma) (sing+1)^{1-e});
  placeholder-dot binomials replaced by F_j/M_j sequential pools.
- PROVENANCE.md: _SC_DEGS6 total corrected (5,306,624 = SC(6);
  2,093,306,860 is SC(7)); the same row's "R_2(6)=11215157605" was
  actually R_2(7) (verified live) -- both fixed; _TT_DIST_BIG[7]/[8]
  row now states precisely what recomputes live (R_2(7), R_6(7))
  vs what is loaded+constrained (the distributions; delete the seeds
  to recompute).
- checks=107 no longer hard-coded: verify_graph_enum counts its PASS
  lines and returns the number; tiers report the measured count
  (measured = 107 exactly, 268.4s). README/docstring updated
  (standard tier "~5-30 min depending on single-core speed", PASS
  lines are the progress markers).
- b-files now SHIP: write_oeis_bfiles -> enum_paper/bfiles/ (37
  files), make_supplement.py bundles them; the manuscript's
  "sequence_data.json and b-files" sentence is now true.
- PDF rebuilt: 52 pages (was 51; +1 from the new displays), 0 err /
  0 undef / 0 overfull (one 62pt overfull in the MS align fixed by
  shifted-argument form). NOTE: latexmk broken locally (no perl);
  use pdflatex + bibtex directly.
- Zips rebuilt: slim 1.3 MB / 82 files, full 34.7 MB / 83 files
  (+37 b-files each). quick tier 0.1s / 11 checks.
- burn9c STILL RUNNING (final class 2,1^7). Same follow-up as 14.21
  when it lands. Open user decisions unchanged (archive/DOI, commits,
  OEIS submissions).

## 14.23 Final preflight: lem:retattach proof gap fixed -> SUBMIT (2026-07-16)

Referee final preflight verdict: "Almost" -> after one local proof
correction, "yes: submit it; another full review cycle is not
warranted". Expected recommendation now minor-revision-or-accept.
Everything from 14.22 confirmed resolved (manifest 83/83 SHA-256 OK,
uploaded TeX byte-identical, b-files present, provenance corrected,
quick 11 checks 1.4s / seeded 12 checks pass).

One NEW local proof-text defect found (theorem TRUE, one sentence
FALSE): lem:retattach (return attachment, Lemma 9.11) off-chain case
claimed "u escapes to h inside K_u u {h}, which avoids x, so again
nothing changes". False: off-chain x can be a DESCENDANT of u (x in
K_u) -- cycle h->u->x->h with r attached at u is the witness (every
u-to-h path passes x; also S'_x can strictly grow: S_x={h} but
S'_x={h,u,r}).

Fix applied (referee's prescription, adapted to our labels): x off
u's chain => x does not dominate u => h-to-u path avoiding x + u->r->h
places u,r in S'_x; cone K_x UNCHANGED (u not in K_x); S_x subset
S'_x always (S_x strong in D'-x, contains h); entries of S'_x remain
escape edges of K_x and neither new edge is one (senders u,r outside
K_x); those are the D-escapes, sharing single target rt(K_x) in S_x
subset S'_x (lem:flatsem). Growth example embedded in the proof.
(Referee's "Lemma 9.3" = lem:flatsem in our labels.)

Machine verification: scratchpad retattach_probe.py replays the
referee's exhaustive check on all flat everywhere-valid D through 5
vertices: pairs=8534 (exact match with referee), ZERO lemma failures,
old parenthetical fails in 8776 (D,u,x) triples (referee's 4204 was
per-pair), component grew in 19612 triples; ALL new proof claims
(cone unchanged / S_x containment / entries = D-escapes with target
rt(K_x)) hold with zero exceptions. ALL-OK.

PDF rebuilt 53 pages (was 52; +1 from expanded proof), 0 err / 0
undef / 0 overfull / 0 underfull (pdflatex+bibtex; latexmk still
broken locally). Zips rebuilt: slim 1.3 MB / 82 files, full 34.7 MB
/ 83 files. No formulas, data, or code changed -- proof text only.

Status: SUBMISSION-READY per referee. burn9c STILL RUNNING (final
class 2,1^7); same landing follow-up as 14.21. Open user decisions:
archive/DOI, git commits, OEIS submissions.

## 14.24 RED paper referee round 1 (major revision) — full response (2026-07-16)

Referee verdict: major revision / weak reject. Three blockers: (1) central
clear-and-recompute lemma only a proof sketch; (2) Prop 5.1 complexity
accounting incorrect; (3) multi-source semantics without one formal object.
Plus artifact/packaging defects. ALL ADDRESSED THIS SESSION:

**Blocker 3 — formal semantics (Sec 2.1 rewritten).** Definition
[Configuration]: virtual root gamma, jungle J = DFS spanning tree of the
augmented graph G_gamma = (V u {gamma}, E u E_J); virtual edges = tree edges
out of gamma; conventions: classification jungle-relative, predecessors REAL
only (collapse reads only E), dominance AUGMENTED (pred_gamma includes
virtual edges; no predecessor-free case). Definition [J-reducibility] named
as property of the pair. Fixed vertex set / single-edge update model stated.
NEW Lemma delmono: on reachable states deletions are NEVER rejected
(dominance-monotonicity via the Hecht-Ullman characterization) => the
"compiler cannot refuse a deletion" concern is confined to multi-source
states, where the fallback is the companion irreducible algorithm
(loopCounts delegation) and canonicalization is discussed. Machine-checked:
145,404 reachable deletions, independent dominance-based checker, zero
violations.

**Blocker 1 — full proof (new subsec "The re-hang repair").** Sketch
replaced by five lemmas: [Rigidity] (D2 containment + subtree downward
closure => root paths outside M identical in J and J'); [Candidate
completeness] (body-level, minimal-counterexample induction over reverse
J'-preorder; lost-back-edge case proved by a STOP-POINT CHASE — a single
chain walk CAN stop strictly below h at a moved stop point, each such stop
point is walked in turn, and a non-moved stop point below h contradicts the
loss via rigidity; my first draft of this proof had the same class of gap
the referee found in the enum paper); [Overlay invariant] (O1 chains
strictly J'-ancestor-increasing, O2 no chain passes A / overlay entries =
processed candidates, O3 findLoopHead = collapse representative; corollary:
the seed admissibility filter is provably vacuous post-clearing = defensive
assert); [Order commutation] (phase-a reverse preorder + per-chain phase-b
== global reverse preorder: duplicate visits are no-ops via the eff!=h seed
filter; late descendants re-derive their bodies and the COMMIT-LOG ORDER
makes the descendant's record overwrite the ancestor's on interior members —
member-level absorption equals group absorption because escape validation
is against fixed subtrees); [Clear-and-recompute RESTATED honestly]: repair
reproduces C' exactly at candidates, leaves non-candidates at their
pre-op loops whose only deviation from C' is the updated edge's own closure
contribution, supplied by the insertion extension / deletion dispatch
(the old statement overclaimed "yields exactly the forest"). Contract D2
STRENGTHENED with the insertion half: changed-parent set contained in
post-repair T_J'(y) for adopting insertions (pre-deletion T_J(y) for
deletions), parents outside M unchanged; SPECLNF sec 12 reconciled
(old warning = outside PRE-update T(y); containment is in the NEW T(y)).
thm:forward restated under accepted/rejected semantics with exact rejection
characterization; thm:inc case-analysis contradiction fixed (in-subtree
cross edges CAN extend a loop; no body-invariance claimed; rejection-guard
soundness argued via R2 representative lifting).

**Machine verification (scratchpad red_proof_probe.py).** Replays EVERY
labeled digraph on fixed V, n<=4 + mask 0 (66,064 graphs, 1,010,448 ops,
per-op oracle) through dfs.py+lnf_red.py with instrumented repair:
D2/rigidity asserted around every DFS call both directions; O1/O2 at every
one of 571,864 repairs; filter vacuity confirmed (never excludes); 1,792
duplicate phase-b visits all no-ops; ORDER COMMUTATION cross-run (global
reverse preorder variant vs per-chain: identical verdict/overlay/applied
map/demotes on all 571,864); 24,512 lost-back completeness checks (target
always in A); change-confinement (changed headers subset K u endpoint
chains u endpoints); 42,800 rejections restored bit-for-bit. ALL-OK, ~53s.
Re-run after the ancX set change: ALL-OK.

**Blocker 2 — complexity (Sec 5 rewritten).** Structural parameters (delta,
M, A, K, bodies, d) replacing "work performed"; Prop [Per-update cost,
itemized] charges: clearing sweep O(n d) NOT O(n) (lift climbs chains);
candidate sort |K| log |K|; seed scans and closures with the O(d) climb
factor; deletion dispatch E(W_disp) d + B (B = the all(any(...))
worklist x wl ancestor-test product, <= n^2 d^2); S = O(n) for EVERY probed
insertion (not just restructuring) + tree deletions. ancX FIXED in code
(list -> set, lnf_red.py) and pseudocode: common-header scan now O(d) not
O(d^2). Corollary [Coarse worst case] O(m d^2 + n^2 d^2 + n log n) + Delta
— explicitly WORSE than offline recompute, stated plainly with the
recomputation-is-trivially-dynamic framing. Prop [Change-bounded paths]:
fast paths O(d + indeg(h)); back-edge insertion/cross extension
O((1+E(delta)) d) — genuinely change-bounded up to factor d by lem:term
(collected set == delta). Non-change-bounded paths enumerated plainly.

**Experiments/artifact.** exhaustive_small.py: FIXED vertex set, mask 0
included, check_d2 per op (shrink_driver gains fixed_vertices/check_d2 and
a deletion-rejection NECESSITY cross-check; _red_seq_add/_red_seq_rem gain
REJECTION_CROSSCHECK both directions — false positive raises). N.B.
lnf_all star-import drops underscore names: shrink_driver imports
lnf_verify directly (first server run failed on this; fixed).
bench_red_local.py: edit-distribution SWEEP (back edges at start/middle/
end/random with body 8, outer back edge body n, tree-restructure toggle
kept reachable via skip edge — accepted by lem:delmono), mean +- std, env
info. RESULT (local machine, Win11/CPython 3.14.5/Raptor Lake): body-8
toggles 8-28x (plateau ~25x), outer 7-10x, tree-restructure 0.2-0.7x
(SLOWER than recompute, degrading with n). THE OLD "THREE ORDERS OF
MAGNITUDE AT n=6400" DOES NOT REPRODUCE under the probing pipeline (the
O(n) snapshot per probed insertion caps the gap) — RETRACTED in the paper
explicitly, replaced by Table 2 (the referee's suspicion was correct).
bench_red_realcfg.py: entry-vertex caveat measured and reported (13/200
fully reachable, 187 multi-source disassembly graphs), buckets split by
class with mean +- std (reachable <50: 5.9x /3 CFGs; 50-200: 11.8x /1;
multi <50: 4.5x /67; 50-200: 7.7x /17); counts reproduce (9,426 acc / 8
rej / 5,085 per-op). LICENSE (MIT, existing file) added to artifact
manifest; README template: license + source repository URL
(github.com/GregoryMorse/dyngraph) + full-corpus location named.

**Paper additions.** Availability paragraph (repo URL + artifact);
Environment & methodology paragraph; Table 1 verification suites; Table 2
local sweep; Table 3 real CFGs; WORKED RE-HANG FIGURE (fig:rehang, tikz,
5-vertex loop-shrink example VERIFIED against the code); companion-counting
section reduced to one paragraph inside experiments; dominance section
compressed to one paragraph (prop:dom folded into prose); novelty sharpened
per referee ("first NON-RECOMPUTATIONAL maintenance of the Tarjan/Havlak
forest under adversarial single-edge updates; localized repair relative to
a maintained dynamic DFS jungle"); broken refs (ef{sec:experiments}) fixed.
LATEX LANDMINE FOUND: usepackage{program} sets catcode of | to MATH SHIFT
— every |x| in the paper was silently typeset as math-toggles, and any
new $...|...$ errored; package unused, REMOVED. PDF: 31 pages, 0 err /
0 undef / 0 overfull / 0 underfull.

**Server (dfe3): screen redsuite** = full run_red_artifact.py --big
(exhaustive_small green incl. new checks; noniso n<=4 green; n=5 --big +
labeled_red n=6 in flight at session-report time; ordered/interleaved
counts reproduce exactly). Artifact zips NOT regenerated: the packaging
certificate requires a committed tree — git commits remain the user's
call. burn9c (enum paper) still on final class 2,1^7.

## 14.25 RED paper referee round 2 (focused major revision) — full response (2026-07-16)

Round-2 verdict: implementation evidence "exceptionally strong", model
coherent, complexity honest; remaining blockers concentrated in the proof
layer. All eight required items addressed the same day:

1. **O2 was formally false as written** ("no effective chain passes through
   an element of A" — yet collapse(h,·) writes eff(v) <- h with h in A).
   Restated by separating COMMITTED links (pre-update header map) from
   OVERLAY links (eff writes during repair): no chain reaches an element of
   A through a committed link; an affected header occurs on a chain only as
   the target of an overlay link written by its OWN collapse; every overlay
   link points to a candidate whose collapse has begun (partial writes
   queried only by its own closure). Proof rewritten: the two link kinds
   evolve separately; O3 now explicitly DERIVED from O1+O2 (any affected
   header encountered certifies freshly reconstructed membership; committed
   links belong to headers outside A, valid by rigidity + affected(i)).
   Seed-scan corollary intact; lem:order/lem:repair uses re-checked.
2. **lem:rigid(i) over-claimed**: D1–D3 fix parents outside M but allow
   sibling-subtree renumbering, so forward-vs-cross is NOT preserved.
   Weakened to the tree/back/non-back trichotomy — the only distinction the
   construction reads (back = ancestry, tree = parenthood, rest uniform
   non-back); explicit disclaimer added; proof's "relative order of disjoint
   subtrees preserved" claim REMOVED. Downstream "classification" wording in
   lem:affected updated to back/non-back status. Backend genericity kept
   (referee's recommended resolution).
3. **Candidate completeness expanded** to the requested explicit structure:
   induction order (simultaneous induction with lem:repair, well-founded,
   each stage reads only earlier stages of either half — circularity
   dispelled); read region T_J(h)=T_J'(h) (gain => phase-b candidate via
   rigid(ii); loss of a read vertex => h in A via R3-no-abort + stop-point
   chase); representative partition rho_t agreement; seed-set equality;
   predecessor-relation equality; least-fixed-point argument. Matching
   cross-ref added in lem:repair's induction.
4. 261,558 -> 261,560 in the conclusion (Table-1 total 263,558 was right).
5. "After every single operation" qualified EVERYWHERE (abstract,
   contributions, conclusion): per-op on synthetic+exhaustive suites; real
   CFGs per-op <=40 vertices, final-state beyond.
6. Abstract claims softened per referee wording: locality -> "confined to a
   precisely characterized region induced by the DFS repair and the affected
   loop-header chains"; final sentence -> "practical for update workloads
   dominated by local, non-restructuring changes".
7. B notation split: B_tests (count, bounded by sum over <=d levels) vs
   B = O(B_tests * d) (charged time); cor:worst restated B_tests <= n^2 d.
8. **MorseEnum2026 stable identity**: companion PDF now BUNDLED in the red
   zip as companion_enumeration.pdf (manifest 3-tuple arcname support added
   to make_lnf_artifact_common.build); bib note points at the bundled copy +
   repository. arXiv/DOI remains the user's call.
9. **Certified transcripts packaged**: new lnf_audit/logs/ with
   bench_red_local.log (Table 2, Windows/CPython 3.14.5 transcript),
   bench_red_realcfg.log (Table 3, full 200-CFG corpus), README.md
   (command/platform/code-state/final-counts provenance), and
   run_red_artifact_big.log (server dfe3 full --big transcript — pending the
   in-flight run; builder REFUSES to package until it lands). Table 2
   caption now names the packaged transcript. README overclaim fixed:
   "everything needed" -> self-contained fast tiers vs log-certified
   multi-hour tiers + full-corpus runs (scope_note parameter).
10. **Lemma dependency figure** (fig:lemdeps, tikz) added at the head of the
   repair subsection with a roadmap paragraph; dashed edge = the
   simultaneous induction.

PDF: 33 pages, 0 err / 0 undef-ref / 0 undef-cite / 0 overfull. Monitor
bi32n2xhq watches redsuite completion (then: verify counts, commit, rebuild
zips) and burn9c. No algorithm/code changes this round — proof text,
claims, and packaging only.

## 14.26 RED paper referee round 3 (O2 still false: lift links) — full response (2026-07-16)

Round-3 verdict: still major revision — the round-2 O2 misdescribed the overlay
(claimed "no overlay links after clearing" and "overlay links written only by
collapse"; both false — the clearing pass writes LIFT records, lnf_red.py:86-91).
Referee confirms no evidence of implementation error; all artifact evidence
re-validated (byte-identical zip). Fix list and resolutions:

1. **O2 rewritten with THREE link classes** (lem:overlay): committed link
   (unoverridden pre-update map; target outside A, proper J'-ancestor), LIFT
   link (clearing pass; target = first committed-chain element outside A that
   is a proper J'-ancestor, or NONE), collapse link (written by a collapse
   whose closure has COMPLETED and validated; target = the candidate). Chains
   reach affected headers only via completed collapse links. Proof split into
   Base case (end of clearing) / Preservation / O3. "Collapse has begun +
   partial writes" WRONG and removed: collapse writes nothing until worklist
   terminates + validations pass (lnf_red.py:41), so queries during collection
   see the invariant verbatim — referee's stronger fact adopted.
2. **NONE vs virtual root reconciled**: findLoopHead pseudocode guard changed
   to explicit `eff(xs) != NONE && !isAncestor(eff(xs), head)` (referee's
   preferred form); paragraph after the algorithm proves equivalence with the
   implementation's gamma-sentinel guard (NONE = vertex 0 = virtual root,
   dfs.py:256; isAncestor(gamma,.) identically true). Pseudocode = spec,
   sentinel = licensed convenience.
3. **Candidate completeness (i) weakened + (ii) operator invariance**: (i) now
   claims ONLY back edges into h unchanged, with explicit disclaimer (edges
   with endpoint in a moved nested group CAN flip). (ii) rewrote "Predecessor
   relation" into "Read vertices" (every read vertex's committed chain reaches
   h; retains unaffected valid header strictly below h via stop-point chase;
   rho_t = rho'_t on reads) + "Reclassified edges are neutral" (r_w's
   repaired-state link is exactly h — chain cannot skip h; flip to back =>
   g gained back edge => g in K (part (i) gained-edge argument at g) => w's
   group absorbed into g's group at earlier stage; flip to non-back => extra
   contribution is r_w, a direct member already present). Least-fixed-point
   paragraph adjusted: steps identical or contribute already-present elements.
   R3->R1 attribution fixed (J-reducibility from R1, not R3) in read region
   AND read-vertices paragraphs.
4. **Sec 3.2 bullets fixed**: "back edges are the only updates that can create
   or enlarge" (contradicted by cross-extension + tree cases) replaced by
   5-bullet jungle-relative version per referee wording (back seeds, cross
   from ancestor enlarges via closure, tree updates act indirectly via
   reclassification), citing thm:forward.
5. **Artifact staleness gate**: make_lnf_artifact_common.build() now refuses
   to package any PDF older than its sibling .tex (referee's item 6 was a
   stale zip — artifact(4) byte-identical to (3) because rebuild is
   deliberately blocked on the server redsuite transcript; gate prevents the
   failure mode permanently).

PDF: 34pp, 0 errors / 0 undefined refs / 0 undefined cites / 0 overfull
(11 cosmetic scit font warnings pre-existing). fig:lemdeps unchanged (overlay
O3 gloss still cites affected(ii) via the simultaneous induction). Server
redsuite --big transcript still in flight (monitor bi32n2xhq) — remains VALID:
all round-3 changes are manuscript/packaging only; implementation untouched.
Zips rebuild after the transcript lands.

## 14.27 IRRED paper referee round 1 (reject-and-resubmit) — structural response (2026-07-16)

Referee verdict: "do not submit yet" — central algorithm unproved (O1-O6 +
Lemma R), advertised O(n+m)/Theta(n^2) complexity FALSE (dk^2 record-
inheritance family => R = Theta(nm), single update Omega(|Delta R|)),
multi-source derived-view theorem FALSE (3-vertex witness: root 1 isolated +
2<->3; virtual parent is not an entry), spec imprecise, artifact broken
(rfg_enum missing from zip => graph_enum unimportable; stale totals; sample
universe not frozen; runner defaults != paper view totals). This session
addressed everything EXCEPT the O2-O6/exactness proofs (research program;
see below):

1. COMPLEXITY REWRITTEN: R = sum_h sum_v |E_h(v)| representation parameter;
   prop:space Theta(n+m+R), R = O(nm) tight via the referee's d,k family
   (proved in-paper); update time Omega(|Delta R|), coarse upper
   O(n+m+R_before+R_after); explicit retraction sentence. NEW
   lnf_audit/probe_reentry_family.py reproduces the referee's numbers
   DIGIT-FOR-DIGIT (R = dk^2: 1,000/8,000/27,000/64,000/216,000; residual
   2k; single insertion (v_k,s_1) re-hangs source chain; post-states
   oracle-verified) and shows update SLOWER than recompute (0.6-56.7ms vs
   0.1-1.6ms) — measured table in paper.
2. VIEWS RESTRICTED to reachable states: scope paragraph w/ the 3-vertex
   witness (Steensgaard entry set empty — virtual edges are not real);
   thm:scc/thm:entries gained the hypothesis; thm:scc proof entry-step
   fixed (real tree parent or m = r); dominators section retitled
   "Exploratory" + excluded from contributions (explicit paragraph).
3. STALE TOTALS: 66,061->66,064 graphs, 263,552->263,558 replays,
   261,558->261,560 (n=4), 65,535->65,536; replay-vs-operation defined in
   tab:suites caption (replay of m-edge graph = 2m checked ops);
   "what exhaustive does NOT cover" paragraph (not update histories/orders/
   jungles).
4. STATUS DISCIPLINE: abstract + upfront paragraph now say cross-into-loop
   is OPEN (O3/O5); cor:noop got a real proof (never-read argument: a
   non-back edge is read only via a member target => H[y] != NONE);
   tab:cases = per-case dispatch/state/status table; novelty phrasing
   narrowed ("first known to us, Havlak-style, jungle-relative, NOT 'first
   dynamic LNF' broadly").
5. SPEC: unpropagateIrreducible rewritten w/ explicit evict variant guard
   (loopHeaders[findLoopHead(v,h)] != h stop = record genuinely internal);
   Phase-4 eviction sweep full pseudocode (worklist from x, lift past
   corrected, unpropagate-evict); notation table.
6. LEMMA R UPGRADE: contract gained D3' (insertion half: changed parents
   subset of POST-repair T(y) — the red companion's validated D2-ins);
   insertion-side interface gap CLOSED; containment strategy = stop-point
   chase transfer (stated, not claimed); deletion containment stays proved.
7. SCOPE: enum section trimmed to corpus-generation description, counting
   theory -> MorseEnum2026 cite (tab:oeis/recurrences/Robinson identities
   REMOVED — they live in the enum companion); contribution list updated.
8. RELATED WORK: direct Fritz2018Waddle/Fritz2018EdgeDeletion cites;
   GeorgiadisICALP2016 ("Incremental 2-Edge-Connectivity in Directed
   Graphs" — verified exact title/quotes from the PDF) explicitly BYPASSED
   LNFs because dynamic DFS was open => independent evidence of novelty;
   "no earlier preliminary versions" sentence.
9. ARTIFACT: rfg_enum ADDED TO BOTH MANIFESTS via shared RFG_ENUM list
   (minus the 396MB ffd_asm_tables.json — all cache loads are
   existence-guarded); companion PDF bundled in irred zip too; irred
   SCOPE_NOTE; FROZEN real-CFG sample (lnf_audit/samples/
   irred_realcfg_sample.tsv, sha256+relpath, canonical flavor = tracked
   *_sanitized dirs, flavor fallback for raw; driver REFUSES partial
   corpus; --resample regenerates) + samples/README.md provenance;
   NEW FROZEN NUMBERS: 80 CFGs, 4,196 ins, 1,685 per-op, 1 irr CFG,
   buckets 4.0x/17.8x/18.1x (log packaged; CPython 3.14.5); rarity claim
   REPLACED by sample-sensitivity statement (daemons-only universe: 15/80
   irr — measured, matches referee's 14/80); runner views tier: default
   30x200 (5,250 states, 49.46%) printed + --big = paper 100x300 24,910
   states 54.8% — BOTH quoted in obs:rate.
10. PDF 21pp 0 errors/0 overfull/0 undefined. REMAINING (next sessions):
   O1/O4 record-exactness proofs (near-term: mirror thm:forward),
   O2/O3/O5/O6 + re-collapse exactness (the research core — transfer the
   red paper's five-lemma machinery to records), worked insertion/deletion
   trace figures + reentry-inheritance diagram, R-growth memory
   measurements, public commit reachability (push = user's call).

## 14.28 ENUM paper repo cleanup: rfg_enum tooling consolidated, artifacts/ tracked (2026-07-16)

1. biblio.bib: MorseKozsikLNF2026 "Companion manuscript" stub replaced in
   place by the arXiv entry morse2026fullydynamicmaintenanceloop
   (eprint 2604.13664, cs.DS); both \cite keys updated in the tex.
2. enum_paper/ tooling moved into the tracked package: rfg_enum/
   gen_appendix_terms.py, rfg_enum/make_supplement.py,
   rfg_enum/sequence_data.json, rfg_enum/bfiles/ (bfiles gitignored;
   bundled in the zips; write_oeis_bfiles default now rfg_enum/bfiles).
3. Zips moved to tracked artifacts/rfge_supplement_{slim,full}.zip
   (land on GitHub); make_supplement.py outputs there, gained the
   PDF-staleness gate, drops the scripts from the PAPER list (they are
   swept up by the rfg_enum/*.py glob), ships sequence_data.json under
   rfg_enum/ and b-files under rfg_enum/bfiles/.
4. Paper code-availability language: "accompanying artifact"/"supplement"
   replaced everywhere by the public repository
   https://github.com/GregoryMorse/dyngraph (package rfg_enum/) and the
   two artifacts/ zip paths -- it is NOT a paper-included supplement for
   now. Sec. "trust levels" + ledger paragraph + acknowledgments carry
   the URL; appendix generator wording updated (repository's
   rfg_enum/sequence_data.json and b-files); appendix_algorithms
   "artifact" -> rfg_enum package. appendix_terms.tex + sequence_data.json
   regenerated; PDF rebuilt (pdflatex+bibtex, no perl); both zips rebuilt
   into artifacts/ and committed.

## 14.28 IRRED referee round 2 — proof program begun + all falsifiable items fixed (2026-07-16)

Referee round 2: still reject-and-resubmit; found the round-1 replacement
upper bound O(n+m+R_before+R_after) FALSE (propagate inheritance rescans
inner records per external edge: p,q family, Theta(pq) examinations),
forward-theorem/status-table CONTRADICTION, noncanonicity witness families
SWAPPED vs stated DFS orders, D1/Def-2.2 literally incompatible with
multi-source model, D3-prime only checked in red pipeline, runner exits
nonzero on bundled subset (frozen sample 77/80 missing), missing negative
tests + probes in runner, views "across all suites" false, 32/32 row
wrong, ~10^6 figure unreproducible, entry-set abstract wording, dominator
"localization principle" unstated. User directive: PROVE EVERYTHING.

MATHEMATICS (the real advance this round):
- **lem:recid (Record Identity, PROVED)**: E_h(u) = {w : (w,u) in E, w not
  in T(h)} for u in TB(h)\{h}, nothing else; irreducible iff nonempty.
  Proof: rep-in-subtree iff vertex-in-subtree + edges-from-outside are
  never back/self (subseteq); chain induction u < h_1 < ... < h_k = h with
  direct recording at h_1 and inheritance at each step (supseteq).
  Def:collapse inheritance clause made UNCONDITIONAL (wording bug: was
  attached to the recording branch). Verified against witness data + both
  probe families.
- **cor:collapsed (PROVED)**: pred(f) + records of f = exactly the group's
  in-edges from outside T(f) — records replace Tarjan union-find pred
  merging; THE design principle, now a theorem.
- **thm:forward EXTENDED & PROVED (O1/O4 DISCHARGED)**: prefix C = chain
  headers with x notin T(h); (i) bodies unchanged (old proof), (ii) record
  delta = exactly +/-x in E_h(y) on C with promotion/demotion iff
  nonempty/empty (via recid), (iii) propagate/unpropagate walks commit
  exactly that (guard = C membership; early-return can't fire on fresh
  edge; inheritance copy is a no-op by recid; False-variant overshoot
  no-ops above C). Contradiction resolved the STRONG way.
- **O2/O3/O5/O6 now FORMAL conjectures** (obl:o2..o6): precondition I1-I4
  + edge class + D2-unchanged jungle; postcondition I1-I4 on new config
  (pins everything via I1/recid); exact affected-set containment (y +
  chain suffix) + delta characterization per case; termination claimed.
- **Lemma R SPLIT into R1-R5** (subsec:lemmaR2): R1 insertion containment
  (open; D3-prime + chase strategy), R2 = thm:scan (PROVED), R3 detach
  exactness, R4 re-collapse exactness (partial-climb), R5 eviction
  exactness (all open, formally stated).

COMPLEXITY: upper bound REMOVED (explicitly retracted in-paper);
decomposition into X_rec/X_chain/X_path/X_pred/X_scan work parameters;
prop:rescan (X_rec = Theta(pq) exceeds n+m+R) PROVED + measured; NEW
lnf_audit/probe_propagate_family.py reproduces referee family EXACTLY
(n=45/85/165/325/645, m=86..1286, examinations pq = 400..102,400;
propagate_stats counter added to lnf_irred.py both propogate copies —
behavior-neutral, model_boundary green).

MODEL: def:jungle (G^gamma, E_gamma, DFS-like no-forward-cross) ported
from red paper; D1 restated over jungle; def:collapse fixed to jungle; backend
paragraph = published algorithm run on augmented graph.

D3-PRIME VALIDATION GAP CLOSED: shrink_driver _check_d2 now runs in BOTH
pipelines (insertion adopted-subtree check + deletion moved-set check in
irr mode too — LNF-independent, parents-only); exhaustive_small
check_d2=True unconditionally; FULL n<=4 suite green with it: 66,064
graphs / 263,558 replays / 0 failures (quoted in paper contract section).

NEW lnf_audit/negative_checks.py: 10 seeded corruptions, each must be
rejected (structural checker) or caught (oracle comparison) — ALL PASS;
paper experimental section now names it with the corruption list.

NONCANONICITY THEOREM FIXED: families were indeed swapped (verified by
computation: visit-2-first => inner {3,4} w/ E_3={4:{2}}, E_2={3:{1}};
visit-3-first => inner {2,4}); proof now fully explicit (both trees,
forests, entry sets, and merge failures: dom(E) sets {3} vs {4} resp.
{2} vs {4} DISJOINT so common-entry rule fires nowhere, side condition
never consulted).

CLAIMS: abstract per-op vs final-state distinction for real CFGs; views
"across all suites" -> dedicated suite w/ both tiers; 32/32 row = exact
battery (n=20, 2x2x8); ~10^6 replaced by table reference (also in
conclusion); entry-set wording = {m} + dom(E_m) w/ pred sets in record;
derivability -> "recoverable ... with dependencies stated exactly";
dominator localization-principle claim REMOVED ("we claim exactly the
verified procedure---nothing more").

RUNNER: real-CFG step now checks frozen_sample_status() and SKIPS CLEANLY
with reproduction instructions when sample incomplete (exit 0); adds
negative_checks + both probe families (default) and 32-battery via
verify_driver subprocess + validate_t1t2(4) (--big); EXTRA/README lists
LaTeX package deps (algorithm/algorithmicx etc. + pdflatex fallback).
probe_propagate_family + negative_checks added to irred manifest.

PDF 25pp 0/0/0/0. REMAINING (need more rounds — told user): O2/O3 proofs
(closure identity via cor:collapsed + red lem:term transfer, insertion
side first), O5/O6 (deletion dispatch, hardest), R1 chase + R3/R4/R5
(clear-and-recompute transfer with records), run_irred_artifact_big.log
transcript (local --big run to schedule), stratified irreducible corpus +
entry-node recording in sample manifest, trace/inheritance diagrams,
public push/tag (referee hit unreachable commit again).

## 14.29 Irred proof round A: O2/O3 PROVED (insertion side closed) + def:collapse absorb-branch fix + red/burn transcripts landed (2026-07-16)

MATH (all validated computationally BEFORE writing, per the three-strikes
rule):

DEF:COLLAPSE GAP FOUND AND FIXED: the inheritance clause as previously
written handled recorded re-entries (w',u') of a joining group only for
w' NOTIN T(h) (inherit); a record whose source lies INSIDE T(h) must
ABSORB rho(w') into the closure (the code's loop_preds_actual elif does
exactly this; the literal definition text had no rule). 5-vertex witness:
edges (1,2),(2,3),(3,4),(4,3),(2,5),(5,4),(4,2): inner header 3 carries
E_3(4)={5}; at stage 2 the literal def leaves H(5)=0, code+oracle absorb
H(5)=2. Definition now re-examines records symmetrically to direct edges
(inherit if outside / absorb if inside; recorded edges are never
back/self at enclosing stages). lem:recid + cor:noop survive (cor:noop
wording extended to re-examination reads).

BODY IDENTITY (lem:body, NEW, PROVED): {h} u TB(h) = R_h(G) = {w in T(h):
w reaches h by a path within T(h)}; h header iff R_h != {h}. Proof:
simultaneous strong induction over stages; (<=) tree-path lemma
(rho(w) ~>tree w -> u ~> h; lem:treepath moved up to Sec 2); (>=)
backward path induction: same-group step via inner identity, else edge
exposed as direct read or re-examined record (lem:recid gives existence),
absorb branch fires. Machine-checked: every header of every self-loop-free
labeled digraph n<=4 (4,164 jungle states) — probe_body_identity.py.

INSERTION LOCALIZATION (cor:affected, NEW, PROVED): for non-adopting
e=(x,y): R_h(G') = R_h(G) unless x in T(h) and y in R_h(G), then
R_h(G') = R_h(G) u K_h (backward cone of x in T(h) on G'); only possible
new header is y; record delta = outside-preds of new members + the pair
x in E_h(y) exactly on chain headers with x notin T(h); nothing removed.
Machine-checked n=3 complete (99 pairs) + n=4 seeded sample (1,568 pairs).

CLOSURE TERMINATION (lem:kappa, NEW, PROVED): kappa(v)=(post(v),-pre(v))
lex; every push from a pop strictly increases kappa (cor:collapsed reads
have source outside T(v); no-forward-cross (D1) forces disjoint-later or
nested-outer lift; findLoopHead result is ancestor-or-self of source);
re-pops idempotent on H; strong induction along kappa => finite pops. NO
polynomial bound claimed (consistent with cost section). NOTE: isAncestor
is REFLEXIVE => after H[v]=head the rep stabilizes at v (not head) and
already-processed members DO get re-pushed — termination is by the kappa
ranking, not by visited-marking; a naive mutual-cross ping-pong is
impossible because DFS-likeness makes one of any mutual pair back.

THM:O2O3 (NEW, PROVED — the round's core): back-edge insertion (former
O2) and cross-into-loop insertion (former O3) terminate and commit
exactly the cor:affected deltas, restoring I1-I4. Proof: prefix walk on C
= thm:forward(ii) argument (fresh pair, no early return, inheritance scan
no-op, stops at h*); stage induction along the affected chain suffix with
mixed-state invariant (repaired below, pre-state above + eager record
writes each a final-G'-pair, prefix-closure preserved b/c propagate
writes contiguous level-prefixes so early return never skips); per stage:
pops sound (group c= R_head(G') via tree-path argument; head is innermost
by locality of unaffected stages), pops complete (backward path induction
seeded by loopPreds of x resp. of the previous enlarged stage; lem:kappa
guarantees execution), records exact both directions via cor:collapsed +
recid on G', types/counts NONHEADER/SELF->REDUCIBLE at stage start (y
only possible fresh header) + propagate promotion. INSERTION SIDE NOW
FULLY PROVED (self/noop/forward/back/cross all theorems); open: O5/O6
(deletion; mirror localization stated in paper) + R1/R3-R5.

PAPER: def:collapse fixed; lem:body + cor:affected + machine-check note
after cor:collapsed; lem:kappa + thm:o2o3 + discharge paragraph in
Settled cases; obl:o2/obl:o3 conjectures REMOVED (preamble reworded, O5
"Symmetric to O3" -> mirror of thm:o2o3); tab:cases 2 rows proved;
notation table row; abstract/status-paragraph/contributions/experiments/
conclusion all updated ("every insertion case that leaves the DFS
structure unchanged is proved"); O5/O6 open-problem paragraph names the
genuinely-new deletion machinery (surviving-seed recompute, newhead
climb, removals). 29pp 0 err/0 undef refs/0 multiply-defined/0 overfull
(pdflatex+bibtex).

CODE: lnf_audit/probe_body_identity.py NEW (witness + n<=4 identity sweep
+ localization sweeps; 0.8s; --big widens n=4 sample to 1200); wired into
run_irred_artifact.py (new section after negative tests) + irred manifest
+ EXTRA. lnf_irred.py UNTOUCHED (the def fix is manuscript-only; code was
already correct).

TRANSCRIPTS LANDED (both server jobs completed; monitors were re-armed
after a VSCode reload killed them — background monitors do NOT survive
reloads, re-arm on resume):
- redsuite (dfe3, screen): run_red_artifact.py --big COMPLETED ~5.9h; all
  counts digit-exact (46/1,952/261,560; n=5 classes 1,014,416 =>
  4,057,656 replays 7,852s; n=6 labeled 2,274,106 => 9,096,316 replays
  11,554s; 63,208 probed ops; 16/16 regression; graph_enum checks; 0
  failures; real-CFG step skipped there — certified by local
  bench_red_realcfg.log). Every invoked module hashed on dfe3 ==
  git blobs of 37bfd518. Installed as lnf_audit/logs/
  run_red_artifact_big.log + README provenance; red zip rebuilt.
- burn9c (dfe3): burn_scan9 SCAN-DONE n=9 36,394s: all_valid(9)=772,473;
  all_valid_loops(9)=365,302,502; uee(9)=957; uee_loops(9)=392,552;
  uee_not_av=0, av_over_bound=0 all partitions. Enum n=9 follow-up still
  to do (proposals to 9 terms, PROVENANCE, b-files).
- irred --big: old-runner run left to finish (classifier blocked killing
  it — fine, validates pre-probe runner); on completion RELAUNCH with the
  probe-section runner for the packaged transcript, then rebuild irred
  zip (carries the new 29pp manuscript + probe).

## 14.30 Irred proof round B: O5/O6 PROVED (non-adopting side fully closed) + enum n=9 seeds (2026-07-16)

- METHOD (three-strikes discipline held): every deletion-side closed form
  machine-validated BEFORE writing. probe_body_identity.py extended with
  sweep_localization_del (every present non-tree edge deleted from the
  maintained state; raw removal via bind_dec_dfs_lnf, no isolated-node
  cleanup — cleanup renumbers the jungle and broke the first run) +
  check_state_closed (body identity + committed-header closed form
  [innermost tree ancestor whose subtree-local backward reach contains the
  vertex] + record closed form on the post-state) + oracle equality +
  monotonicity (headers only disappear, records only removed) + cone
  containment (leavers within backward cone of x on G-e) + localization
  predicate (same as insertion: x in T(h) and y in R_h(G)). Tiers: n=3
  complete (102 pairs), n=4 seeded 400 (1,372), n=5 seeded 150 (944; NEW
  tier, rng seed 2); --big 1200/400. Coverage counters printed: back
  1,383 / forward 416 / back-cross 619; re-rooted 328, freed 641,
  evicted 1,008. One-off branch_cov.py (scratchpad, not shipped): O6
  branch y==H[x] 997, lifted-rep branch 386, dissolution-demotions 617.
  ALL EXACT, first run after the cleanup fix.
- DELETION DISPATCH UNDERSTANDING (dec_havlak_lnf, lnf_irred.py):
  forward del -> record-only chain walk (thm:forward). Back-cross del
  (O5): record-only unpropagate walk over prefix C (removes pair (x,y),
  demotes on emptying), then common tail at h* with worklist=
  loop_preds(x,h*). Back del (O6): head=y; worklist={x}+lifted preds of
  x's record entries (branch 438, y==H[x]) or {rep of x at y} (branch
  451). COMMON TAIL: wl = surviving seeds (H==head filter); demote
  SELF/NONHEADER iff wl empty (only y can dissolve — only stage losing a
  seed); phase A re-derives head's body; climb = tree-parent walk TO THE
  ROOT recomputing each ancestor stage's seeds (nonheaders skip; offchain
  headers idempotent; chain stages = affected set A); phase B frees
  never-claimed pool members to H=0 with eviction. KEY MECHANISMS: (1)
  loopbody is GLOBAL and monotone -> every rep processed at most once
  across the whole dispatch => termination trivial (no kappa analogue
  needed); (2) claimed reps struck from pool (line 488) => phase B pops
  are exactly loop-free leavers (+ idempotent H=0 reps picked up via
  outside preds — lifts always land on chain tops, never inside groups);
  (3) re-lift `if xprime in loopbody: xprime=find_loop_head(xprime,
  newhead)` lets derivations traverse settled groups through updated
  chain tops; (4) guard line 246 skips record pairs whose entry vertex's
  lift at the original level is unsettled = exactly the
  departure-invalidated records (lem:recid on G'); (5) unpropagate's
  removal condition loopheaders[find_loop_head(v,head)]!=head == "entry
  vertex left the body"; (6) phase-B cone completeness: leaver's backward
  path from x is all-unclaimed (a claimed intermediate would re-derive
  the leaver — contradiction), so the pred-lift cascade reaches every
  stale rep.
- MANUSCRIPT (32pp, 0 err/0 undef refs/0 overfull; 29 scit font warnings
  pre-existing): NEW cor:affecteddel (deletion localization: shrink-only,
  cone containment, dissolution iff last back edge => h=y, removals-only
  record delta, re-attachment closed form via lem:body+I1) replacing the
  mirror sentence; NEW thm:o5o6 (~1.5pp proof: prefix walk / suspect pool
  + single visits / stage exactness innermost-first w/ mixed-state
  invariant / soundness+completeness of claims (mirroring lem:body both
  directions, with the two guard justifications) / climb + off-chain
  idempotence / detachment & cone / records three-removal-sites + no
  additions / wrap-up); machine-check paragraph (2,418 pairs w/ coverage);
  obl:o5+obl:o6 REMOVED; tab:cases both deletion rows proved + caption
  "first eight rows proved"; tab:notation "R1, R3--R5 (O1--O6 and R2
  proved)"; abstract/status/contribs/experiments/conclusion all now
  "every non-adopting update case proved, insertion and deletion alike;
  only tree-restructuring repair (R1, R3-R5) open". Overfull fixes:
  set-comprehension inline atom -> prose; \Fn{removeEdgeDFS} parenthetical.
- ENUM n=9 (burn9c consumed): core.py _big += (9,all_valid)=772473,
  (9,all_valid_loops)=365302502, (9,uee)=957, (9,uee_loops)=392552;
  docstring + both proposal comments (a(9) via burn_scan9.c 128-bit,
  10.1h/128 cores, 3.2e12 masks in transposition class, PART-line
  agreement with 64-bit scan at n=6..8); nterms/bterms 8->9 both
  unlabeled strong families; PROVENANCE.md new n=9 row (36,394s, 29
  non-identity classes, witnesses zero); enum paper sequences section
  "two orders further" + n=9 values + 128-bit note. Regen of
  appendix_terms.tex + sequence_data.json + 37 b-files in background
  (task b3issjxjx; n<=7 Python class scans recompute live — slow).
  Server: burn8 pure-Python n=8 confirmation still running (~12.5h CPU,
  log empty until end); sc12 screen computing SC(12),SC(13) via
  sc_closed_ship.py (no output yet).
- Runner section retitled "insertion/deletion localization"; irred
  manifest description updated. Irred --big old-runner run STILL in n=5
  class tier (~700k/1,014,416 at check time); relaunch with the new
  runner (now incl. deletion sweeps) once it lands, then commit its log
  + rebuild irred zip (carries 32pp manuscript + extended probe).
- NEXT: R1 + R3/R4/R5 (repair pass; jungle changes — localization must be
  re-derived across the re-hang; R2=thm:scan is the anchor), stratified
  irred corpus, diagrams, enum zips after regen, commits.

## 14.31 R-round foundations: repair-pass closed forms validated + shipped probe (2026-07-16)

- THE KEY STRUCTURAL FACT (makes R1/R3-R5 tractable, replaces the
  planned stop-point chase): SET-ONLY LOCALITY — by lem:body/lem:recid a
  stage's entire value (header-ness, body, records) is a function of the
  subtree SET T(h) and the edge set alone; the interior tree shape is
  irrelevant. Hence restructuring localization: diffs need a subtree-SET
  change or an incident-edge change. Validated (zero violations):
  * insertion (tree-adopting (x,y)): diff stages ⊆ T'(y) ∪ Anc_J'(y);
    M ⊆ post T(y) (D3' re-confirmed); rigid moves change nothing.
  * deletion (tree edge): diff stages ⊆ T_pre(nca) ∪ Anc(nca) ∪ moved.
  * candidate completeness: with lnf_irred.reparent_debug hook capturing
    Phase-1 allentries — insertion: diff∩T'(y) ⊆ allentries∪{y} AND every
    committed-header-diff vertex covered by candidate/ancestor stages' new
    bodies; deletion: diff ⊆ dec_allentries ∪ Anc(nca). Ops fully handled
    by the reducible fast path (loopcounts[2]==0, no ValueError) are
    excluded — that repair is the red companion's proved machinery (first
    probe run "violations" were exactly these: cand=[] because reparent
    never ran).
  Scale: insertions 16/664/489 adopting (n=3 complete/n=4 600/n=5 200
  seeds 10,20; |M|>1 in 296), deletions 20/819/587 (seeds 11,21);
  delegated counted separately.
- SHIPPED: lnf_audit/probe_repair_pass.py (self-contained, 1.7s default;
  --big 1200/500 samples) + reparent_debug hook in lnf_irred.py (None =
  zero cost; inc_allentries/dec_allentries) + runner section "Repair-pass
  closed forms" + manifest entry. Scratchpad-only: r_explore.py/r_strict.py
  (superseded by the shipped probe), branch_cov.py.
- IRRED --big SAGA: old-runner run COMPLETED after all (my "died at
  ramalingam k=800" was a stale tail read at process exit — the
  pre-compaction monitor bbs9ol5oc caught the real completion marker;
  full 80-CFG frozen-sample replay done, buckets 5.1x/13.2x/20.0x).
  Old transcript copied to scratchpad (validates pre-probe runner).
  RELAUNCHED with the final runner (probe_body_identity w/ deletion
  sweeps + probe_repair_pass) — task bt9wrwvvo, same log path, stderr to
  scratchpad/irred_big_relaunch.err; THIS COMMIT is the code state the
  new transcript certifies.
- R-ROUND REMAINING (next session): write lem:setlocal (one paragraph)
  + cor (restructuring localization) + thm R1 (symptom-chain candidate
  completeness: changed-subtree stages are old/new ancestors of moved
  vertices; broken header links pull in tree paths to nca; rigid moves
  need no candidate) + R3 (Phase-2 detach header = first non-candidate
  chain element ancestor of nca — needs per-phase probe w/ another hook)
  + R4 (Phase-3 partial-climb rebuild == def:collapse via lem:body
  mirror, findLoopHeadPartial's corrected/loopbody discipline) + R5
  (Phase-4 eviction == departure-invalidated records, mirror of thm:o5o6
  detachment). Then paper status flips to "fully proved" — check every
  hedge (abstract "partial correctness", contributions, conclusion).

### 14.31 addendum (same day): per-phase R3/R4 validated, hooks committed

- Phase-boundary captures added to reparent_debug (inc/dec phase2 =
  headers+worklists, phase3 = headers+loopbody+corrected), commit
  f42bce6f; irred --big RE-relaunched against it (task bh0nxjbne) after
  TaskStop of the 41cce6b2 run (transcript must match packaged bytes).
- r_phases.py (scratchpad): R3's static detach form ("first
  non-candidate element of w's pre-chain that is a J'-ancestor of
  nca_{J'}(w, H_pre[w])") EXACT on 3,513 assignments — the code's
  single-skip + preorder processing equals the static form (deeper
  candidates already re-pointed when read; induction for the proof).
  R4 exact: phase-3 collected direct children == final at every
  corrected stage. R5: phase-4 output needs its own boundary hook —
  final H differs from the naive lift in 2/12 cases because TREE
  DELETION = reparent + the PROVED thm:o5o6 climb tail, which re-roots
  further; the R5 proof should present phase 4 as producing the tail's
  precondition. ramalingam k=800 standalone: OK (old-run "death" was a
  stale tail read; run had completed).

## 14.32 R proofs round: localization + coverage + R5 PROVED, open surface down to two residues (2026-07-16)

Session goal per user: "R-proof writing: post-Phase-4 hook + R5's form, then lem:setlocal / cor:restructloc / R1's symptom-chain theorem / R3-R5, and finally flipping the paper's partial-correctness hedges."

Code (commits 075f07fa, d82a214a):
- lnf_irred.py: `dec_phase4` hook after the deletion reparent Phase-4 lift
  captures `(loopheaders, notloopbody)` (None-checked, zero cost).
- probe_repair_pass.py: (a) per-phase closed forms -- R3 static detachment
  (first non-candidate pre-chain element that is a J'-ancestor of
  nca_{J'}(w, H_pre[w]); 3,513 assignments exact), R4 phase-3 child sets ==
  final (2,498 rebuilds exact), R5 phase-4 lift == H3-with-visited-stale-
  lifted-past-corrected + NO stale pointer escapes the cone (hard checks);
  (b) NEW contract clause D5 checks (leaver subtree-locality): outside
  stages never gain subtree vertices; leavers are never body members nor
  preds of body members (160 outside shrink events clean, hard checks).
- irred --big relaunched task b189q5sug against d82a214a (two earlier
  relaunches stopped deliberately: ALL code must precede the certifying run).

Findings that shaped the proofs (scratchpad r1_outside2 / r1_attrib /
d5_check):
- SCC-mate contract formulations of D5 are FALSE (validated violations both
  unrestricted and restricted-to-subtree); the true invariant is subtree-
  local: leavers of an outside stage are never subtree-locally relevant.
- Every changed stage inside T'(y) is covered by Phase-1 in all sweeps;
  attribution: the hard (pre-plain, link-intact) cases are always covered
  by a (B) broken-link path through h.

Paper (irreducibleloopnestingforest.tex, 35pp 0 err / 0 overfull / 0 badref):
- Contract con:dfs: NEW clause D5 (leaver subtree-locality), same
  stated-and-validated status as D3', probe-enforced.
- NEW lem:setlocal (set-only locality; one-paragraph proof from
  lem:body+lem:recid).
- NEW thm:rloc (restructuring localization, insertion): every changed stage
  is in T'(y) u {y} u Anc_{J'}(y). PROVED from D3' (no gains outside; the
  comparability argument), D5 (leavers invisible: membership paths visit
  only members), in-edge non-participation.
- NEW thm:r1cov (R1 coverage, all modes but new seeds) PROVED:
  (i) any leaving transitive member's pre-chain first crossing of the
  T'(h) boundary necessarily breaks and its (B) path covers h (covers all
  shrinkage/dissolution/record-additions); (ii) record removals are (A1)
  at h verbatim; (iii) growth through an old member b != h implies a
  pre-existing record (a,b) at h whose source entered T'(h): (A1) at h.
  Residual = PURE NEW SEED: edge (a,h), entering region touches old region
  at h alone -> conj obl:r1 (R1 residual form), narrow.
- obl:r3/obl:r4 kept as conjectures with per-phase machine-check paragraphs
  + partial-proof discussion; shared residue = stopping-test invariance
  across entries rewritten by earlier-processed candidates (cross-reads).
- NEW thm:r5 (R5 PROVED): Phase 4 modifies exactly visited stale vertices
  (guards read Phase-3 values: lifted values are non-corrected, cannot
  re-satisfy the guard), lift = first non-corrected chain element, cone
  completeness via cor:affecteddel leaver argument + thm:o5o6 detachment
  machinery; with R4, hand-off to thm:o5o6's climb tail precondition.
- Hedges flipped everywhere (abstract, status, contributions item 2,
  tab:notation, tab:cases rows 9-10, o2o3 discharge para, subsec:lemmaR
  retitled "The repair-pass obligations", closing status para, conclusion
  open-problems para): open surface = TWO residues (new-seed coverage;
  R3/R4 interim-chain invariance), each probe-pinned at its phase boundary.

Remaining: --big transcript (b189q5sug) -> verify counts incl. new D5
lines, README provenance pinned to d82a214a, rebuild
dynlnf_irred_artifact.zip. Next round candidates: prove obl:r1 residual
via a window-geometry backend clause; prove R3/R4 cross-read invariance
(lca-monotonicity along shared chains); then full "proven theorem" status.

## 14.33 R final round: R3/R4 PROVED, R1 narrowed to chain-sink forcedness (2026-07-16)

Round goal (user): crack R1/R3/R4. Outcome: R3 and R4 are full theorems;
R1's residual is narrowed to a single sharply-testable disjunction with
all of its collection mechanisms proved.

Probe-first findings (scratchpad r3_dynamics.py, 11,341 simulated Phase-2
assignments, SIMDIFF=0 so the dynamics model is exact):
- every element skipped by a cross-read jump is itself a candidate
  (no ('skip', False, *) events);
- the final one-element skip always lands on an ALREADY-PROCESSED
  candidate -- provable: the stop is an ancestor of nca(w,H[w]), hence a
  proper ancestor of w, hence earlier in preorder;
- lca comparability is NOT a universal invariant (incomp/above cases
  exist) and the final proof does not need it.

R3 proof structure (paper subsec:lemmaR2):
- lem:scancomp (scan completeness): any vertex whose J'-ancestor set
  changed lies in T'(y) (D3' movers + downward closure) hence is scanned;
  broken pre-header link => (B) fires there. Deletion side = thm:scan.
- lem:candint (candidate interval): on any candidate u's pre-chain,
  every element strictly before the static target sigma(u) (first
  non-candidate J'-ancestor of nca(u,H[u])) is a candidate. Proof: walk
  with invariant "element in Q u A", A = ancestors of nca (reflexive),
  Q = union of (B)-collected tree paths, path-closed toward A; broken
  links fire (B) by lem:scancomp and extend Q; tree-ancestor
  comparability closes the invariant. Machine-checked (BC 1,581 / CC
  2,746 events on quick tier, zero violations; scratchpad r3_lemmas.py
  found allAncestors excludes the lca endpoint -- stated lca-exclusive).
- thm:r3 (detach exactness) PROVED by preorder induction: chain
  coherence (rewritten entries point along the shared suffix), skip
  soundness (skipped subset of candidates so sigma(w) never skipped),
  stop-is-processed (preorder), hop alignment (nca(s,H[s]) anc-or-self
  of s anc of nca(w,H[w]) by transitivity; lem:candint at s gives
  sigma(s)=sigma(w), including the NONE tail case).

R4 (thm:r4, re-collapse exactness) PROVED as the reparent instance of
thm:o5o6 "stage exactness, innermost first", conditional only on Phase-1
coverage (thm:r1cov + obl:r1 ins / thm:scan del): reverse preorder =
innermost first; entry state = thm:r3 static at candidates + pre=final
at unchanged stages (thm:rloc/cor:affecteddel + lem:setlocal);
findLoopHeadPartial break clause correct because an unclaimed vertex
pointing at a corrected stage cannot have its innermost surviving stage
strictly inside T'(w) (coverage + innermost-first + global single-visit
loopBody would have claimed it); closure = cor:collapsed operator;
records line = lem:recid closed form; propagate = o5o6 "records"; types
follow seeds. thm:r5 references updated to cite thm:r4 (no longer
conditional phrasing).

R1: analysis via trace3384.py exposed the true backend adoption
geometry: dfs_tree.isAncestor(u,t) means "t ancestor of u", so GRAPH
SEARCH runs at y and its current-tree DESCENDANTS in the window;
adopted movers attach along graph edges anywhere inside T'(y) (my
anc-of-y attach-point hypothesis was wrong; subtree gains of inner
stages are real). New PROVED lemma lem:straddle: (b) boundary break
(u in T'(h) with header outside, ancestry lost), (c) re-entry (u outside
with header inside T'(h)) and (a) chain sink (element of h's own chain
inside T'(h)) all collect h -- in-crossing links are NECESSARILY broken
and their (B) paths strictly straddle h (nca outside T'(h) => proper
ancestor of h; allAncestors' lca-exclusivity harmless since endpoints
differ from h). Proved sub-cases via thm:scc/lem:treepath: pure config
forces h to be a pre-state member (witness cycle avoids (x,y), SCC root
m != h else a in T(h)), chain segment up to m lies inside the SCC; if a
is itself a pre-stage of h => a on h's chain => chain sink; if
post-state SCC root = h => whole SCC in T'(h) => first chain element
sinks. obl:r1 RESTATED as chain-sink forcedness. Scratchpad
r1_trichotomy.py: 31/31 genuine new-seed cases across n=3..7 sweeps are
(R-a) chain sinks; (R-b)/(R-c) never occur.

Shipped: probe_repair_pass.py sections (6) B-fire/candidate-interval
hard checks (in _check_phases via _check_cand_lemmas) and (7) new-seed
trichotomy hard check in sweep_insert (reports "N cases, N chain-sink");
docstring updated; make_lnf_artifact_irred.py manifest description +
run_irred_artifact.py section title updated (BOM stripped after
PowerShell edit -- use python/Edit next time). Quick tier ALL OK.

Paper: 38pp 0 errors / 0 overfull / 0 bad refs. Hedges flipped: open
surface = ONE residue (obl:r1). tab:cases: deletion reparent row now
"R2--R5 proved"; caption "only the tree-edge insertion row retains an
open obligation". Closing para: deletion-side repair proved end to end;
insertion side blocked only by obl:r1. Conclusion open-problems updated.
Drafting-artifact "wait---" caught again in lem:candint proof and
rewritten (recurring failure mode: mid-thought text leaking into LaTeX).

Transcript discipline: b189q5sug STOPPED before probe edits (code
changed => relaunch after commit). Reducible artifact untouched and
still certified (dynlnf_red_artifact.zip @ 37bfd518).

Remaining: relaunch --big after commit; verify counts incl. new
B-fire/candidate-interval/trichotomy lines; logs README provenance;
rebuild dynlnf_irred_artifact.zip. Open research residue: obl:r1
chain-sink forcedness (candidate attack: adoption-cascade argument that
a member entering T'(h) drags a chain element in, or exhibits a broken
crossing; the SCC-root sub-cases suggest the general case follows from
post-state white-path geometry).

## 14.34 Referee round: R1 PROVED (sink theorem), deletion side rebuilt, backend instantiated (2026-07-16)

Trigger: full referee report on the 38pp irred manuscript (verdict
5/10, reject-and-resubmit). Their critical findings, all verified:
(1) cor:affecteddel (fixed-jungle, non-tree) was cited on the
tree-deletion path in thm:r4(ii)/thm:r5(iii) -- a genuine proof gap;
(2) thm:scan is scan-EQUIVALENCE, not value-change coverage; (3) D3'/D5
were validated, not proved, and Sec 2.3 said "D1-D4 without touching a
proof"; (4) no worst-case bound; (5) presentation (page-long abstract,
zero figures, Algorithm 4 too compressed, real-CFG oversold, no timing
methodology). Referee also proposed the R1 attack: split thm:scc's
structural part from its Steensgaard-entry part.

OWN new finding while probing: the deletion side has its own new-seed
configuration at mover stages (90 genuine cases in sweeps, all chain
sinks) -- so "deletion proved end to end" was doubly wrong before.

MAIN RESULT -- thm:sink (chain-sink forcedness, ex-obl:r1) PROVED,
side-agnostic: for each new member w of stage h, the witness cycle
(J'-tree path h->w + witness w->h) lies INSIDE T'(h) and uses only
pre-existing edges (y notin T'(h) on insertion; E' subset E on
deletion). S = union of cycles is strongly connected in the PRE graph;
m = min-pre-disc vertex of S: by the NEW lem:whitepath (white-path
property from interval validity alone -- no forward-cross -- so it
holds on every jungle component, no reachability), S subset T(m), h in
R_m(G), m != h (some S-vertex is outside pre-T(h)), so m is a pre-STAGE
of h = chain element; and m in S subset T'(h), m in R'_h \ R_h: a chain
element BECOMES A MEMBER and sinks. The old draft went to the maximal
SCC's Steensgaard root (reachability needed, post-position lost);
taking S itself (inside T'(h) by construction) is the referee's
suggested split paying off. Probe r1_lemmas34.py: candidate lemmas
L3/L4 (fwd-anc direct member) FAIL at scale; L5 (chain cap-member,
= the theorem) 0 failures in 213 genuine cases both sides.

DELETION SIDE rebuilt on three probe-pinned facts (del_geometry.py,
piece_hunt.py, piece_sets.py, stale_mover.py; ~60k adversarial ops):
- thm:rlocdel (sharp localization): diff subset vc cup ancself(x),
  PROVED from D1 (no forward-cross => T(h) after T(y) for off-path
  stages; no edges T(y)->T(h)) + D3; ancself(x) stages shrink-only.
- D6 (NEW contract clause): every re-hung vertex lands in
  T'(nca'(x,y)) or y roots at gamma (full-jungle locus). Empirics:
  pieces_anc = pieces_disj = 0 over 31k pieces.
- thm:covdel (deletion Phase-1 coverage): orphan stages via
  r1cov-mirror + sink theorem (chain prefix = orphans, scanned by D6);
  ancself(x)-below-top stages shrink-only, edge-driven loss forces
  leaver y (mover) -> straddle; at/above top = dispatch tail.
- thm:r5(iii) cone NOW PROVED via CODE CHANGE: Phase-4 worklist seeded
  {x} cup (moved cap T(top)) (lnf_irred.py line ~408). Witness
  dichotomy: every dead witness used e (prefix -> x) or a departed
  mover (prefix -> mover seed). Probe: stale witness classes hard
  check (all 184+ stale reach x within pre-T(w) under E').
- lift-target claim strengthened: every chain element strictly below
  the innermost surviving stage lost v => corrected (coverage+nesting).

thm:backend (instantiation): D2/D3 code-structural; D3' (adoption only
at graph-search vertices = current descendants of y, persists); D5
(window geometry: h notin anc(x) => T(h) inside window => cascade
adopts the whole path INCLUDING h -> contradiction; cascade completes
before tree-search re-times later window vertices); D6 ((a) y reaches
every orphan via pre-tree edges => y's piece LAST, placement
completeness induction; (b) gamma-slots maximal => no gamma while y
has a live pred; (c) attach events <= y's placement < fin'(top),
disc'(top) < window => parent and top both on stack => comparable;
ancestor-with-open-descendant cannot acquire a child => parent in
T'(top)). Sec 2.3 binding paragraph now flags per-theorem clause use.

RESIDUE (the only one left): thm:r4's break clause has ONE validated
identification clause -- a dangling vertex (entry in corrected,
unclaimed) whose innermost SURVIVING stage is a VALUE-UNCHANGED stage
strictly inside the rebuild would be claimed as a bare rep (wrong).
Could not derive impossibility from I1-I4 nor construct an instance
(stale_mover.py hunts: 0 hits); machine-checked exactly at every
rebuild boundary (R4 child-set). Stated exactly in the paper after
thm:r4's proof; ledger/abstract/conclusion all say "proved end to end
up to the one stated identification clause".

Complexity: prop:worst O(n^2+m+(m+R)nR) subset O(n^3 m^2) crude but
finite (propagate rescans are the dominant term, prop:rescan shows the
factor is real); thm:fallback (certified recompute on restructuring
ops: I1-I4 unconditional, O(n(n+m+R_after)) subset O(n^2 m)).

Presentation: abstract ~310 words; three tikz figures (fig:example
1-2-3-4 irreducible witness w/ record; fig:sink two-panel geometry;
fig:phases pipeline w/ theorem chain -- text width needed on labels to
avoid collisions); alg:reparent Phase-2 climb + Phase-3
propagate/record lines expanded to real pseudocode, Phase-4 seed line
updated, [H] -> [tp] (grew past page height: overfull vbox 89pt);
timing-methodology paragraph; real-CFG paragraph explicitly descoped
("should NOT be read as evidence about irreducible-path performance").

Probe upgrades shipped (probe_repair_pass.py): insertion + deletion
SINK THEOREM hard checks (chain cap newmem nonempty); deletion sharp
localization; D6 parents-only; stale witness classes; docstring items
(2)(5)(7) rewritten. Quick tier ALL OK, BC/CC counts unchanged
(1,581/2,746). Full quick-tier runner (exhaustive n<=4 261,560
replays, CFG n<=5, real-CFG) green with the Phase-4 seed change.

Paper: 44pp 0 errors / 0 overfull / 0 bad refs. obl:r1 label GONE
(grep clean); conjecture count now zero.

Scratchpad probes this round: del_geometry.py, piece_hunt.py,
piece_sets.py, stale_mover.py, r1_anatomy.py, r1_lemmas34.py.

GOTCHAS: (a) L3/L4 (the "fwd-anc direct member" pattern from small-n
anatomy) are FALSE at n>=5-7 -- only the S-construction survives;
probe before proving. (b) locateNextTrigger's parent set = non-orphan
graph preds only, gamma has maximal slot => gamma-pieces only when
nothing else remains. (c) find_loop_head_partial breaks AT the
dangling vertex itself -- that's where the identification clause
lives. (d) alg [H] floats overflow silently as vbox warnings -- check
Overfull count includes vbox.

Remaining: relaunch irred --big (certifies this commit) -> verify new
transcript lines (sink-theorem counts, witness classes, D6) -> logs
README -> rebuild dynlnf_irred_artifact.zip + extraction test. Red
artifact untouched, still certified @37bfd518, submittable.


## 14.35 Identification-clause offensive: k*-census + structural narrowing; artifacts/ move; Yang variant pinned (2026-07-16)

User work order: (1) attack the last proof hole (thm:r4 identification
clause); (2) move red+irred artifact zips to artifacts/ and generate
there; (3) settle which of the Yang-paper methods we run and whether
the variants differ structurally; (4) assess whether the proofs
reduced the algorithm or justified it; (5) decide on porting the
dissertation appendix.tex pseudocode into the irred paper.

IDENTIFICATION CLAUSE -- big progress, not closed. New probe
lnf_audit/probe_kstar.py (SHIPPED: runner section + manifest entry)
built from a hand-designed 3-level stage-tower family (w=2/sw=3,
k=4/sk=9, mid=12, h=5/b=10 in piece T(7), e=(6,7), popper v=8 with
h-witness 8->10, k-witness 8->9, exit 8->3; outer witness limb 11;
re-hang parent 12->7) with bridge/retention/tail edges toggled over
all subsets, a SILENT-LIMB extension (13 under y with high anchors
2->13/1->13 + out-edges 13->3/14->3 etc.), and randomized decoration.
Every tree deletion replayed with FULL pointer canonicity (I2
recomputed from closed forms), body identity, header criterion, and
claim-target exactness hard checks.

CENSUS (scratchpad extended run): 179,560 deletions, 110,497 realized
k*-switches (innermost stage switches INTO a value-unchanged stage k)
-- the configuration is COMMON, not rare. ZERO violations. Handling:
claimed-in-Phase-3 ONLY when k itself was a (syntactic) candidate and
then the claim target IS k (473 cases across runs); otherwise Phase-4
lift (103k) or no reparent needed (13k). No enclosing rebuild's walk
EVER reached a dangling switcher. Shipped default tier: 28,846
deletions / 14,738 switches, ALL OK, printed in runner.

STRUCTURAL NARROWING (derivation, recorded here; paper carries a
qualitative remark after thm:r4's clause paragraph):
- REDUCTION: if every Phase-3 break-claim lands on a vertex whose
  post-innermost stage IS the claim level, the clause follows: k
  strictly inside w and corrected => k rebuilt FIRST (reverse
  preorder) and claims v by r3-exactness => v not dangling; so the
  clause == "walk never reaches a dangling v with post-innermost k
  UNCORRECTED strictly inside w"; k uncorrected => value-unchanged
  (coverage).
- ANCHOR LEMMA (EV-geometry): slots inside a region are always earlier
  than slots outside it (Def-4 conflict rule: an outer parent's child
  interval containing the old slot pushes the slot past that child's
  finish). Consequences: (i) a piece with any surviving non-orphan
  pred inside T(h)-region triggers/absorbs INSIDE the region; (ii) a
  non-mover member v loses stage h ONLY via e-using witnesses (prefix
  v ~> x): mover-entry witnesses anchor their piece inside h via the
  entry edge itself.
- y IN R(k) ALWAYS: y ~>tree b (b in T(y)) resp. the dead witness's
  tail y ~> b => y reaches h's displaced back-edge source => y in
  R(k) for every k >= h. So a witness-carrying piece cannot exit k
  without changing k (b or piece-exit edges into R(k)-members become
  recs).
- RE-GLUE: if k keeps x (x in R'(k), forced when k value-unchanged
  since x in R(h) subset R(k) pre) then any member m of any enclosing
  stage W with an e-using dead witness survives: m ~> x ~> sk ->
  k-header ~>tree p -> y ~> sW (the re-hang pred edge p->y bridges).
  With piece inside k: T(W)-set fixed, E' subset E, back sources
  fixed => R'(W) subset R(W) and no loss => W VALUE-UNCHANGED for
  every W strictly enclosing k.
- SILENT PIECES: a limb with no paths into R(k)-members can exit k
  (no rec change), and by the same reach-into-loop argument it is
  outside R(W) for any W it leaves => its departure changes NO
  stage's value. => the ONLY surviving mechanism for a rebuild at
  W > k: SCAN-WINDOW INFLATION -- a silent piece landing high drags
  a value-unchanged RECORD-HOLDING stage above k into allentries
  (Phase-1 condition (a) fires for every scanned record holder), and
  that no-op rebuild's walk would have to reach v via an edge into
  its claimed set. The silent-limb probe family targets exactly this;
  zero hits.
- PHASE-4 NO-OVERSHOOT (now provable): for a dangling switcher v,
  every pre-chain element strictly below k lost v => corrected
  (coverage); Phase-2 normalization targets = first valid pre-chain
  encloser (<= k, on the chain), Phase-3 claim targets = corrected
  innermost containers (< k strictly, since k uncorrected) => the
  lift's while-corrected chase stays on the chain and stops exactly
  at k.
Open: derive walk-unreachability under scan-window inflation (or
construct it). Next attack surface: the no-op rebuild at W claims
only R'(W)-members; v in R'(W) holds (v in R'(k) subset R'(W)); so
need: no edge from a dangling switcher to a DIRECT rep of W... not
forbidden locally; suspicion: with W value-unchanged, W's direct reps
are unchanged, and v's pre-state pointer geometry may make the break
un-fireable -- unexplored.

PAPER (45pp, 0 err/0 overfull/0 undef refs/0 undef cites; scit font
warnings are pre-existing cosmetic \Const-in-italic substitutions):
- Yang-variant paragraph in subsec:contract: the four tiers (ReDFS,
  basic Algs 4/5, +interval-tightening, *hybrids Algs 6-10), we run
  the starred pair, variants guarantee VALIDITY not canonicity
  (different variants/adjacency orders => different valid trees),
  contract D1-D6 is the only dependence, thm:backend discharges the
  starred pair. (dfs.py test paper_inc_dec_dfs reproduces the paper's
  Fig 3(b)/4(b) starred results digit-for-digit.)
- Clause paragraph extended: census numbers + anchoring/silent-piece
  narrowing + "reduced to scan-window inflation".
- Conclusion open-problem line updated (localized mechanism).
- NEW appendix app:collectors: loopPreds / loopPredsActual /
  loopPredsActualDec transcribed from lnf_irred.py (completes the
  pseudocode inventory; user asked whether to port dissertation
  appendix.tex algorithms -- drivers/flh/propagate/unpropagate were
  already in Sec 3 in condensed form, the collectors were the gap).

ARTIFACTS MOVE: make_lnf_artifact_common.py writes to
ROOT/artifacts/ (os.makedirs exist_ok); red/irred docstrings updated;
existing dynlnf_red_artifact.zip (@37bfd518, byte-identical) and
dynlnf_irred_artifact.zip moved into artifacts/. .gitignore pattern
dynlnf_*.zip is level-independent -- no change needed. rfge zips
already lived there.

YANG ANSWER (for the record): the paper proposes ReDFS (recompute),
DFS-Insert/Delete (basic candidate-interval, Algs 4/5),
DFS-Insert+/Delete+ (dynamic interval tightening), DFS-Insert*/
Delete* (tightening + hybrid tree/graph search + trigger-based
deletion, Algs 6-10). Same guarantee (valid DFS tree, no fwd-cross),
NOT the same output tree in general (their examples coincide; nothing
canonical is claimed; even one variant is adjacency-order dependent
-- cf. dfs.py's sibling-swap comment). Costs: Thm 5/6 dominate the
basic bounds; * is the recommended/fastest. We implement * (dfs.py
insHybridDFS/delHybridDFS/locateNextTrigger).

ALGORITHM REDUCTION VERDICT: proofs JUSTIFIED the design rather than
shrank it -- every guard shown load-bearing (break clause, loopBody
filtering, notloopbody, gamma-slot maximality, one-skip Phase-2);
only ADDITION was the Phase-4 mover seed (provability-driven, round
14.34). Reduction opportunities identified but deferred: propagate
rescan memoization (prop:rescan's Theta(pq) is the honest bottleneck),
change-bounded repair via order-maintenance timestamps (conclusion).

CERTIFICATION NOTE: irred --big in flight (PID 47504) certifies
95c022b8; this round's changes are additive (new probe + runner
section) or packaging/paper-only -- replay-relevant modules
untouched, so the transcript remains the certifying artifact for its
suites; logs README must say so when written (runner at HEAD prints
one extra section vs the certified transcript).

GOTCHAS: (a) k*-switches are ROUTINE (>=60% of tree deletions in the
tower family produce one) -- the clause's danger is the WALK-REACH,
not the switch; (b) EV slot comparison is ABSOLUTE old-timestamp
order => inside-region parents always beat outside ones (this is
what anchors pieces); (c) probes on closures: reparent internals are
closure-local -- reconstruct from reparent_debug phases instead of
monkeypatching; (d) background PowerShell tasks buffer stdout until
process exit -- print per-family, don't wait on partial output.


## 14.36 Big transcript landed; consistency round: red Yang paragraph, irred drivers appendix, arXiv companion cite, census made reproducible (2026-07-16)

User work order: (1) does the REDUCIBLE paper also need the Yang
starred-variant clarification? (2) are both papers consistent with all
necessary algorithm details vs the dissertation appendix.tex inventory
(reparent-irreducibles, inc/dec-havlak-lnf, un/propagate-irreducible,
find-loop-head-partial) -- appendix of the paper is an acceptable home;
(3) the reducible paper is on arXiv (2604.13664) and the irred paper
must reference it as such.

BIG TRANSCRIPT LANDED (PID 47504, ~8.5 h wall, log
lnf_audit/logs/run_irred_artifact_big.log): every section green --
n<=4 fixed-V labeled (46+1,952+261,560 replays), full n=5 class tier
(1,014,416 classes / 4,057,656 replays, 4,716 s), T1/T2 n=4 (38,912),
negative checks 10/10, body-identity + repair-pass probes all tiers
exact, views 24,910 states (8,457 DFS-dependent), dominators
4,811+3,823, battery 32/32 at n=20, refined-Havlak reproduced, full
frozen-sample real-CFG replay 80/80 (4,196 ins / 1,685 oracle-checked).
Paper counts spot-checked digit-for-digit against the transcript.
Certifies 95c022b8; README section notes bdba4957+ later commits are
additive-runner/packaging/manuscript-only (runner at HEAD prints one
extra probe_kstar section the transcript predates). Log + README
committed; big log now SHIPS in the irred manifest.

RED PAPER: Yang starred-variant paragraph added after the backend
paragraph in the DFS/edge-taxonomy subsection (four tiers, we run the
starred hybrids, validity-only not canonical, Contract con:dfs stated
over any valid repair). Rebuilt 34pp 0 err/0 overfull/0 undef (11
scit font warnings = known cosmetic). Red zip rebuilt => the @37bfd518
certificate line in the zip README is superseded by the new build
(paper-only change; red transcripts unaffected and still certifying).

IRRED PAPER: NEW appendix app:drivers = incHavlakLNF + decHavlakLNF
transcribed from CURRENT lnf_irred.py (NOT from the frozen
dissertation appendix.tex, whose dec-fixup PREDATES the Phase-4 mover
seed -- appendix.tex alg:reparent-irreducibles-dec-fixup seeds {x}
only and is now stale on that line; flag to user for an eventual
dissertation erratum). Cross-refs updated (contributions, insertion
paragraph, app:collectors intro). With alg:flh/propagate/unpropagate/
reparent + app:collectors + app:drivers the irred paper now displays
EVERY routine the update paths execute; the red paper already did
(find-loop-head/collapse/rehang/addedgelnf/removeedgelnf = complete
lnf_red.py inventory). Companion cite: biblio-irred.bib entry replaced
by the user's canonical @misc morse2026fullydynamicmaintenanceloop
(eprint 2604.13664, cs.DS, url) -- abbrvnat renders the URL; cite key
updated at all 4 sites. Rebuilt 48pp (appendix +3pp) 0/0/0/0.

CENSUS REPRODUCIBILITY FIX: the paper's clause remark attributed the
179,560/110,497 census to probe_kstar.py, but those digits came from
the scratchpad kstar_hunt.py (whose randomized tier = 4,000 iters with
tree shuffle differs from the shipped probe's 6,000 unshuffled).
Template + silent-limb tiers ARE identical at --big. Fix: ran the
SHIPPED probe's --big tier and updated the paper remark to quote its
digits verbatim: 187,560 deletions / 114,803 k*-switches, 0 misclaims (claimed-ph3 with k itself a candidate 772, lifted-ph4 101,067, no-reparent 12,964); paper remark now quotes these digits with a digit-for-digit reproducibility parenthetical, PDF rebuilt 48pp 0/0/0/0. probe_kstar --big added to the
builder EXTRA steps.

GOTCHAS: (a) Acrobat write-locks an open PDF => build via
pdflatex -jobname=tmp and copy over once released (check with
System.IO.File::Open); a killed pdflatex can leave a corrupted .out
that fatals the next run at l.1 -- delete aux files; (b) paper numbers
use {,} thousand separators -- grep -F '1{,}014{,}416', plain greps
miss them; (c) the certified-zip discipline survives paper-only edits:
transcripts stay valid, only the PDF/zip rebuild.

## 14.37 Zero-gap round: identification clause DERIVED (normalized climb), insertion Phase 4, single-pop closures, certified fallback shipped (2026-07-17)

Referee round 3 (major revision, 6.5/10) named three blockers; all three are closed,
plus one deeper gap the referee missed.

1. **R4 identification clause -> DERIVED (lem:normclimb).** `findLoopHeadPartial`'s
   break clause now NORMALIZES the dangling vertex first (the Phase-4 lift, run
   read-only): if the first non-corrected element `o` of its committed chain lies
   strictly inside the rebuild, the climb continues through `o` (the construction's
   read); else it breaks as before. Proof by simultaneous induction with thm:r4's
   mixed-state invariant. Key steps: candidates strictly inside T'(w) are processed
   when w runs (reverse preorder); the climb stays on the vertex's stage chain
   (sigma targets stop at the first non-candidate of the shared pre-chain; a
   claiming jump r->j cannot skip a surviving stage containing the vertex, because
   the chain identity I3 makes such a stage contain r as a member, contradicting
   j's exact claim of r as a DIRECT child); o non-corrected strictly inside =>
   non-candidate => value-unchanged (coverage contrapositive) => innermost
   surviving. thm:r4 is now UNCONDITIONAL; zero validated clauses remain anywhere.
   Census kept as defense-in-depth; read-through branch fires 0 times on all suites
   (consistent with the census's "no enclosing walk ever reached one"); every break
   fire is validated against the construction by probe_repair_pass (read-throughs
   must equal oracle H'[xs]; bare pops must have no surviving stage strictly inside
   containing xs).
2. **NEW GAP FOUND + FIXED: insertion-side Phase 4 (thm:r5ins).** The insertion
   dispatch had NO stale-pointer lift: a vertex whose stage dissolved while its
   innermost surviving stage is value-unchanged would end DANGLING (end-state
   oracle would fail; never arose in 4.09M replays, but unproved-impossible).
   Added a pointer-only normalization sweep over subTree(top) at the end of inc
   reparent (guard: not in loopBody, header in corrected; lift past corrected).
   Containment PROVED (danglers lie in T'(y): pre-position in T(c) subset T'(y)
   via c in claim set, or re-hang/carried inside T'(y) by D3'); lift target = R5
   final-claim argument verbatim (corrected = full candidate set at sweep time);
   pointer-only because landing stages are value-unchanged (records already exact,
   unlike deletion Phase 4). Boundary machine-checked exactly like dec_phase4
   (inc_phase4 in reparent_debug) + final maintained pointers vs oracle committed
   headers checked per op in the probe.
3. **Prop 5.2 (O(n^3 m^2)) -> honest proof via single-pop closures (lem:kappa
   REWRITTEN).** The referee was right: the old kappa-ranking bounded pops only by
   an exponential recurrence, contradicting the polynomial claim. Fix: `claimed`
   set in the inc dispatch ladder (lnf_irred ~line 216). PROVED behavior-identical:
   (i) stop predicate S(u) = (H[u]=NONE or isAncestor(H[u],head)) is invariant per
   level (pushes are lift results => S at push; claims set H=head, reflexive =>
   S kept; ~S vertices never claimed => frozen); (ii) lifts CONSTANT per level;
   (iii) re-pops commit nothing (pred static, record filter idempotent, propagate
   writes only at head+above, claimed strictly below head); (iv) cross-level
   disjointness (claimed vertex fails S at every later level => never re-keyed).
   So pops <= n per dispatch; prop:worst's displayed bound survives with honest
   charging; kappa-ranking retired with an explicit remark. Asymptotics fixed for
   the multi-source m<n case (O(n^2+m+n^3m^2); fallback O(n(n+m)+n^2m)).
4. **D5 carried-leaver gap FIXED** (referee's sketch, completed): highest
   parent-changing vertex u on the old h~>w tree path exists (else w stayed);
   u adopted (parent changes only at adoptions); prepend tree path u~>w (tree
   edges are graph edges, inside T(h)) to the witness path; cascade from u.
5. **D6 source-level lemma (lem:reexec):** E1 stack discipline (parents acquire
   children only while open), E2 insertion window+guard, E3 orphan placement =>
   immediate graph search, E4 locateNextTrigger = min earliest re-attach time over
   (orphan, non-orphan potential parent incl. virtual root). thm:backend's D5/D6
   proofs now cite E1-E4; stale "not a proved property" paragraphs deleted.
6. **Certified fallback IMPLEMENTED + EXERCISED (probe_fallback.py):** replays
   reachable-model tiers through BOTH variants (optimized vs recompute-on-
   restructuring via new_algo_loops on the MAINTAINED jungle), per-op oracle checks
   both, per-op state-equality between variants, restructuring wall-clock totals.
   Wired into runner + manifest. Quick tier: 3,600 ops, 2,004 restructuring each,
   all green.
7. **Abstract/claims fixed:** "proved end to end" now true (kept, with the
   normalized-climb sentence); real-CFG validation stated honestly (per-op on
   small CFGs=1,685, end-state on all 4,196); fallback vs fast path distinguished
   up front; tab:cases daggers dropped; fig:phases has Phase 4 both sides;
   conclusion open-problem now "is the read-through branch reachable at all".

CODE: lnf_irred.py (normalized read inc+dec ~lines 83/330, inc claimed set ~216,
inc Phase-4 sweep ~165); probe_repair_pass.py (climb-fire validation, inc_phase4
lift check, final-pointer-vs-oracle check, new print fields); probe_fallback.py
NEW; run_irred_artifact.py + make_lnf_artifact_irred.py wired. All changes proved
trajectory-identical on suite-reachable states: quick runner EXIT 0, kstar census
digit-identical (28,846/14,738; 255/13,117/1,366), R3/R4 boundary counts identical.
Climb fires on quick tiers: 30 bare / 0 read-through, all construction-exact.

PAPER: 51pp 0/0/0/0 (pdflatex+bibtex). New: lem:reexec, lem:normclimb, thm:r5ins;
rewritten: lem:kappa (stability/single-pop), thm:backend D5/D6, prop:worst proof,
correctness-status paragraph, abstract; alg:flh + alg:reparent + alg:inc-driver
pseudocode updated to match code (dissertation appendix.tex still frozen-stale =>
erratum note stands).

NEXT: fresh --big transcript against the new commit (old transcript no longer
certifies lnf_irred!), then logs/README re-pin + irred zip rebuild.

## 14.38 Red referee round 2: direct-member case split lands (2026-07-17)

Two further red-paper reviews arrived (near-accept). Round 1 asked for four
local corrections; the packaged revision predated them, so round 2 found them
missing verbatim. All four are now IN the manuscript
(lnf_paper/reducibleloopnestingforest.tex, 35pp 0 err / 0 undef / 0 overfull):

1. lem:affected "Read vertices": the universal claim "every read vertex
   retains a committed-chain header strictly below h" was FALSE for direct
   members (chain = w, h -- no header strictly below h). Replaced by a
   direct/nested case split: direct member => w NOT in M (the affected-chain
   walk's first element is h itself, inclusive stop => h in A, contradicting
   h not in K), unmoved + h not in A + ancestry kept => clearing preserves
   w |-> h, so w is its own representative below h; nested member => the old
   stop-point-chase argument, plus earlier-stage reconstruction for equality
   across runs. Follow-up sentence now states r_w = topmost chain element
   strictly below h, POSSIBLY w ITSELF (the direct-member case the old proof
   implicitly needed).
2. Least fixed point: explicit mutual-containment induction added -- B_i,
   B'_i = iterates of the monotone operator on the whole current set (no
   worklist pop order), induction gives B_i within B'_* and B'_i within B_*,
   unions => equality.
3. lem:order duplicate visit: the old text said the seen set prevents "only
   intra-phase-b repeats" -- wrong: lnf_red.py has ONE seen_heads set shared
   by all phase-b walks (init once before the parents loop, never contains
   phase-a candidates). Corrected: a phase-b walk CAN revisit a phase-a
   candidate, CANNOT revisit a header from an earlier phase-b chain;
   late-descendant parenthetical rewritten to the two real patterns;
   alg:rehang phase-b line now says "one visited set shared by all its
   walks".
4. findLoopHead sentinel: "realizes NONE as the virtual root gamma itself"
   -> NONE is a sentinel distinct from vertices; the implementation ENCODES
   both NONE and the virtual-root parent as integer 0; isAncestor(0,.) is
   identically true by gamma's interval; closing sentence: integer-0
   encoding is a storage convenience, not an identification.

Artifact hygiene (round-2 finding): the shared lnf_audit/logs/README.md
described irred transcripts absent from the red zip. Split into
README_red.md / README_irred.md (README.md = index); each packager ships its
own file AS lnf_audit/logs/README.md inside its zip (manifest arcname
rename). Both packagers updated. Optional referee suggestion (embed git
commit + module hashes at the top of future transcripts) noted, not blocking.

Code changes: NONE (paper + packaging only) => all red transcripts remain
valid; red zip rebuilt with the corrected manuscript. Irred --big run
(b4cgdjiyf, certifying ca5cea17) unaffected, still in flight.

## 14.39 Red referee round 3: STRONG ACCEPT, one notation slip fixed (2026-07-17)

Round-3 review of the reducible paper: "submission-ready ... strong accept /
excellent artifact"; all nine previously raised concerns marked CLOSED
(direct-member split, least-fixed-point equality, seen_heads semantics,
NONE/virtual-root encoding, overlay chase, reclassified-edge neutrality,
multi-source semantics, artifact/PDF consistency, log inventory). Referee
independently verified the artifact: manifest checksums, compileall on
3.12.13, 16/16 model-boundary tests, fresh exhaustive reproduction n<=4
(46 + 1,952 + 261,560 replays, 0 failures), packaged transcripts consistent.

ONE required correction before submission: lem:repair clause (a) said "if
some closure aborts, (G',J') is not J-reducible" -- must be J'-reducible
(def:jred names the property after the pair's own jungle). Checked every
other "$J$-reducible" in the paper: lines citing the PRE-operation committed
configuration (G,J) are correct as-is; line 1721 was the only slip. Fixed.

Referee guidance recorded: do NOT restructure proofs further; frame the
contribution as localized maintenance + certified fallback (no universal
asymptotic improvement claim); keep "to our knowledge" on the novelty claim.

PDF rebuild note: the target PDF was locked by an open Acrobat window ->
built under a temp jobname, closed the window gracefully, swapped the file.
35pp, 0 errors / 0 undefined refs / 0 overfull (11 benign font-shape hits).

Code changes: NONE => all red transcripts remain valid; red zip rebuilt at
this commit. Irred --big (b4cgdjiyf -> ca5cea17) unaffected, in flight.

## 14.40 Irred referee round: 8.5/10, one targeted revision landed (2026-07-18)

Review verdict on the irreducible paper: "near Q1-ready", 8.5/10 (from
6.5); the three former research-level blockers (R4 identification, D5
carried leavers, single-pop Prop 5.2) all judged substantively CLOSED.
One more targeted revision requested, not a redesign. All four required
fixes are PROOF-TEXT/WORDING ONLY -- no code changed, every transcript
and both artifacts' replay-relevant modules remain byte-valid.

1. lem:reexec E1 was FALSE as literally written ("a parent acquires a
   new child only while it is on the traversal stack"): dfs_tree.
   add_edge(x,y) executes BEFORE insHybridDFS begins, and
   locateNextTrigger splices triggers between traversal pieces.
   Rewritten as installed/realized: installation may precede the
   traversal, the slot always lies in the parent's interval, and at
   the child's SCHEDULED VISIT the parent is the currently visited
   (deepest open) vertex. Stack comparability + D6's final argument
   restated in visit-time terms; D3' got the initial attachment (x,y)
   as an explicit base case; D5 admits u=y.
2. D6's "if y has a non-orphan graph predecessor, no virtual-root
   trigger ever fires" was FALSE -- counterexample sources {1,3},
   edges 1->2, 3->2, delete tree edge 1->2: y=2 re-roots at gamma
   despite predecessor 3 (REPRODUCED against the shipped backend,
   scratchpad d6_counterexample.py; this kills old gotcha 14.34(b)
   "gamma has maximal slot" -- localEarliestVisitTime(gamma) can
   precede real slots). D6 itself SURVIVES via its second branch;
   corrected proof: VR re-attach time is orphan-independent (function
   of parent alone), E4 tie-breaks toward gamma then by minimum old
   discovery = y while unplaced => any winning VR trigger selects y
   (branch 2); once y is placed beneath a real parent, y's-piece-is-
   last absorbs all remaining orphans, no further trigger. E4
   statement extended with the tie-break facts (matches the code's
   (ev, parent, old-discovery) tuple; virtual root = 0 compares
   least).
3. thm:r5ins containment skipped an implication: H'[v] != c does NOT
   alone imply c lost v (an intermediate stage can absorb v while c
   retains it). Repaired via the no-claim hypothesis: k = innermost
   post-state stage at-or-below c containing v; k=c => H'[v]=c
   excluded; k strictly inside => k newly gained v, value differs,
   coverage => candidate, exact rebuild claims v (thm:r4) --
   contradiction. So v notin R'_c and the rest follows.
4. Chain identity promoted to its own lemma (lem:chainid, after the
   invariants; from I1 + TB definition + lem:body + functionality of
   H): stages containing v = v's committed chain, innermost = H[v],
   suffix-coherence. Nine loose (I2)/(I3)/(I2/I3) attributions
   re-pointed at it (thm:sink, covdel walk, thm:r3, lem:normclimb x5,
   thm:r5, thm:r5ins). thm:fallback fast-path range fixed rloc--r5 ->
   rloc--r5ins (was omitting insertion normalization). Abstract:
   "whose every firing the artifact still checks" -> "instrumented so
   that every observed firing is checked against the construction"
   (avoids implying non-vacuous coverage of the read-through branch).

PDF: 52pp (was 51), 0 errors / 0 undefined refs / 0 bad citations.
The "Float too large ... 160.1559pt" warning on the alg:reparent
float is PRE-EXISTING (verified by rebuilding the artifact's packaged
tex: identical warning) and the referee judged that rendering free of
visible layout defects.

## 14.41 Irred referee round 5: 8.8/10 conditional weak accept, two proof repairs landed (2026-07-18)

Round-5 verdict "strongest version so far", 8.8/10; E1/D3'/D5/chain-identity/
fallback-range/abstract fixes of 14.40 all confirmed CLOSED, obl:r1 declared
no longer a research residue. All fixes again PROOF-TEXT ONLY (no module
changed; transcripts remain valid).

1. thm:r5ins was FALSE under its round-4 quantifier ("every vertex whose
   committed header changes but which no rebuild claimed ... points at a
   corrected stage"): referee counterexample 2->3, 3->1, insert 1->3 =>
   1->3 adopts 3, back edge 3->1 creates NEW loop at 1 via the dispatch
   TAIL; H[3] NONE->1 with corrected=loopBody=empty. RESTATED over the
   implementation's staleness predicate (v notin loopBody and H_3[v] in
   corrected): every stale vertex lies in T'(y), Phase 4 lifts exactly
   those; entries outside the predicate stay final-or-pre-state-valid and
   the tail legitimately adjusts its own (NONE-headers never stale).
   Proof: containment now direct (corrected populated only inside T'(y);
   unclaimed entries untouched => c=H[v] immediate pre-state stage);
   innermost-k no-claim argument retained with k=c branch closing via
   c's own exact rebuild claim (not via H'[v]).
2. D6's "by the first fact, tau<=tau_y" was FALSE for y's own cascade
   adoptions (realized AFTER y's placement). Two-case split: tau>tau_y =>
   realization is a cascade adoption, parent = y or placed beneath y =>
   piece in T'(y) subseteq T'(top); tau<=tau_y => existing
   stack-comparability argument. Also REMOVED the "ties toward the
   virtual root" claim (gamma=0 encoding never formally specified):
   selection argument now = if a VR pair wins, y's VR pair has same time
   and parent key and minimum old discovery => selected orphan is y.
   E4 tie-break restated as (parent key, then old discovery);
   "virtual root compares least" dropped from the lem:reexec proof.
3. lem:chainid precision: chain = non-NONE iterates; innermost stage =
   H[v] only when some stage contains v; H[v]=NONE => no containing
   stage.
4. Exhaustive ranges corrected everywhere to 2<=n<=4 / 2<=n<=5 (drivers
   start at n=2; totals omit the two n=1 graphs/classes -- referee ran
   n=1 tiers separately, they pass): abstract, contributions, D3' check
   sentence, body-identity check, repair-pass summary, sec:enum (wall
   paragraph + payoff + complement), tab:suites rows, replay-policy
   paragraph, conclusion. Stale intro caveat "The one validated clause
   (in thm:r4) is machine-checked" REMOVED (contradicted the derived
   status; now "formerly validated clause ... is derived; its machine
   checks remain as defense in depth").
5. README_irred provenance sentence generalized: every commit after
   ca5cea17 through the certified version changes only packaging/docs/
   manuscript/spec log (was naming just 7fbd4111/03af84f5).

PDF 52pp, 0 errors / 0 undefined refs; pre-existing alg:reparent float
warning unchanged. Known remaining reviewer-sensitive weakness (no fix
requested): real-CFG sample has 1/80 irreducible procedure -- caveated
in the paper; a larger irreducible workload is a possible future ask.

## 14.42 Irred referee round 6: 9.2/10 Q1-ready, final micro-edits landed (2026-07-18)

Round-6 verdict: substantive concerns closed, "no remaining research
residue or apparent algorithmic correctness gap"; referee ran an
exhaustive n=3,4 R5' scope diagnostic (no counterexample). Micro-edits:

1. thm:r5ins proof precision (proof-text only): (a) "unclaimed entries
   untouched by Phases 1-3" was FALSE (Phase 2 rewrites unclaimed
   CANDIDATE entries) -> replaced by the R3 route: a candidate's Phase-2
   entry is its static target = non-corrected-or-NONE, so H_3[v] in
   corrected => v not a candidate; v notin loopBody => Phase 3 wrote
   nothing; hence H_3[v]=H[v]. (b) "landing stage is value-unchanged"
   overstated -> three-case landing in statement AND proof: inside
   T'(y) = value-unchanged by coverage (records exact); NONE = no
   records; outside T'(y) = J'-ancestor of y, pre-state-valid,
   tail-owned. Tail-precondition parenthetical split the same way
   (coverage argument scoped to the repair region).
2. tab:suites caption "<=4 vertices" -> "2<=n<=4".
3. README_irred: provenance sentence completed ("no replay-relevant
   module changed"), labeled-suite range now 2<=n<=4.
   make_lnf_artifact_irred.py: manifest descriptions + EXTRA commands
   now say 2<=n<=4 / 2<=n<=5 (generated README_ARTIFACT_IRRED follows).
   DELIBERATELY UNCHANGED: run_irred_artifact.py's printed section
   headers (e.g. "EVERY labeled digraph, n<=4") -- the packaged
   multi-hour --big transcript contains those exact lines, and editing
   the runner would (a) break byte-identity with ca5cea17 for a
   packaged module and (b) make fresh runs textually diverge from the
   certified transcript. The 2<=n clarification lives in the paper,
   the READMEs, and the manifest instead.

PDF 52pp 0 errors / 0 undefined refs. Zip rebuilt at this commit.
