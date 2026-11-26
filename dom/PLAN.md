# dom/: Lean formalization of Sreedhar-Gao-Lee incremental and decremental dominators

Started 2026-11-10.  Package `dom/formal` (Lean `leanprover/lean4:v4.35.0-rc3`, no dependencies, module
headers, `Fin n` universe, same layout as `sccreach/formal`).  A legacy (non-module) LNF file can import
this package (smoke-tested 2026-11-10), so LNF consumes it through a thin bridge; `dom` never imports LNF.

## Targets (the three proofs the user named, plus the incremental half)

Ground truth for the algorithms is `dominators.py` (functions `inc_dom_sreedhar_gao_lee`,
`do_dec_dom_sreedhar_gao_lee`, `compute_idf`).  The decremental local recomputation has three variants:

| id | Python | what it is |
|----|--------|------------|
| `SGL-ORIG` | `METHOD_SGL_ORIGINAL` | set-iterative paper algorithm: dominator **sets** `domDy`, fixed point by re-adding every other affected node on any change |
| `SGL-MON`  | `METHOD_SGL` | the practical constant-factor improvement: re-adds only registered **monitor** dependents |
| `SGL-TREE` | `METHOD_TREE_SGL` | tree-iterative: candidate idom by `lca` in the dominator tree, no sets |
| `SGL-INC`  | `inc_dom_sreedhar_gao_lee` | incremental insertion by `compute_idf` (DJ-graph / piggy bank) |

For each: **correctness** (the maintained state is the dominator tree and J-edge set of the new graph),
and **complexity** under an explicit unit-cost model.  The README of the dynamic-dominators paper states
`O(mn)` per update and `O(m+n)` space; `SGL-TREE` must have the same bound and `SGL-MON` a step count
bounded by `SGL-ORIG`'s.  Claim ids are in `claims.json` (status `open` until proved).

## Fidelity and scope policy

* Lean theorems are about the algorithms as written in `dominators.py` (the pseudo-code), read as
  worklist/transition systems with an arbitrary pop order (`changes.pop()` is an arbitrary element).
* If a counterexample forces a correction, the corrected algorithm keeps the structure and the
  counterexample is recorded in `ERRATA.md`; no claim is weakened silently.
* Cost model: unit cost per predecessor inspection, per tree operation (`lca` costs its depth, a tree
  move costs the size of the moved subtree), per set operation (a set intersection/union costs `n`).

## Mathematics (derived 2026-11-10; every item becomes a theorem)

Notation: `Dom d v` = every walk from the root `r` to `v` passes `d`; `D` the dominator tree;
`subtree(c)` the vertices dominated by `c`.

1. **Chain** (done, `Dominance.lean`): the dominators of a vertex are totally ordered by `Dom`
   (`dom_total`); hence the immediate dominator exists and is unique.
2. **Entry lemma**: an edge `p -> u` with `Dom z u`, `u != z`, `p` reachable has `Dom z p`: edges
   enter `subtree(z) \ {z}` only from inside `subtree(z)`.  Consequence: dominators inside `subtree(z)`
   are those of the induced subgraph rooted at `z`, plus the ancestors of `z`.
3. **Insertion** `(x,y)`, `x` reachable, `z = nca_D(x,y)`, `c` the child of `z` above `y`.
   `Dom'(w) = anc*[z] ∪ Surv(w) ∪ {w}` for `w` in `subtree(c)`, where `Surv(w)` are the dominators of
   `w` that every `G`-walk `y ~> w` passes.  Affected `w` (idom changes) have `idom'(w) = z` and form
   `({y} ∪ IDF_D(y)) ∩ {level > level(z)+1}`; `y` an ancestor of `x` changes nothing.  The J-edge `(x,y)`
   is recorded iff `z != x`.  Then `compute_idf` (piggy bank over D- and J-edges) computes that set.
4. **Deletion** `(x,y)`, `z = idom(y)`: nothing outside `subtree(z)` changes; deeper vertices keep their
   idom (the internal graph of every `subtree(c)` is unchanged: `e` enters `subtree(y)` only at its
   root).  Only the children of `z` reached from `y` by `IDF` at `level(y)` can move, and their new
   idoms are the dominators of the **quotient** graph (children of `z` contracted) rooted at `z`.
   Case "`y` loses all entries": the whole `subtree(y)` becomes unreachable and its J-targets are
   re-processed as deletions with unreachable source.
5. **Dataflow**: the dominators of a rooted graph are the *greatest* fixed point of
   `Dom(v) = {v} ∪ ⋂_{p ∈ pred(v)} Dom(p)`, `Dom(r) = {r}` (every fixed point is below the true
   dominators; the true dominators are a fixed point).  Chaotic iteration from the top with any pop
   order converges to it; this is the correctness core of `SGL-ORIG`.
6. `SGL-MON`: invariant "every node whose recomputed value can depend on `w` is a registered
   monitor of `w`" makes narrowing sound; step count `<=` `SGL-ORIG`'s.  `SGL-TREE`: the candidate
   idom is the `lca` of the (resolved) predecessor images; equivalence with the set version by the chain
   property.

## Rounds

| round | content | depends |
|-------|---------|---------|
| D00 | scaffold, smoke test, plan, claims ledger (done 2026-11-10) | |
| D01 | graph, walks, dominance, chain, idom exists/unique (done 2026-11-10) | D00 |
| D02 | dominator-tree interface (`DomTree`, levels = strict-dominator counts), entry lemma, nca, subtree facts | D01 |
| D03 | J-edges, dominance frontier, IDF (closure) and its DJ-graph characterization | D02 |
| D04 | insertion semantic theorem (affected set, new idom `z`, J-edge update) | D03 |
| D05 | `compute_idf` (piggy bank) correctness and cost; `SGL-INC` correct and costed; exceptional insertion | D04 | (done 2026-11-10: `Inc/{Idf,DJ,PiggyBank,PiggyBankRun,Update,Fresh}`; `affected_iff_idf`, `compute_idf_correct`, `inc_correct`, dead-source and fresh-sink steps; the DFS discovery loop itself is not modelled, each queued edge is one `inc_correct`)
| D06 | deletion semantic theorem (locality, quotient problem, unreachable-subtree case) | D03 | (coverage `cover_hcov` done 2026-11-10 in `Decremental/Cover`; detach replay DONE in Lean 2026-11-11: `Replay/Walks,Detach,IdfR,Step,Chain,Calls,Main`, `replay_total`)
| D07 | dataflow gfp theory, chaotic iteration; `SGL-ORIG` correct and costed | D06 | (done 2026-11-10 incl. coverage: `sgl_orig_dec`; weighted per-pop cost `sgl_orig_cost` 2026-11-11: O(m^2 n^3) unit-cost, not O(mn))
| D08 | `SGL-MON` correct, cost `<=` `SGL-ORIG` | D07 | (done 2026-11-10 incl. coverage: `sgl_mon_dec`; `mon_sim`; weighted cost `sgl_mon_cost` 2026-11-11)
| D09 | `SGL-TREE` correct, same complexity | D07 | (**DONE in Lean 2026-11-11 for the repaired rule TREE-MEET (ERRATA B)**: `Decremental/Anc,TreeModel,TreeInv,TreeList,TreeRun,TreeBound,TreeDec,Final`; unconditional termination for every pop order, `par = idom'` at an empty worklist, acts <= |Aff|n, pops <= |Aff| + m_A(n+1) (`tree_pops_pair`, pair potential `Decremental/TreePair`) and also <= |Aff| + acts(|Aff|+1) (below ORIG's bound), unit cost (O(m n^3) vs ORIG's O(m^2 n^3)), exact tree/J-edge update (`sgl_tree_final`, `sgl_final_update`).  History: PARTIAL 2026-11-10: `Decremental/TreeFix`: lca candidate = idom, quiescent+sound tree = dominator tree.  Paper: K3+DOMSUB and LISTP preserved by acyclic steps, partial correctness via the post-fixed-point form of `fixed_eq_tgt`; UPDATE 2026-11-11: the unpatched rule's termination needs the open TreeNRP (TreeNET is FALSE, gather-exit, ERRATA D), so the loop is REPAIRED as TREE-MEET (ERRATA B: a resolved vertex moves to lca(candidate, parent)); for TREE-MEET, acyclicity, partial correctness, acts <= |Aff|*n, pops <= |Aff| + m_A*n and cost O(m n^3) (better than ORIG's proved O(m^2 n^3)) are proved on paper with no hypothesis (HANDOFF §4.4, §4.6).  TreeUB' retired; TREE-UB withdrawn (ERRATA D).  Coding plan: `HANDOFF.md` §4)
| D10 | fully dynamic composition, `O(mn)` per update, `O(m+n)` space | D05, D08, D09 |
| D11 | bridge to LNF (`Dominates` = `Dom`, header dominance, idom-change witness as an instance) | D04 |
| D12 | audit, release readiness | all |

Deferred (not needed for the three named proofs): Lengauer-Tarjan (reuse `sccreach` union-find cost),
Georgiadis-style incremental/decremental structures.

## Handoff (2026-11-10, later)

The four open obligations (TREE loop, detach/replay, per-pop cost, final idom extraction + J-update + relative
sets) have a coding plan in `HANDOFF.md`.  Nothing is mathematically open for the formalized algorithms since 2026-11-11.  TREE is formalized as the
repaired rule TREE-MEET (ERRATA B), whose termination and bounds are proved on paper; the unpatched rule's TreeNRP
stays open, and TreeNET is false (ERRATA D).  (Updated later on 2026-11-10: the original TREE-UB
was withdrawn, see ERRATA D.)  The status section below
predates the coverage discharge (`cover_hcov`) and is kept for history.

## Status 2026-11-10 (end of this work session)

Proved in Lean (module package `dom/formal`, standard axioms only, 18 files, ~2.9k lines):

* D01-D02: dominance, chain, idom, nca, entry lemma, levels (`sdomCnt_idom`).
* D04 part 1: insertion semantics (`dom_ins_iff`, `ins_idom_lost`, `ins_idom_kept`).
* D06 (semantic core): deletion locality (`dom_del_loc`), subtree-internal structure (`dom_sub`),
  children of `z = idom y` (`exists_kid`, `kid_unique`, `kid_hy`), static part (`dom_static`).
* D07: generic chaotic-iteration framework (`Dom.WL`: invariants, safety, progress, termination,
  pop bound, policy simulation), dominator dataflow equations (`dom_eq`, `val_le_dom` = greatest fixed
  point), the decremental system (`Dom.Dec`), `SGL-ORIG` correct + terminating + pop bound
  (`orig_correct/orig_total/orig_pops_le`).
* D08: `SGL-MON` correct + terminating + same bound + `mon_sim` (every MON run is matched by an ORIG run with
  the same values and pop/move counts).

All of the decremental theorems take a context `Ctx` whose *affected predicate covers every child of `z`
whose dominators change* (`hcov`).  Discharging `hcov` from `domAffected = ({y} ∪ IDF(y)) ∩ {level = level(y)}`
needs D03 (J-edges, DF, IDF) and is the main open semantic obligation; the unreachable-subtree (detach) case
is also open.

### Honest complexity status

`orig_pops_le` gives at most `m(n+1)(m+1)+m` pops (potential argument), each pop costing a predecessor
intersection.  That is a *cubic* pop bound, so the README's O(mn) per update is **not** established for the
SGL-ORIG loop by this argument; a sharper argument (or a family showing the cubic bound is real) is open.
Per-pop cost accounting (set op = n, lca = depth) is not yet formalised.

### SGL-TREE experiments (scratchpad `tree_inv.py`, `tree_unique.py`)

Instrumenting a copy of the `METHOD_TREE_SGL` loop over 22k random deletions (10 nodes) found:

* **Direct deletions** (`x` not `None`, 18,478 of them): at every iteration the represented sets
  (`Rep(w)` = ancestors-or-self of `w` in the live tree, top if the chain meets an unresolved affected node)
  satisfy `Tgt ⊆ Rep` (true dominators are never lost), reductive (`F(Rep) ⊆ Rep`) and equation-satisfied for
  nodes off the worklist; implicit changes to other affected nodes (when `w` moves, nodes hanging below it
  follow) occurred 2,448 times and were always decreasing; the "benign over-approximation" branch
  (`domTemp == pred[w]` for an already changed `w`) never fired.
* **Detach replay** (`x is None`): the invariant `Tgt ⊆ Rep` fails transiently (5 cases) because other
  J-targets still await their own repair; the final tree is nevertheless correct.  This case needs its own
  invariant (D06 detach case).
* `K1` (an affected node on another's live chain truly dominates it) is **false**; `Rep` is usually strictly
  above `Tgt`.
* "A rooted tree with `parent(v) = nca_T(preds(v))` is the dominator tree" is **false** in general (self-loop
  predecessors allow smaller fixed points), so TREE correctness cannot be obtained from a final-equation check
  alone; an invariant that the live tree stays above the true solution is required.

Plan for D09: model the live tree as parent pointers of the affected nodes over the old static tree; define
`Rep`; prove (a) acyclicity, (b) `Tgt ≤ Rep` and reductive/equation invariants for direct deletions, treating
the implicit propagation to nodes hanging below the moved node explicitly, (c) the monitor re-add rule
(`isAncestor` + `lca` filter) sound, (d) termination and cost with `lca` costing depth.

## Risks recorded up front

* `jsucc` convention: `inc_dom...` does not add `(x,y)` when `x` is a proper ancestor of `y`, while
  `get_j_edges` (used by `check_dom`) lists every non-D edge; the Lean J-edge set will fix one
  convention and the other is a lemma (edges from a strict dominator do not affect IDF).
* `SGL-TREE` carries a comment that a re-trigger "is a benign over-approximation" with an assertion
  weakened after a 2.3M-op hunt: the proof must establish that invariant, or the algorithm needs a
  correction.
* `domAffected` filters `level == level[y]` (cousins included); the proof must show cousins are harmless.
