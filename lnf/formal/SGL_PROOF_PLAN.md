# SGL and Steensgaard-to-SGL: proof plan (Opus, 2026-11-12)

Rows closed by this plan: `irred:inline:sgl_conversion` (correctness and cost) and the SGL
clause of `irred:inline:views_scope`. Rounds M01–M04 in `ROUND_PLAN.md` execute it.

What is verified: the algorithms of `lnf_offline.py` (`sreedhar_gao_lee_loops`,
`steensgaard_loops`, `steensgaard_to_sgl`) **read as pseudo-code**. We do not verify the
Python itself (user rulings 2026-10-22, 2026-11-09, 2026-11-12).

Every lemma below has been machine-checked on random rooted graphs by
`lnf/audit/probe_sgl_semantics.py` (checks P1, C1, S0, S1, S2, P2). The seeds that were run:

- 1 and 11 on the final script: 300 and 6,000 graphs;
- 7 on scratch versions of the same checks: 22,000 graphs.

There were zero failures. Rerun it before relying on a changed statement:
`python -I lnf/audit/probe_sgl_semantics.py SEED COUNT`.

## 0. Why the old attempt stalled, and the idea that unblocks it

Earlier rounds tried to simulate the converter against SGL **step by step**. That does not
work, because the two programs keep different intermediate state:

- SGL keeps a union-find of collapsed loops.
- The converter keeps the Steensgaard forest plus in-place rewrites.

The unblocking idea is to prove both programs equal to **one closed-form specification**. That
specification is stated only in terms of four things:

- dominator levels;
- strongly connected components of the *level subgraphs*;
- natural loops;
- DFS preorder.

Then two independent theorems close the row:

- **P1:** SGL's output equals the specification.
- **P2:** the converter's output equals the specification.

## 1. Setting and notation

The setting:

- **Graph.** A finite vertex list `verts`, an edge relation `E` on `verts`, and a root
  `r ∈ verts`. Every vertex is reachable from `r` (the views' reachable-only guard;
  `ViewsGuard.reachable_iff_entries`).
- **DFS state.** `C : NConf Nat` with `C.edge = E`, preorder `pre := C.jungle.pre ∘ some` and
  ancestry `Anc := C.jungle.Anc`.
- **Dominance.** `DomFrom r E d v` (`LoopEntryRecords.lean`). `lev v` is the number of strict
  dominators of `v`, i.e. its depth in the dominator tree; define it by a classical count over
  `verts`.
- **Level subgraph.** `GE j v := j ≤ lev v`.
- **Level component.** `SCC_j(v)`: the vertices `u` with `GE j u` and mutual reachability inside
  `GE j`, i.e. `SccIn (inside E (GE j)) v u`. When `GE j v` holds it contains `v`.
- **Minimum by preorder.** `minpre S` is the `pre`-least element (`exists_min`).
- **Representative.** `rep i v := minpre (SCC_{i+1}(v))` when `lev v > i`; otherwise `v`.
- **Back-J edge.** `bj n m := E m n ∧ m ≠ n ∧ DomFrom r E n m`.
- **Natural loop.** `NL n v := v ≠ n ∧ ∃ m, bj n m ∧ Reach (inside E (· ≠ n)) v m`. Prove it
  equal to `v ≠ n ∧ NatBody E r n v` when `bj n` is nonempty (`ReducibleChar.NatBody`).
- **Cluster level component.** `Top j S` means `S = SCC_j(v)` for some `v`, `|S| ≥ 2`, and `S`
  contains **at least two vertices of level `j`**. These are exactly SGL's irreducible clusters
  (see S1, S2).

## 2. The specification `SglSpec` (closed form; probe check `P1_sgl_spec`)

- **Parent.** `SpecPar v n :⇔ NL n v ∧ rep (lev n) v = v`.
  - At most one `n` satisfies it (lemma `specPar_unique`). Suppose there were two, `n` deeper
    than `n'`. Then `n ∈ SCC_{lev n'+1}(v)` and `pre n < pre v`, so `v` is not the
    representative at level `lev n'`.
  - If no `n` satisfies it, the parent is `0`.
- **Clusters.** For `Top j S`:
  - Let `rep2 j u` be `n` if `u = n` or `NL n u` for a level-`j` vertex `n ∈ S`, and `rep j u`
    otherwise.
  - The cluster header is `h := minpre {rep2 j u | u ∈ S}`.
  - Its member set is `{rep2 j u | u ∈ S} \ {h}`.
- **Type.** It is the first of the following that applies:
  - `IRREDUCIBLE` if `v` is a header or member of some cluster;
  - `REDUCIBLE` if `bj v` is nonempty;
  - `SELF` if `E v v`;
  - `NONHEADER` otherwise.

An equivalent **level-by-level form** is the one `probe` function `semsgl` uses. At every level
`j`, from the deepest up:

1. Collapse `{n} ∪ NL n` for each level-`j` vertex `n` with back-J edges.
2. Collapse each SCC of `GE j` that contains at least two current classes.

The Lean plan proves this form first, as a lemma, because P1 is a simulation of it. The closed
form then follows from invariant **INV(j)**: after level `j`, the classes are exactly the
`SCC_j` components and the representative of a class is its `minpre`.

## 3. Graph lemmas (new module `SglLevels.lean`, about 600 lines)

**Status (2026-11-12, Opus).** `SglLevels.lean` builds, passes the axiom audit, and is registered
(19 roots). Done:

- the definitions `lev`, `GE`, `SccJ`, `bj`, `NL`;
- D2 and D3;
- D4 (`lev_lt`, `same_level_not_dom`, `lev_le_of_dom`);
- D5 (`sccJ_uniform_dom`);
- `sccJ_mono`, `sccJ_symm`, `sccJ_trans`;
- `nl_dom`, `nl_level`, `nl_iff_natBody`, `reach_first_hit`.

Still to do in M01:

- `exists_dom_at_level`: every `j ≤ lev u` has a dominator of `u` at level `j`.
  - Prove it via the idom: the strict dominator of maximal level satisfies
    `lev u = lev idom + 1`.
  - That step needs `verts.Nodup` and the chain property: two dominators of `u` are
    DFS-comparable (`anc_comparable_nat`), and `dom_of_anc_dom` orders them.
- D6 as a corollary of `scc_in_min_subtree'`, stated for `SccJ` components.
- D7, D8.

In every lemma, all vertices are reachable from `r`.

- **D1 `dom_anc`.** It exists: a dominator is a DFS ancestor.
- **D2 `dom_pred`.** If `E p w`, `DomFrom d w` and `w ≠ d`, then `DomFrom d p`.
  - Proof: an avoiding path to `p` extends by the edge to an avoiding path to `w`.
- **D3 `dom_of_reach_avoid`.** If `x` reaches `y` without passing `d`, and `DomFrom d y` holds
  with `y ≠ d`, then `DomFrom d x` (unless `x = d`).
  - Same proof as D2, along the path.
- **D4 `lev_strict`.** If `d` strictly dominates `v` then `lev d < lev v`. Two distinct vertices
  of the same level do not dominate each other.
- **D5 `scc_uniform_dom`.** Let `S` be strongly connected inside `GE j`, with `lev d < j`, `x ∈ S`
  and `v ∈ S`. Then `DomFrom d x ↔ DomFrom d v`.
  - Proof: `d ∉ S`; a path inside `S` from `x` to `v` avoids `d`, so an avoiding path to `x`
    extends to one to `v`.
- **D6 `minpre_anc`.** The `minpre` of a strongly connected set is a DFS ancestor of each of its
  members. This is `NJungle.scc_in_min_subtree'`.
- **D7 `top_level_vertex`.** Let `S = SCC_j(v)` with `|S| ≥ 2` and a level-`j` vertex `n ∈ S`. If
  `n` is the only level-`j` vertex of `S`, then `S = {n} ∪ NL n`.
  - First, `n` dominates `S`. Take `u ∈ S` and let `a` be its level-`j` dominator. If `a ≠ n`,
    the path `n ⇝ u` inside `S` passes `a`, so `a ∈ S`, contradicting uniqueness.
  - Then each `u ≠ n` reaches `n` inside `S`. The last edge is a back-J edge, and the prefix
    avoids `n`.
  - Conversely, `NL n ⊆ SCC_j(n)` by D3: every vertex on the paths is dominated by `n`, so it
    has level `> j`.
- **D8 `scc_of_nested`.** Every set that is strongly connected inside `GE (j+1)` is contained in
  one `SCC_{j+1}` class. A class and an `SCC_j` component are disjoint or nested.

## 4. P1: direct SGL computes `SglSpec` (module `SglDirect.lean`, about 900 lines)

**Program model.** Write it as a relation, in the style of `SglReachUnder.RUIn.Run`:

- **Outer loop.** Levels from the deepest to `0`. Within a level, the vertices in any order.
- **Union-find.** An abstract `find : Nat → Nat` updated by `union h x` (`find` maps `x`'s class
  to `h`). We do not model path compression; the paper's cost model charges `find` as `α(n)`
  (state this in the docstring).
- **Per-vertex step for `n`.**
  - The predecessor representatives are `M := {find z | E z n}`.
  - `m = n` sets the type to `SELF`.
  - A cross-J predecessor (`¬ DomFrom n m`) that is a DFS back edge sets the level flag.
  - The back-J predecessor representatives seed `reachUnder`. Instantiate `RUIn` with:
    - `pred y z := E z y`;
    - `ext y z := ∃ u, cluster y u ∧ E z u`;
    - `rep := find`;
    - `anc := Anc`.
  - Use `ru_program` / `ru_run_final`.
  - Every `x` in the body gets parent `n` and is unioned into `n`.
- **SCC step (only if the flag is set).** Take the SCCs of the quotient graph on the
  representatives of `GE j`, with the edge `find z → y` for each `E z u` where `u ∈ {y} ∪ cluster y`.
  Model Tarjan's SCC as a **specified subroutine**: it returns the partition into strongly
  connected components (cited, as the paper does).
  - Each component with at least two representatives gets header `minpre`.
  - All members get type `IRREDUCIBLE`, `cluster h := others`, and are unioned into `h`.

**Proof structure.**

1. **INV(j) (after level `j`).**
   - `find u = minpre (SCC_j(u))` for every `u` with `lev u ≥ j`, and `find u = u` otherwise.
   - Every edge entering a non-trivial class enters at its representative or at a cluster member
     listed under it. This is the "external predecessors" lemma: a vertex of `NL n` with a
     predecessor outside `{n} ∪ NL n` must be `n` itself, by D2.
   - The parent, type and cluster entries written so far agree with `SglSpec` on all vertices
     whose spec value is decided at a level `≥ j`.
2. **Reach-under lemma `sgl_reach_eq`.** Under INV(j+1), the body for a level-`j` vertex `n` is
   exactly `{rep j v | NL n v} \ {n}`.
   - The seeds are the back-J predecessor representatives. By D5, `n` dominates `rep j z` iff it
     dominates `z`.
   - Soundness is an induction on `RUIn.Body`, using D3 for `n` dominating every explored vertex.
   - Completeness follows a path `v ⇝ m` that avoids `n`. Each class boundary it crosses is an
     edge into the representative or into a listed member.
   - The DFS-ancestor test always passes: dominated implies descendant (D1). The `≠ header` test
     too.
3. **Flag lemma `sgl_flag_complete`.** If some `SCC_j` component `S` contains at least two current
   classes, the flag is set at level `j`.
   - `h := minpre S` has level `j`. Otherwise `idom h ∈ S` would have a smaller preorder (D1, D4).
   - Every level-`j` vertex of `S` has a predecessor in `S` that it does not dominate. Otherwise
     no edge enters `S ∩ dom-subtree` from the rest of `S`, by D2. Then `S` would equal
     `{n} ∪ NL n`, a single class (D7).
   - For `h`, that predecessor `m` is a DFS descendant (D6), so the edge is a back edge.
   - The test reads `find m`, not `m`. `find m ∈ S`; `h` does not dominate `find m` (by D5, or
     because two level-`j` vertices are distinct); and `find m` is a DFS descendant of `h` (D6).
   - The flag is therefore not needed for correctness: SGL's level test is complete. This is the
     SGL paper's lemma, here re-proved.
4. **SCC step lemma.** The quotient SCCs are the `SCC_j` components (D8). The new ones are exactly
   `Top j S` (D7). `minpre` over representatives equals `minpre S` (D6). This re-establishes
   INV(j).
5. **Final theorem `sgl_spec_correct`.** INV(0) plus termination (a finite level loop, and
   `ru_run_exists` for each body) give `out.par = SpecPar`, `out.typ = spec`, and
   `out.cluster = spec`.

## 5. Steensgaard structure (module `SteensgaardLevels.lean`, about 800 lines)

Work on the existing recursion `SteenReg E r S0 A S` (`SteensgaardRecursion.lean`; region `S`,
removed-entry predicate `A`). The output arrays of `steensgaard_loops`, for a region `S` with
header `h`:

- `h`'s parent is the header of the enclosing region.
- Every other vertex of `S` that is not in a child region has parent `h`. This includes the
  secondary entries: the code first gives them `virtual_root` as parent, then the recursion
  overwrites it with `h`.
- The type is `REDUCIBLE` for one entry and `IRREDUCIBLE` for two or more.
- `entries h` is the entry set.

Define `SteenOut` relationally from `SteenReg`, then prove the following. All of them are
probe-checked.

- **S0a `entries_external`.** Every entry of a non-top region has a predecessor outside the region
  in `E`; every predecessor from outside the region lands on an entry.
  - An external predecessor outside the parent region would make the vertex an entry of the
    parent region. Its incoming edges would then be cut, so it could not lie in a nontrivial
    inner region.
- **S0b `header_minpre`.** The header is `minpre S`. The DFS parent of `minpre S` is outside `S`,
  so `minpre S` is an entry; when there are several entries the minimum-preorder one is chosen.
- **S0c `entries_no_inner_dom`.** No vertex of `S` strictly dominates an entry of `S`.
  - Induction over `SteenReg`. For an entry `e` with external predecessor `f ∈ Q` (the parent
    region), suppose `d ∈ S`.
  - A path inside the parent's cut graph, from an entry of `Q` to `f`, avoids `d`. If it passed
    `d`, `f` would be strongly connected with `S` in the cut graph.
  - The entries of `Q` are reached while avoiding `d`, by the induction hypothesis.
- **S0d `entry_min_level`.** Every entry has `lev = min (lev over S)`, and all entries share it.
  - By S0c, an entry's strict dominators are outside `S`, and (D5-like) these are common to all
    of `S`.
- **S1 `level_region_iff`.** Let region `S` have header `h` and parent header `q`.
  - If `q` is absent or `lev q < lev h`, then `S = SCC_{lev h}(h)`.
  - Otherwise `lev q = lev h` and `S ⊊ SCC_{lev h}(h)`.
  - **Converse `levelscc_is_region`.** Every `SCC_j(v)` with at least two vertices and a level-`j`
    vertex is a region.
  - Proof of the converse: take the smallest region `P ⊇ C`. If `C` contains no entry of `P`,
    then `C` sits in a child region, which contradicts minimality. So `C` holds an entry, whose
    level is `j`. A vertex of `P \ C` would put a vertex of level `< j` on a cycle through `C`,
    contradicting S0d.
- **S2 `single_entry_natural`.** A single-entry level region with header `h` equals
  `{h} ∪ NL h` (D7).
- **C1 `climb_rep`.** For `lev z > i`, the converter's `findLoopParent` climb (follow Steensgaard
  parents while the parent's level is `> i`) ends at `rep i z`.
  - The regions containing `z` form a chain, and their header levels never increase going
    outward (S0d).
  - The climb ends at the header of the largest region of minimum level `> i`.
  - By S1-converse, that region is `SCC_{i+1}(z)`; by S0b, its header is `minpre`.
  - Formalize the climb with `ClimbTo`/`ConvIn` from `SglConversion.lean`, using a second guard
    for `findLoopParent`.
- **C2 `anchor_iff_top`.** `needFlatten h` holds (type `IRREDUCIBLE`, and the parent is absent or
  of lower level) iff `h = minpre S` for some `Top (lev h) S`.
  - By S1, a two-entry level region has at least two level-`j` vertices (its entries).
  - Conversely, a single entry dominates, so it is the only level-`j` vertex.

## 6. P2: the converter computes `SglSpec` (module `SglConverter.lean`, about 1,200 lines; split into two files if needed)

**Program model.** The converter is the dominator-level sweep of `lnf_offline.steensgaard_to_sgl`:

1. The `checkx` climb (`ClimbTo`).
2. The touched test.
3. The back-J seeds via `findLoopParent`.
4. `reachUnder` as `RUIn`, with `rep := climb` and `ext y z := ∃ u, entries y u ∧ E z u`.
5. The rewrites: remove from the old cluster set, set the parent, set the type.
6. The flatten write.

**Lemmas.**

- **P2a `conv_reach_eq`.** For a touched `x` with back-J predecessors, the body is
  `{rep (lev x) v | NL x v} \ {x} = {v | SpecPar v x}`.
  - Same proof as `sgl_reach_eq`, with C1 in place of INV.
  - The `ext` predecessors are the entries of the region of the representative. By S0a and S1
    those are exactly the vertices of the class that have predecessors outside it.
- **P2b `touched_iff`.** `x` is touched iff `x` lies in a cluster component.
  - Formally: `x` has Steensgaard type `IRREDUCIBLE`, or the innermost level region properly
    containing `x` has an anchor header (C2).
  - The `checkx` climb crosses exactly the same-level regions (S1), so it stops at the innermost
    enclosing level region.
- **P2c `untouched_agree`.** If the innermost level region containing `x` is single-entry or
  absent, the Steensgaard parent and type of `x` already equal `SglSpec`.
  - By S2 that region is `{n} ∪ NL n`. Its children are the `SCC_{lev n + 1}` classes inside it,
    because the cut graph of a single-entry region is the region minus `n`.
  - The child headers are the representatives `rep (lev n) v`, so `SpecPar` is `n`.
- **P2d `flatten_exact`.** A vertex that is flattened and never reparented is exactly a spec
  cluster member. A flattened vertex that is later reparented has a spec parent, and the
  converter's removal walk deletes it from the cluster set.
- **P2e.** No vertex is reparented twice, by `specPar_unique` and P2a.
- **Final theorem `sgl_conversion_correct`:**
  `converter (steensgaardOut G) = SglSpec G = sgl G` (with P1).

## 7. Cost (closes the cost half of the row and FIXES I19)

- **The sweep.** It is already proved that the coded sweep is `Θ(n·depth)` on the chain family
  (`chain_total`) and that the climb tabulates (`climb_rec`). Add `memo_sweep_cost`: one pass in
  dominator-tree order fills `checkx` with at most `n` steps in total.
- **Reach-under work.** By P2e each vertex is a body element of exactly one `x`. Each body
  element `v` scans its own predecessors plus the predecessors of its class's entries. The bound
  is `Σ_x (edges entering {rep(lev x) v | NL x v}) ≤ m·(depth + 1)`; the `ru_run_exists` measure
  gives termination. State the computational model per `ROUND_PLAN.md`.
- **Paper sentence.** "adds an `O(n)` dominator-level sweep plus region reach-under work" is true
  for the memoized sweep; the region work is `O(m·depth)`. This is a revision note (I19), not an
  erratum: the paper is unpublished.

## 8. What the plan does not need

- No union-find cost theory: `find` has unit or `α(n)` cost, as the paper states.
- No proof of Tarjan's SCC algorithm: the SCC subroutine is specified by its output, as cited.
- No Python: the arrays are the abstract outputs.

## 9. Status (2026-11-13): M01-M04 DONE

All of sections 3-7 are proved (LNF/Irreducible/SglConvA-R, 135 modules, axioms propext/choice/Quot.sound): the converter
equals the specification and the direct SGL run (`sgl_conversion_correct`, `sgl_conversion_eq_direct`,
`sgl_conversion_main`), the Steensgaard arrays exist and are unique (`SglConvL`, laminarity), the memoized sweep is
`n` steps (`memo_sweep_cost`), the reach-under work is at most `n + 3(D+1)m` with `D = 2n+1` (`reach_under_total_cost`),
removal walks at most `nW` (`converter_cost_depth`), and reducible states are returned verbatim
(`sgl_view_reducible_verbatim`). Rows `sgl_conversion` and `views_scope` are verified/exact; FIXES I19 carries the revision
note. Modelling choices: SCC routine cited as a black box, union-find abstract, `0` encodes no parent, unit-cost pseudo-code model.
