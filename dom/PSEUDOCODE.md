# Correspondence: dissertation pseudocode (Figure `alg:dec-idom`) <-> Lean model

The Lean model is `Dom/Decremental/TreeModel.lean` (definitions), `TreeRun`/`TreeBound`/`TreePair`/`TreeDec`
(theorems), `Discovery.lean` (the capstone `sgl_dec_main`).  The only deviation from the printed pseudocode is the
**meet** (line marked ★), see `ERRATA.md` §B.

| pseudocode (appendix) | Lean | note |
|---|---|---|
| inputs `DomTree`, `pred` | graph `G` before the deletion, `Dec.opar` (old idom), `Ctx.Pred w q := G' q w ∧ Reach G' r q` | `p ∉ DomTree` ⇔ unreachable: skipped by `Pred` |
| `DomAffected` | `Ctx.Aff` = `Idf G r y ∧ sdomCnt = sdomCnt y` (`Ctx.ofDel`) | computed by `compute_idf`: `dec_discovery`, `sgl_dec_main` part 1 |
| `PseudoAffected[p]` | `Ctx.top p = some c` (`topOf`): the affected child of `z` above `p` | `top_spec` |
| `monitor[q] ∪= {w}` (first double loop) | `Mon zz x := Aff x ∧ zz ≠ x ∧ ∃ p, Pred x p ∧ top p = some zz` | |
| `work ← DomAffected`, all parents `z`, `changed = ∅` | `tinit C := ⟨fun _ => z, fun _ => False, Aff⟩` | |
| `w ← work.pop()` | any `w` with `s.wl w` (every pop order) | `TStep`, `tprogress` |
| `if p ∉ DomTree: continue` | `Pred` | |
| `d ← p if PseudoAffected[p] ∈ changed else PseudoAffected[p]`; defer if `d ∈ DomAffected ∧ d ∉ changed` | `Res (tval s) q` (term resolved) and `Img s w q := Pred w q ∧ Res q`; value of an image = its live ancestor chain (`ext_tval`) | |
| `cand ← LCA(cand, d)` fold | `Cand s w t` (deepest common live ancestor of the images; exists and is unique under `TreeOK`) | |
| ★ meet (not in the printed figure) | `MCand s w u`: `u = t` if `w` unresolved, `u = lca(t, par w)` if resolved | the one-line change |
| `if cand ≠ None ∧ (cand ≠ idom(w) ∨ w ∉ changed)` | `TStep.act` (`¬ chg w ∨ u ≠ par w`); else `TStep.same` / `skip` | |
| `changed ∪= {w}`; `remove_edge(idom w, w)`; `add_edge(cand, w)` | `actSt`/`hangSt`: `par := upd par w u`, `chg := chg ∪ {w}`; `lp` = live parent | |
| `for z ∈ DomAffected` ... `work ∪= {x ∈ monitor[z] | ...}` | `ReAdd` (moved ⇒ all affected `zz` that are live ancestors; else `zz = w`) | |
| final tree and J-edges (lines 250-253 of the code; implicit in "produces an updated `DomTree`") | `new_idom`, `new_jedge`, `unaff_idom`, `sgl_tree_final` | |
| detach case (code lines 157-169; not printed) | `Detach`, `Replay`, `replay_total` | |

Differences that do not affect any theorem: the Lean `Img` ranges over *reachable* predecessors after the deletion;
the pseudocode's "`p ∉ DomTree`" is the same test on the old tree (a vertex is in the tree iff reachable); the
pseudocode scans `z ∈ DomAffected` on every move, the model charges that scan as `(a + m_A)(n+1)` per move
(`tree_cost_pair`).
