# HANDOFF: finishing `dom/formal` (the four open obligations)

Written 2026-11-10 for the coding model that continues the Lean work.  Read `AGENTS.md` (repo and
`dom/`) first; every rule there applies (module headers, ≤10,000 lines per file, no
`sorry`/`axiom`/`native_decide`, guarded runner, one local build at a time, files only inside `dom/`,
commit only when asked, never push).  Build from `dom/formal`:

    python ../../lnf/formal/tools/memory_exec.py --stats .lake/dom_memory.json -- lake build
    lake env lean Audit.lean          # axiom audit (Audit is not a lake target)
    python -I ../tools/check.py       # from dom/formal, or `python -I tools/check.py` from dom/

Ground truth is `dominators.py` (read-only).  Line numbers below refer to it.

## Status update 2026-11-11 (Lean)

* **Obligation 1 (SGL-TREE-MEET): DONE in Lean** (`Dec/Anc,TreeModel,TreeInv,TreeList,TreeRun,TreeBound,TreeDec`):
  `tinv_init`/`tinv_step`/`tprogress`, `tree_total`, `tree_final`, `tree_bounds` (acts ≤ |Aff|·n, pops ≤
  |Aff| + acts·(|Aff|+1)), `tree_pops_le_orig`, `tree_cost`, top-level `sgl_tree_dec`; **M6b done**
  (`Dec/TreePair.lean`: `psi_mono`, `psi_drop`, `tree_pops_pair`: `pops ≤ |Aff| + m_A·(n+1)`, `tree_cost_pair`,
  top-level `sgl_tree_pairs`).
* **Obligation 4, J-edge/tree part: DONE in Lean** (`Dec/Final.lean`): `unaff_idom`, `new_idom`, `new_jedge`,
  `exists_np`, `sgl_tree_final`, `sgl_final_update` (ORIG/MON).  Not done: relative (z-relative) sets §1.1 and the
  `immDom` search loop §1.2 (the Lean sets are full dominator sets).
* **Obligation 2 (detach replay): DONE in Lean** (`Replay/Walks,Detach,IdfR,Step,Chain,Calls,Main`; `Delete/General` edge-set deletion; `Ctx` generalized): `detach_iff`, `reach_g'_iff`, `reroute`, `replay_cov`, `Ctx.ofRem`, `replay_exists`, `replay_total` (tree + J-edges on V\R = those of G-(x,y)), per-call `Dec.ctx_*`.
* **Obligation 3 (weighted per-pop cost ORIG/MON): DONE** (`Dataflow/Cost`, `Decremental/Cost`): O(m^2 n^3) unit cost, no O(mn).  **Obligation 4 immDom/relative sets:** criterion level done (`Decremental/ImmDom`); step-by-step relative-set simulation not done.
* **Scope ruling 2026-11-11 (user):** only the dissertation appendix algorithm (Fig. `alg:dec-idom`) is published; code is pseudocode; ORIG/MON, relative sets, immDom loop are baselines and closed by decision.  Closing items: `Decremental/Discovery.lean` (`dec_discovery`, capstone `sgl_dec_main`), `COMPARISON.md` (corrected table + measurements `verify/bench_rebuild.py`), `PSEUDOCODE.md`, `../dom_paper/dissertation/appendix_patch.tex` (private), ERRATA rewritten as formalization notes.
* **Comparison with the literature:** all proved bounds are weaker than O(m) recomputation; TREE-MEET's pop bound is linear in m_A (ORIG: a^2 n) but its total cost bound is of the same order as ORIG's; no asymptotic win is claimed.
* **Nothing open for the dissertation algorithm.**
* `dominators.py` is unchanged; the user will patch code and paper later (new experiments needed).

The table below is the original handoff status.

## Status at handoff

| # | obligation | mathematical status | what to code |
|---|------------|---------------------|--------------|
| 4 | final idom extraction (`immDom`), J-edge update, Python's z-relative sets | **resolved** (§1) | all of it |
| 3 | per-pop cost of the decremental loops | **resolved** for ORIG/MON (§2) and TREE-MEET (§4.6) | weighted run + bounds |
| 2 | detach/replay (`y` loses all entries) | **resolved** (§3), verified on 2590 replay steps | generalized context + replay chain |
| 1 | SGL-TREE loop | **resolved** for the repaired rule TREE-MEET (§4.4, ERRATA B): K3/DOMSUB, acyclicity, partial correctness, act bound `count Aff·n` and pop bound are all proved on paper **without hypotheses**.  The unpatched rule is reference only: its bound needs the open `TreeNRP`, and `TreeNET` is false | §4.1-4.4.3 and §4.6, for TREE-MEET |

**No open problem remains.**  The unpatched TREE rule (line 230 of `dominators.py`) has no proved bound.  Its
termination needs the open hypothesis `TreeNRP` (§4.4.5), and the earlier `TreeNET` is false: the *gather-exit*
counterexample `verify/tree_research/ub_ctr2.py` (ERRATA D).  The algorithm is therefore **repaired**.
* *The repair (TREE-MEET, §4.4.1, ERRATA B).*  A resolved vertex moves to the meet `lca(t, par w)` of its candidate
  and its current parent.
* *Consequences.*  Every move goes strictly up, and every live chain only shrinks (§4.4.2 M4).  So acyclicity is
  immediate, and the act bound `count Aff·n` and the pop bound follow from a depth potential.  The correctness
  proofs of §4.2-4.3 transfer with `t ↦ u`.
* *Behaviour.*  TREE-MEET coincides with the unpatched rule on every random update tested (§4.4.1).
* *What to code.*  Code TREE-MEET, with no hypothesis structures.
* *Reference implementation.*  `verify/tree_meet.py`.
* *`dominators.py`.*  It is read-only here.  The one-hunk edit is `patches/dominators_tree_meet.patch` and is the
  user's decision.  Until it is applied, the Lean TREE model follows `verify/tree_meet.py`, not line 230.
* *Withdrawn.*  `TREE-UB` stays withdrawn (ERRATA D).  Do not formalize `HOrd`, `TreeNRP` or the `κ` material
  (§4.4.4-4.4.5); they concern the unpatched rule only.

Recommended order: §1 → §2 → §4.1-4.3 (+4.6) → §3.  §3 is last because it needs the context generalization of
§3.2, which §1/§2/§4 do not.

---

## 1. Obligation 4 — final idom extraction, J-edges, relative sets (ORIG/MON lines 288-296; TREE 250-253)

### 1.1 Relative sets
Python stores `domSt`/`domDy` **relative to `z`**: `calcDoms(z, ∅, None)` (lines 257-265) starts the path at
`z`, so every stored set is the full set intersected with `Sub(z) := {d | Dom G r z d}`.  Facts:

* Every reachable predecessor `p` of an affected `w` satisfies `Dom G r z p` (entry lemma, `w ≠ z`), so
  line 269 (`allAncestors` for `p ∉ domSt`) is never executed for reachable predecessors.  Prove this
  (`entry` + `hAff`) and model only the `calcDoms` branch.
* Write `K := {d | Dom G r d z ∧ d ≠ z}` (strict ancestors of `z`).  Every term `Ext q` and every
  resolved value of a run satisfies `S ∩ ¬Sub(z) = K`.  Prove this by induction on `WL.Run`: true for
  `Ext` of the old dominators, and preserved by `{w} ∪ ⋂` because all intersected terms share the
  same outside part.
* Hence `rel S := S ∩ Sub(z)` is injective on such sets, commutes with `∩`, `∪` and `{w} ∪ ·`, and
  maps the Lean run (full sets) step for step onto the Python run.  The tests `domDy[w] != domTemp`
  (line 282) and `len(domDy[z] - {z} - domTemp) != 0` (line 287) agree under `rel`.

Lean: `Dec/Relative.lean`, with `rel`, `outside_eq` (the run invariant) and `rel_run` (simulation).
You can state `rel_run` as "the Python-relative run is the image of the `WL.Run`".  It is enough to prove
`rel_inj_on` and `rel_Fo` (`rel (Fo val w) = FoRel (rel ∘ val) w`).

### 1.2 `immDom` search (lines 289-292)
`allDoms = domDy[w] - {w}`.  The search picks the `u ∈ allDoms` with
`|allDoms| = |domDy[top u or u] ∪ domSt[u]|`, i.e. `|rel Tgt(w)| - 1 = |rel Tgt(u)|`.  At the fixed point
the right-hand set is `rel Tgt(u)` (§1.1 + `fixed_eq_tgt` + `ext_tgt`).  Theorem: the predicate holds
**iff** `IDom G' r u w`.

* `⇐`: `sdomCnt_idom`.
* `⇒`: `u` is a strict dominator of `w`, `sdomCnt w = sdomCnt u + 1`, then `idom_of_level`
  (`Inc/Update.lean`).

Cardinalities: `|rel Tgt(v)| = sdomCnt G' r v + 1 - sdomCnt G' r z` for `v ∈ Sub(z)`.  Define the
cardinality with `cntP` over `List.finRange n`.  The match is unique, so the Python iteration order and
`break` are irrelevant.  The match always exists because `z ∈ allDoms`.

### 1.3 Tree and J-edge update (lines 293-296; TREE 250-253)
For affected `w`, the old parent is `z` (`aff_idom`).  `immDom != z` ⇔ `w` moved.  Statement (analogue of
`inc_jedge`):

    JEdge G' r p w ↔
      (JEdge G r p w ∧ ¬(p = x ∧ w = y) ∧ ¬(Aff w ∧ idom' w ≠ z ∧ p = idom' w))
      ∨ (Aff w ∧ idom' w ≠ z ∧ p = z ∧ G' z w)

The ingredients are already proved:
* `idom' = idom` off `Aff`: `cover_hcov` + `dom_del_loc` + `dom_sub` for vertices strictly inside a block.
* Line 171 removes `(x, y)` from `jsucc` iff `x ≠ idom y`.  If `x = idom y` the edge was a tree edge, so
  in neither set.

The TREE branch writes the same update with `olddom[w] = z`.  Put this in `Dec/Final.lean`:
`immDom_iff`, `final_tree`, `final_jedge`.  Then add `sgl_orig_final` / `sgl_mon_final`, the versions of
`sgl_orig_dec` / `sgl_mon_dec` that conclude with the updated parent function and J-relation.

## 2. Obligation 3 — per-pop cost (ORIG/MON)

Unit-cost model (PLAN.md):
* a predecessor inspection costs 1;
* a set operation (intersection/union/compare) costs `n + 1`;
* ORIG's re-add costs `m`;
* MON's re-add costs `n + 1` per monitor element tested (the set difference at line 287).

Per pop of `w`: `(1 + indeg' w)(n + 1)`.  Per move: ORIG `m`; MON `|monitor w|(n + 1) ≤ m(n + 1)`.

Lean (`Dataflow/WRun.lean`): a weighted run `WRun κ μ` that is `WL.Run` plus an accumulated cost
`Σ_pops κ w + Σ_moves μ w`.  Prove `WRun ↔ Run ∧ cost ≤ p·κmax + c·μmax`, then instantiate with
`κmax = (1 + n)(n + 1)` and `μmax = m(n + 1)`, using `orig_pops_le` for `p`.  `c` (moves) is at most
`m(n+1)` by the rank potential: extract `orig_moves_le` from the existing proof of `orig_pops_le`.
Result:

    cost ≤ (m(n+1)(m+1) + m)(n+1)² + m(n+1)·m(n+1)

This is **polynomial, not O(mn)**.  Keep ERRATA item 4 (the README's O(mn) is not established).
`mon_sim` transfers the pop/move counts from ORIG to MON.  The per-move re-add cost is MON-specific, so
bound it directly.

## 3. Obligation 2 — detach/replay (lines 157-169)

### 3.1 The case and the invariant
Condition (line 159): `x = idom y` and every reachable pred of `y` other than `x` lies in `subtree(y)`.
* Prove: this ⇔ `¬ Reach G' r y`.
* Prove: then `R := subtree(y)` (old) is exactly the set of vertices unreachable in `G'`.
* No edge enters `R` from outside except `(x, y)` (entry lemma).
* Edges leaving `R` to `b ∉ R` are J-edges, so `jtargets` = all such `b`.

Python deletes `R` and calls `do_dec(None, b_i)` for each target `b_i` still in the tree.  Let `A_i` be the
affected set of call `i` (compute_idf on the current tree without `R`, at `level(b_i)`), `P_i = A_1 ∪ … ∪ A_i`,
and

    H_i := G − {(s, b) | s ∈ R, b ∈ P_i}       (note: (x, y) is still present; R stays reachable)

**Invariant (verified on 2590 replay steps for ORIG/MON/TREE, `verify/tree_research/replay_inv.py`):** before
and after call `i`, `tree = Dom(H_i)` restricted to `V ∖ R`, and the J-edges are those of `H_i` on `V ∖ R`.

* Base: `H_0 = G`.
* Step: call `i` is exactly the decremental update for the **edge-set deletion** `H_{i-1} → H_i`.  Every
  removed edge ends in `A_i`, and every vertex of `A_i` is a child of `z_i = idom_{H_{i-1}}(b_i)`
  (`aff_idom` generalized).
* End: `P_k ⊇` every J-target, so in `H_k` the set `R` has no edge to `V ∖ R` (tree edges of `R` stay
  inside `R`).  Hence `Dom(H_k)|V∖R = Dom(G')|V∖R`.  Every walk to `v ∉ R` in `H_k` that enters `R`
  never leaves it, so it can be cut.

### 3.2 Generalization needed
`Dec.Ctx` has `G' := G.del x y`.  Introduce a context over an arbitrary sub-graph `G'` with these fields:
* `hsub : G' ≤ G`
* `hdel : G a b ∧ ¬ G' a b → Aff b` (every removed edge enters an affected root)
* `hreach : Reach G r v → Reach G' r v`
* `z`, `Aff`, `top`, `hAff`, `top_spec`, `hcov` as before.

Re-prove the few lemmas that used `del` specifically: `PthL.del_walk`, `dom_del_loc`, `dom_sub`, `reach_del`.
Their generalized forms follow from `hdel`: a walk that uses no removed edge is a `G'` walk, and removed edges
only enter affected roots.  Then make `Ctx.ofDel` an instance (single edge `(x, y)`, `Aff` from IDF).
`orig_correct`/`mon_correct`/`fixed_eq_tgt` only use the context through these lemmas.

### 3.3 Coverage for the replay call
Claim: for call `i`, a child `c` of `z_i` whose dominators change between `H_{i-1}` and `H_i` lies in
`{b_i} ∪ IDF(b_i)` computed on the DJ-graph **restricted to `V ∖ R`**.  Proof: as in `cover_hcov`, a new
dominator `d` of `c` (with `d ∉ R`) yields an `H_i` walk `b ⇝ c` avoiding `d` and `z_i`.  If that walk
entered `R`, it did so through `(x, y)` and left `R` by a final edge `s → t` with `t ∉ A_i`.  Replace the
segment from the first visit of `y` to `s` by an internal `R` walk (`y` reaches all of `R` inside `R`).
That gives an `H_i` walk avoiding `d` that reaches `c` without the removed edges, which contradicts the
choice of `d`.  So the walk can be taken in `V ∖ R`, and `idf_of_walk` on the restricted graph applies.
Lean: `Dec/Replay.lean` with `replay_step` (one call) and `replay_correct` (the chain over the `jtargets`
list, any order).

For TREE-MEET, state §4.2 and §4.4.2 over the generalized context from the start.  They use only "images stay
images" and "removed edges enter affected roots only".  Acyclicity (M1), SHRINK (M4) and the bounds (M5/M6) do not
mention the deleted edge, so `replay_step` terminates with the same bounds, per call.

---

## 4. Obligation 1 — SGL-TREE (lines 205-253)

### 4.1 Model (faithful to the Python)
Notation used below: `X := {v | Anc s v w}` is the live subtree of the popped `w`, `D(w)` its set of
resolved predecessor images, and `t` the candidate (the Python `domTemp`).

**Context.** Extend the deletion context with the old parent function `opar` (`IDom G r (opar v) v` for
reachable `v ≠ r`, and `opar r = r`).

**State** `St`:
* `par : Fin n → Fin n` — the live parent, used only on affected vertices;
* `chg : Fin n → Prop` — Python `changed`;
* `wl : Fin n → Prop` — Python `changes`.

**Live parent and ancestry.**
* `lp s v := if Aff v then s.par v else opar v`.
* `Anc s v d` (`d` is a live ancestor-or-self of `v`) `:= ∃ k ≤ n, (lp s)^[k] v = d`.
* `TreeOK s := ∀ v reachable, (lp s)^[n] v = r`.
* Recommendation: the iterate form, not an inductive; it makes chains finite lists and gives `lca` for free.

**Validity and value.**
* `Valid s v := ∀ a, Aff a → Anc s v a → s.chg a`.
* `tval s c := if s.chg c then some (Anc s c) else none` (`Anc s c` as a set of `d`).
* Then `C.Res (tval s) q` is Python's "not skipped" test at lines 226-227.
* Prove `ext_tval`: for resolved/valid `q`, `C.Ext (tval s) q d ↔ Anc s q d`.
  * Block rigidity: `lp` of a static block vertex is `opar`, its chain runs through its block root `c`,
    and `Dom G c d ∧ Dom G d q` is the in-block part.
  * Static top vertices: `Anc s q d ↔ Dom G r d q`, because the old chain meets no affected vertex.

**Candidate (`domTemp`).**

    Cand s w t := (∃ q, Pred w q ∧ Res (tval s) q)
                  ∧ (∀ q, Pred w q → Res (tval s) q → Anc s q t)
                  ∧ ∀ e, (∀ q, Pred w q → Res (tval s) q → Anc s q e) → Anc s t e

Python's pairwise `lca` folding computes the unique such `t` when `TreeOK s`.  Prove existence and
uniqueness under `TreeOK`.

**Step (TREE-MEET, §4.4.1)** — pop a `w` with `s.wl w`.  Here `u` is the *meet target*: `MCand s w u` (§4.4.1),
i.e. `u = t` for an unresolved `w` and `u = lca_s(t, par w)` for a resolved one.
* `skip`: no resolved pred ⇒ `wl := wl ∖ {w}`.
* `same`: `MCand s w u`, `s.chg w`, `u = s.par w` ⇒ `wl := wl ∖ {w}`.  This is the "benign" branch of
  line 249.
* `act`: `MCand s w u`, `¬ s.chg w ∨ u ≠ s.par w` ⇒ `s'` with
  * `par := upd par w u`;
  * `chg := chg ∪ {w}`;
  * `wl := (wl ∖ {w}) ∪ ReAdd`, where (all evaluated in `s'`, `moved := u ≠ s.par w`)

        ReAdd x := ∃ zz, (if moved then Aff zz else zz = w) ∧ Anc s' zz w ∧ Mon zz x
                         ∧ (¬ s'.chg x ∨ (¬ Anc s' (s'.par x) zz ∧ ¬ Anc s' zz (s'.par x)))
        Mon zz x := Aff x ∧ zz ≠ x ∧ ∃ p, Pred x p ∧ C.top p = some zz        -- lines 213-219

  `lca(a, b) ∉ {a, b}` is "incomparable", hence the last conjunct.

**Init:** `par := fun _ => z`, `chg := ∅`, `wl := Aff`.  Runs: `TRun s k s'` (k pops), plus a move counter.

### 4.2 Lower-bound invariants — fully proved on paper; prove in `Dec/TreeInv.lean`
Write `Tgt v d := Dom G' r d v` (the target), `chain s v := Anc s v`, `X := {v | Anc s v w}`.

* `VR`: `s.chg a → Valid s a`.
* `UNRES`: `¬ s.chg a → s.par a = z`, and no vertex outside `a`'s old block has a live ancestor in that block.
* `LISTU`: `¬ s.chg a ∧ (∃ q, Pred a q ∧ Res q) → s.wl a`.
* `K3` (soundness): `Valid s v → Reach G' r v → Tgt v d → Anc s v d`.
* `DS` (DOMSUB): `Valid s w → Valid s v → Reach G' r v → Anc s v w → Tgt v d → ¬ Anc s d w → Tgt w d`.

**Rehang lemma** (the workhorse; needs `TreeOK s` and `¬ Anc s t w`).  After `act` at `w`:
* for `v ∈ X`: `Anc s' v d ↔ (Anc s v d ∧ Anc s d w) ∨ Anc s t d`;
* for `v ∉ X`: `Anc s' v d ↔ Anc s v d`;
* `TreeOK s'` holds;
* subtrees of vertices in `X` are unchanged.

**Initial state.**
* Valid vertices are the static top vertices (`top v = none`), whose chain is the old dominator chain,
  and `Tgt = old Dom` there (`ext_tgt`).
* `K3`: immediate.
* `DS`: `d, w ∈ Dom(v)` are comparable (`dom_total`).  If `Dom G w d`, then `d` is static top and in
  `liveSub(w)`: contradiction.  Hence `Dom G d w`.
* `VR`, `UNRES`, `LISTU`: immediate (`wl = Aff`).

**Key fact (*)** used twice: if `d ≠ w` and `Tgt w d`, then `d ∈ chain s t`.  Each `q ∈ D(w)` is a
reachable pred of `w`, so `Tgt q d` (`dom_eq`).  `q` is valid (`VR`/`Res`), so `Anc s q d` (`K3`).
`Cand.deepest` then gives `Anc s t d`.

**K3 preserved by `act`** (assume `¬ Anc s t w`).  Only `v ∈ X` change.  Let `d ∈ Tgt(v)`.
* If `v` was valid: `K3` gives `d ∈ chain(v)`.  If `d ∈ X` it stays.  Otherwise `DS(w, v)` gives
  `d ∈ Tgt(w)`, `d ≠ w`, and (*) gives `d ∈ chain(t) ⊆ chain'(v)`.
* If `v` became valid (first resolution of `w`, `X` = old block of `w`): `dom_sub` gives
  `Tgt(v) = Dint(w, v) ∪ Tgt(w)`; use (*) for the `Tgt(w)` part.

**DS preserved by `act`.** Pair `(w', v)` valid in `s'`, `Anc s' v w'`, `d ∈ Tgt(v)`, `¬ Anc s' d w'`:
* `v ∉ X`: then `w' ∉ X` and `Anc s v w'`.  If `d ∉ liveSub_s(w')`, old `DS`.  If `d ∈ liveSub_s(w') ∩ X`:
  `K3` puts `d ∈ chain(v)`, so `v ∈ X`, contradiction.
* `v, w' ∈ X`: the subtree of `w'` is unchanged, so old `DS`.  For a newly valid static block, use
  `dom_sub` + `dom_total` inside the block.
* `v ∈ X`, `w' ∉ X`: then `w' ∈ chain(t)`, and `liveSub_{s'}(w') ⊇ liveSub_s(w') ∪ X`, so `d ∉ X` and
  `d ∉ liveSub_s(w')`.  `DS(w, v)` (or `dom_sub`) gives `d ∈ Tgt(w)`, `d ≠ w`.  Take any `q ∈ D(w)`:
  `Tgt q d` (`dom_eq`) and `q ∈ liveSub_s(t) ⊆ liveSub_s(w')`, so old `DS(w', q)` gives `d ∈ Tgt(w')`.

**`skip`/`same`:** only `wl` shrinks, so nothing to prove for `K3`/`DS`.

**`VR`/`UNRES`/`LISTU`:**
* `t` is valid: it lies on the chains of valid vertices.  Hence nothing is ever hung under an unresolved
  block.
* `LISTU` on the first resolution of `c`: Python's loop at line 238 with `zz = w` and `w ∈ changed` re-adds
  every `x ∈ monitor[w]` with `x ∉ changed`, i.e. every unresolved vertex having a pred in `w`'s block.

Exhaustive check: `K3 ∧ DS` is inductive modulo cycles on 187k states (`tree_ind.py K3,DS rnd 300 7 0`;
the only counterexamples-to-induction are steps that would create a cycle, which TREE-MEET's (M1) of §4.4.2
excludes on every reachable state).

### 4.3 Partial correctness — `Dec/TreeCorrect.lean` (proved on paper; unconditional; TREE-MEET via §4.4.2 M3)

**Wants.**  For a resolved `a` with `Cand s a t`:
* `post s a t :≡ Anc s t (s.par a)`.  `a` is *stable* (`t = par a`) or *down-wanting* (`t` strictly below `par a`).
* `pre` is `¬ post`.  `a` is *up-wanting* (`t` a strict ancestor of `par a`) or *side-wanting* (`t` and `par a`
  incomparable).
* Under acyclicity, `post s a t ↔ chain(a) ⊆ {a} ∪ chain(t)`, i.e. `Le (tval s a) (Fo (tval s) a)`.

**Invariant `LISTP`** (replaces the false `TREE-UB.list`, ERRATA 7):

    LISTP : s.chg a → Cand s a t → ¬ Anc s t (s.par a) → s.wl a

*Init:* `wl = Aff`.  *`skip`/`same`:* nothing but `wl ∖ {w}` changes, and `same` leaves `w` stable.

*`act` at `w`* (candidate `t`, acyclic `¬ Anc s t w`, `X := liveSub_s(w)`, rehang lemma §4.2).  Fix `a` resolved
in `s'` with `Cand s' a t'` and `¬ Anc s' t' (par a)`; show `s'.wl a`.

1. **`a = w`.** Show `t' = t`, hence `post`.
   * If no image lies in `X`, nothing `w` sees changed and `t' = t` directly.  Otherwise:
   * Every image of `w` in `s'` has `t` as an ancestor.  Images in `X` (including the newly valid block images on
     a first resolution) pass `w`, then `par' w = t`.  Images outside `X` keep their chains.
   * Some image lies outside `X`.  Otherwise the old images (all in `X`) would have their deepest common
     ancestor at or below `w`, i.e. `t ∈ X`, contradicting acyclicity.
   * Let `e` be a common ancestor of all `s'`-images.  Then `e ∉ X`, since it is an ancestor of an image outside
     `X`.  For an `s'`-image in `X`, `e` is on its `s'`-chain outside `X`, hence `Anc s t e`.
   * If some old image is in `X`: `t ∉ X` lies on its old chain, so `Anc s (par w) t`, hence
     `Anc s (par w) e`.  So `e` is a common ancestor of all old images, and `Cand.deepest` gives `Anc s t e`.
2. **`a ≠ w` and `s.wl a`.**  Then `s'.wl a`, because `wl' ⊇ wl ∖ {w}`.
3. **`a ≠ w`, `¬ s.wl a`.**  `a` was resolved in `s` and has an old candidate `t_a`.  By `LISTP` at `s`,
   `post_s(a)`: `Anc s t_a (par a)`.  Three cases:
   * **(i) No `s'`-image of `a` lies in `X`.**  The new block images of a first resolution lie in `X`, so the
     images and their chains are unchanged, and `t' = t_a`.
     * If `a ∉ X`, `chain(par a)` is unchanged, so `post` persists: contradiction.
     * If `a ∈ X`, then `par a ∈ X`, and `post_s(a)` puts `t_a`, hence an image, into `X`: contradiction.
   * **(ii) `a ∉ X` and an image `q ∈ X`.**
     * `q`'s block root `zz` is affected and in `X` (block lemma: a static vertex in `X` has its block root in
       `X`), and `zz ≠ a`.  So `Mon zz a`, and `zz` is in the line-238 loop: `zz ∈ X` if `w` moved, `zz = w` if
       it did not (then `X = B(w)`).
     * `a` is resolved, so it is re-added unless `par a` and `zz` are comparable in `s'`.
     * Comparable: `par a ∉ X`, so `par a` is not below `zz`.  Hence `par a ∈ chain_{s'}(zz)`, and by rehang
       `Anc s t (par a)`.
     * Then every `s'`-image has `par a` as an ancestor.  Images in `X` go through `w` and `t`.  Images outside
       `X` are old images, below `t_a`, which is below `par a`.
     * `Cand.deepest` gives `Anc s' t' (par a)`, i.e. `post`: contradiction.  So `a` was re-added.
   * **(iii) `a ∈ X` and an image in `X`.**
     * `post_s(a)` puts `t_a` into `liveSub_s(par a) ⊆ X`, so all images are in `X` and `D` did not grow (no
       first resolution, since resolved vertices never hang in an unresolved block).
     * Ancestry inside `X` is unchanged (rehang), so `t' = t_a` and `post` persists: contradiction.

**Termination-state theorem.**  Let `s` be reachable with `s.wl = ∅`.  Every `act` step of the run is
acyclic by (M1) of §4.4.2.
1. All affected vertices are resolved (`LISTU` + the walk argument of `Solution.resolved`).
2. All are `post` (`LISTP`).  So `sat : Le (tval s c) (Fo (tval s) c)` holds: `chain c = {c} ∪ chain(par c)`
   and `chain(par c) ⊆ chain t_c = ⋂ image chains`, via `ext_tval` and `Cand`.
3. `above` is `K3`.
4. Lean refactor (small):
   * `fp_c` uses `red` only to learn that `Fo val c = some _` (line 106 of `Decremental/Solution.lean`).  Take
     that from `Fo_of_pred` plus `resolved` (which already uses only `sat`).
   * This gives `final_le'`/`fixed_eq_tgt'` with hypotheses `sat` and `above` only: a **post-fixed point**
     above the target is the target.
5. Hence `Anc s c d ↔ Tgt c d`, and `IDom G' r (s.par c) c` as before: `par c` affected (step 4),
   static (`ext_tgt`), block vertex (`dom_sub`); then `idom_of_level` or `idom_iff_nca_preds`.

Theorem `sgl_tree_dec …` (**no hypothesis**): every terminated reachable state has `par = idom'` on `Aff`.  Plus
the §1.3 J-update for TREE.  Termination itself is `tree_bound` and `tree_pops` (§4.4.2 M5/M6), with no hypothesis.

### 4.4 The repaired loop TREE-MEET: acyclicity, act bound and pop bound, all proved (2026-11-11)

**Formalize TREE-MEET, not the unpatched rule.**  The unpatched line-230 rule moves a resolved `w` to its candidate
`t` even when `t` and `par w` are incomparable (a *side move*).  With side moves the encoded dominator sets are not
monotone: in the gather-exit instances (§4.4.5) a vertex legitimately moves deeper than its old level.  Every
potential tried for that rule failed (`TreeNET` is false, ERRATA D), and its termination rests on the open
`TreeNRP`.  TREE-MEET removes side moves.  For TREE-MEET, correctness, acyclicity and the act and pop bounds are
all proved on paper without hypotheses.

#### 4.4.1 The change (ERRATA B)
Reference implementation: `verify/tree_meet.py`.  Proposed one-hunk edit of `dominators.py`:
`patches/dominators_tree_meet.patch`.  This hunk is not applied, because `dominators.py` is read-only for `dom/`.

When a *resolved* `w` is popped, meet its candidate with its current parent:

    u := if s.chg w then lca_s t (s.par w) else t

`w` acts iff `¬ s.chg w ∨ u ≠ s.par w`, and then sets `par w := u`.  The re-add rule of §4.1 is unchanged, with `u`
in place of `t` and `moved := u ≠ s.par w`.  Under `TreeOK`, `u = s.par w ↔ Anc s t (s.par w)`, which is `post`.  So:
* stable and down-wanting vertices take the `same` branch;
* up-wanting vertices move to `t`, exactly as before;
* side-wanting vertices move to `lca(t, par w)`, a strict ancestor of `par w`.

In Python this is two lines before line 230, and the `lca` is only computed when `domTemp != pred[w]`.

Lean (§4.1 model): add

    Meet s a b u := Anc s a u ∧ Anc s b u ∧ ∀ e, Anc s a e → Anc s b e → Anc s u e
    MCand s w u  := ∃ t, Cand s w t ∧ (if s.chg w then Meet s t (s.par w) u else u = t)

Then `act` uses `MCand s w u` with `¬ s.chg w ∨ u ≠ s.par w`, and `same` uses `MCand s w u` with
`s.chg w ∧ u = s.par w`.  `Meet` exists and is unique under `TreeOK`, like `Cand`.

**Behaviour.**  On random insert/delete sequences the meet never fires (`verify/tree_meet.py`, which reruns every
sequence with the unpatched rule):
* the pops, acts and moves are identical to the unpatched rule on 41,094 updates of 10-70-vertex graphs;
* the only extra cost is one `lca` per would-be move;
* the patched `dominators.py` agrees with Lengauer-Tarjan (`check_dom`) after each of 307,024 random deletions,
  including the detach/replay path.

It differs from the unpatched rule only where a side move would occur.  There TREE-MEET makes one up move, while the
unpatched rule makes a deeper move that a later act has to undo.

#### 4.4.2 Proofs
Notation (shared by §4.4.2-4.4.5):
* `T` (*top*) = vertices in no affected block.  `T` is closed under `par`, and chains of `T` vertices never change.
* `B(a)` = old block of `a ∈ Aff`.
* *visible* = `T ∪ ⋃_{a ∈ chg} B(a)`.
* `D_s(a)` = images: visible reachable preds.  An image stays an image forever, because `chg` only grows.
* `od u` = old depth (root = 1).
* `X = liveSub_s(w)`.

The popped vertex is `w`, with candidate `t`; `u` is its meet target.

**(M0) Meet facts.**  Under `TreeOK s`, `chain(u) = chain(t) ∩ chain(par w)` (the deepest common ancestor in a
tree).  At a resolved act, `u ≠ par w` and `u ∈ chain(par w)`, so `u` is a strict ancestor of `par w`.

**(M1) Acyclicity.**  This replaces `HOrd` and needs no ranks and no ghost.  An act preserves `TreeOK` if
`¬ Anc s u w`:
* *resolved `w`*: `u ∈ chain(par w)`, and `w ∈ chain(par w)` would close a cycle in `s`;
* *first resolution*: `u` is visible, hence `u ∉ B(w)`.  By `UNRES` no vertex outside `B(w)` has a live ancestor in
  `B(w)`, so `w ∉ chain(u)`.
  * `u` is visible because it lies on the chain of a visible image.  Chains of visible vertices stay visible by the
    invariant `VIS`: a resolved vertex hangs at a visible vertex.
  * `VIS` is preserved because `u` lies on the chain of an image; `T` and the old block edges are closed under
    `par`.

The rehang lemma (§4.2) then applies with `u` in place of `t`.

**(M2) §4.2 transfers, with `t ↦ u`.**  Only two places use the target.
* Key fact (*) becomes: `d ≠ w ∧ Tgt w d → d ∈ chain(u)`.  For a resolved `w`, the old (*) gives `d ∈ chain(t)`, and
  `K3(w)` gives `d ∈ chain(par w)`, since `chain(w) = w :: chain(par w)`.  Hence `d ∈ chain(u)` by (M0).  A first
  resolution has `u = t`.
* In the `DS` case `v ∈ X, w' ∉ X`, the step `w' ∈ chain(t)` becomes `w' ∈ chain(u) ⊆ chain(t)`.

**(M3) `LISTP` transfers, and its case 1 becomes trivial.**  The statement is that of §4.3.
* *Case 1 (`a = w`).*  Every `s'`-image of `w` has `u` as an ancestor.
  * Images in `X`, including the new block images of a first resolution, pass `w` and then `par' w = u`.
  * Images outside `X` keep their chains, which pass `t`, and `u ∈ chain(t)`.
  * So `Cand.deepest` gives `Anc s' t' u`, which is `post`.
* *Case 3(ii), comparable sub-case.*
  * `par a ∉ X`, so `par a ∈ chain_{s'}(zz) ∖ X = chain_s(u)`.
  * Images in `X` pass `u`, hence `par a`.  Images outside `X` lie below `t_a`, which lies below `par a`.
  * `Cand.deepest` gives `post`.
* Cases 2, 3(i) and 3(iii) are verbatim.
* The termination-state theorem of §4.3 is verbatim: `same` is exactly `post`.

**(M4) SHRINK.**  After an act at `w`:
* for `v ∉ X`, `chain(v)` is unchanged;
* for `v ∈ X`, `chain'(v) = (chain(v) ∩ X) ∪ chain(u)`.

At a resolved act, `chain(u) ⊊ chain(par w) = chain(v) ∖ X` (M0), so **every chain in `X` strictly shrinks**.  At a
first resolution, `X = B(w)` (by `UNRES`) contains no visible vertex.  Hence the chain of a visible vertex never grows.
It strictly shrinks exactly when a resolved ancestor moves.

**(M5) Theorem `tree_bound` (no hypothesis).**  Total acts `≤ count Aff · n`.
* Define `Φ s := Σ_{a ∈ Aff} (if s.chg a then card (chain_s a) else n + 1)`.
* Each `card (chain_s a)` lies in `[1, n]` (`TreeOK`: the chain is a simple path containing `a`).
* A first resolution lowers `w`'s term from `n + 1` to at most `n` and leaves the other terms unchanged.
* A move strictly lowers `w`'s term and does not raise any other term (M4).
* So `Φ` drops by at least 1 per act, from `Φ s₀ = |Aff|·(n + 1)` down to at least `|Aff|`.

Sharper, on paper: `K3` puts `z` on every resolved chain, and `chain(a) ∖ chain(z) ⊆ Sub(z) ∖ {z}`.  So `w` acts at
most `|Sub(z)| − 1` times, and its moves number at most its depth below `z` at first resolution minus its depth below
`z` at the end.

`TreeNRP` is a corollary: a parent that leaves `w`'s chain never returns, because the chain only shrinks.

Lean: chains as `Finset.univ.filter (Anc s a)`.  Prove SHRINK as `Anc s' v d → Anc s v d` for visible `v`.  For
strictness use `s.par w ∈ chain_s(w) ∖ chain_{s'}(w)`.

**(M6) Pop bound.**
* *(a) Lean-friendly.*  A non-act pop only removes a listed vertex, and `wl ⊆ Aff`.  So at most `|Aff|` non-act
  pops occur between consecutive acts, and `pops ≤ (acts + 1)·|Aff| + acts ≤ |Aff|·(|Aff|·n + 1) + |Aff|·n`.
* *(b) Sharper, on paper.*  An act inserts `x` into `wl` only through a predecessor `p` of `x` in some `B(zz)` with
  `zz ∈ X`.
  * If the act is a first resolution, `zz = w`.  `B(w)` becomes visible, which happens once per block.
  * Otherwise `zz` is resolved, `p ∈ X`, and `chain(p)` strictly shrinks (M4).
  * So `x` is inserted at most `indeg'(x)·n` times, and `pops ≤ |Aff| + m_A·n` with `m_A := Σ_{x ∈ Aff} indeg'(x) ≤ m`.

Together, the loop terminates from every reachable state under every pop order, with no hypothesis.

**Evidence** for (M0)-(M6), all pop orders, exhaustive (`verify/tree_research/ub_meet.py`).  Checked on every
transition and state:
* every resolved move goes to a strict ancestor;
* every resolved chain is weakly shrunk by every act;
* `K3` and `LISTP`;
* the terminal trees are correct;
* no pop cycle;
* acts `≤ |Aff|·|Sub(z)|`.

Results (2026-11-11, 0 failures of every check, no pop cycle, no wrong terminal tree):
* `hand11`: 5,733 states, longest run 21 acts;
* the 395 families: all complete, 622,172 states, longest run 26 acts;
* `ctr1`/`ctr2` (gather-exit): 195,923 states, longest run 31 acts;
* the 40 hill-climbed gather-exit instances (`ub_climb.py` DANGER lines): all complete, 709,054 states;
* extended motifs (`motif 300 11`): 243 complete instances plus 57 capped at 150k states (the capped ones are checked
  only on the states explored), 10.1M states, longest run 34 acts.

Random and adversarial pop orders (`ub_meet_sim.py`, which checks UPMOVE, SHRINK, terminal correctness and the bound
on every act):
* 3,020 runs on 14-30-vertex graphs;
* 950 adversarial runs (`ADV=1`);
* 20,000 runs on `ctr1`/`ctr2`, half of them adversarial.

At most 7 acts by one vertex, and at most 19 % of `|Aff|·|Sub z|`.  The total act counts are within 1.5 % of the
unpatched rule on the same instances (sometimes lower, sometimes higher).

#### 4.4.3 Lean layout for TREE
* `Dec/TreeInv.lean`: the §4.2 invariants, `TreeOK` (M1) and the rehang lemma.
* `Dec/TreeCorrect.lean`: `LISTP` (M3) and the termination-state theorem `sgl_tree_dec`.
* `Dec/TreeBound.lean`: SHRINK (M4), `tree_bound` (M5) and `tree_pops` (M6a); M6b is optional.
* §4.4.4-4.4.5 are **not** needed: `HOrd`, the gather-exit material and `TreeNRP` concern the unpatched rule only.

#### 4.4.4 Unpatched rule — support order `HOrd` (reference only; true, not needed for TREE-MEET)

*Everything in §4.4.4-4.4.5 concerns the unpatched line-230 rule.  Do not code it; (M1) replaces it for TREE-MEET.*

**Invariant `HOrd s`.**  There is `ρ : V → ℕ` such that `¬ s.chg a → s.par a = z` (`UNRES`), and for every
`a ∈ chg`:
* **(H1)** `par a ∈ T`, or `par a ∈ B(b)` with `b ∈ chg` and `ρ b < ρ a`;
* **(H2)** some image `d ∈ D_s(a)` (the *anchor*) has `d ∈ T`, or `d ∈ B(b)` with `b ∈ chg` and `ρ b < ρ a`.

Take `ρ` = first-resolution time.

**Ranked chains.**  Assume `HOrd s` and `x` visible.  Every vertex on `chain(x)` is in `T` or in a resolved block.
Along the chain the block rank never increases, and it strictly drops at each block-root → `par` edge.  The
other edges are old-tree edges inside one block or inside `T`.  So the tree has no cycle: `TreeOK s`.

**Preservation** (act at `w`, target `t`):
* *`w` resolved.*  `t ∈ chain(anchor of w)`, so `t` is in `T` or in a block of rank `< ρ w`: (H1).  The anchor
  is still an image: (H2).
* *First resolution of `w`.*  Set `ρ w := 1 + max`.  Every image of `w` is visible, so it lies in `T` or in a
  resolved block of smaller rank.  `D(w) ≠ ∅` gives (H2), and `t ∈ chain(any image)` gives (H1).
* *Other vertices.*  `par` and `ρ` are unchanged, and images only grow.
* *`skip`/`same`.*  Nothing changes.

**`acyc`.**  Suppose `Anc s t w`, i.e. `w ∈ chain(t)`.
* If `w` is resolved, then `chain(t) ⊆ T ∪ (blocks of rank < ρ w)`, which does not contain `w`.
* If `w` is unresolved, then `t` is visible, so `chain(t)` is visible, and `B(w) ∋ w` is not.

**Consequences.**
* `TreeOK` holds along every run, so the rehang lemma, §4.2 and §4.3 hold **unconditionally**.
* Partial correctness of TREE is a theorem: an emptied worklist means `par = idom'`.

**Lean.**  Prove `HOrd : TState → Prop := ∃ ρ, …` by induction on `TReach`, then `tree_acyc` and `tree_ok` as
theorems.  The rank is existential, so no ghost state is needed.

**Evidence** (`ub_hord.py`, ghost = first-resolution order):
* 0 failures of (H1) on `hand11` and the 395 families (270 complete and 125 capped state graphs).
* The union of parent edges over *all* reachable states is cyclic in 35/395 instances (`ub_order.py`).  So the
  order is per run.  This is why no history-free invariant could see it.

#### 4.4.5 Unpatched rule — `TreeNET` is FALSE; its bound needs the open `TreeNRP` (reference only)

**`TreeNET` is refuted.**  Do not code it.  The earlier plan used a ghost *virtual depth* `κ` (set at every act of `a` to
`β(t) + 1`, with `β` = old depth in `T` and `κ c + od u − od c` inside a block `B(c)`).  It asked every moving pop
to strictly lower `κ`.  This is false, and so is the non-strict form:
* `verify/tree_research/ub_ctr1.py`: a 13-vertex flat instance (`z` = root, every block a single vertex), with
  `PRED = {2:[3], 3:[1,2], 4:[2,3,12], 5:[2,4], 6:[2,5,7], 7:[2,3], 8:[2,5], 9:[2,10,13], 10:[2,6,8],
  11:[2,4,9], 12:[1,2], 13:[2,6,8]}` and the deleted edge `(1,2)`.  It has 18 moving pops with
  `β(t) + 1 = κ` (a tie).
* `ub_ctr2.py`: the same instance with `11 ← {2,5,9}`.  It has 18 moving pops with `β(t) + 1 > κ`.  In the
  reachable state `par = {2:1,3:1,4:1,5:4,6:3,7:3,8:5,9:5,10:3,11:3,12:1,13:3}`, `11` is listed and has
  `κ 11 = 3`.  Its target is `5`, with `β 5 = 4`.  So the act would set `κ 11 := 5`.

**Mechanism: *gather-exit*.**  This is the open case (a) of the old reduction, and it is reachable.
1. `v` (here `11`) hangs at `P = par v` (here `3`).
2. A sideways move inside `Sub(P)` gathers all of `v`'s images below one child `c1` of `P` (here `9` moves from `6`
   to `5 ⊂ Sub(4)`).  `v` becomes down-wanting and stays unlisted.
3. `c1` gets an image outside `Sub(P)` and moves up out of `Sub(P)` (here `4`: `3 → 1`).  `v` becomes
   side-wanting and is listed.  Its target is still deep inside `Sub(c1)`.
4. `v` then acts *deeper* than its old parent level.

The same instances refute every per-vertex "target goes up" law tried on 2026-11-11:
* `TreeNET` and its non-strict form;
* **HIST-UP\*** ("the new target was an ancestor of `par w` at some time since `w`'s last act"; 26 failures,
  `ub_hu.py`);
* **KEY** (the first-resolution key of the target is below that of `par w`);
* **NETNOW**;
* LCA-EXIT for image sets (`ub_lexit.py`).

These laws held on `hand11`, the 395 families and the extended motifs only because those instances never contain
a gather-exit.  Side moves are rare there: 18 of 17,419 repeat moves on `hand11`, and 1,177 of 1.5M on the
families.  `ub_climb.py` (hill-climbing on the number of gathering events) finds many more such instances.

**What still holds** on the counterexamples, all pop orders exhaustive (`ub_ctr1c.py`):
* `LISTP` and `LISTD`;
* no down moves and no tree cycles;
* correct terminal trees;
* longest run 31 acts, i.e. 19 % of `m·n`.

The `m·n` act bound itself is therefore not refuted.  Only the `κ` proof of it is.

**Replacement hypothesis `TreeNRP` (no repeated parent).**  Ghost `hist : V → List V`.  At every act of `w` with
target `t` (a first resolution or a move), set `hist' w := t :: hist w`.  `GState := TState × (V → List V)`, and
`GReach` projects onto `TReach`.

    structure TreeNRP (C) : Prop where
      nrp : ∀ g, GReach C g → ∀ w t, g.wl w → Cand g w t →
              (¬ g.chg w ∨ t ≠ g.par w) → t ∉ g.hist w

In words: no vertex ever acts to a parent it already had.

**Theorem (unpatched rule) `unpatched_bound (hn : TreeNRP C)`.**  Total acts `≤ count Aff · (n − 1)`.  The proof is elementary:
* `hist w` is `Nodup` (by `TreeNRP`);
* `w ∉ hist w`: the target of an act is never `w` itself (`acyc` for a resolved `w`; for a first resolution, `t`
  is visible and `w` is not);
* the number of acts of `w` equals `length (hist w)`, which is at most `n − 1`.

There is no `BETA`, no range lemma and no `LISTD`.

**Evidence for `TreeNRP`** (`ub_nrp.py`: exhaustive, all pop orders, with the history ghost; `ub_nrp_sim.py`:
random pop orders).  0 repeats in each of:
* `hand11`: 78k ghost states;
* the 395 families: 386 complete, 8.2M ghost states;
* extended motifs: capped;
* `ctr1`/`ctr2`: 40k random runs;
* 120k random runs on the hill-climbed gather-exit instances;
* 6,160 random runs on 14-30-vertex graphs.

The most acts by one vertex in any of these runs is 5.

**Status.**  `TreeNRP` is open for the unpatched rule (for TREE-MEET it is a corollary of M4).  No proof is known for
the unpatched rule; it is the only hypothesis of that rule's bound.  A proof must
survive gather-exit, since a vertex can legitimately move deeper.  So it cannot be a per-vertex depth or rank
potential.  An exhaustive check with the ghost blows up quickly; use `ub_nrp_sim.py` for larger instances.

**Superseded `κ` material** (the reduction to `LISTD` ∧ `INV`, the proved cases 1-6 and the CTI search):
* It remains valid as statements about the cases it proved.
* The open cases (a)/(b) are now known to occur: (a) is the gather-exit above.
* Do not resume that line.
* Still useful from it: `MON-POST` (the monitor never lists a post vertex) and the `LISTD` evidence.

**Do not** reintroduce the old `TREE-UB.list` or the per-vertex snapshot bound: both are false (ERRATA D).

**Older evidence** (all pop orders, exhaustive; scripts in `verify/tree_research/`, run with `python -I`):
* Standard families (`ub_laws.py families`: 395 instances, 621k states): 0 violations of `LISTP`, 0 tree cycles,
  0 down moves, 0 listed down-wanting vertices, 0 wrong terminal trees, 0 infinite pop orders.
* `hand11` (5,739 states): the same 0 counts; longest run 21 acts (`m·n = 110`).
* Extended motifs (`ub_laws.py motif N seed`): 435 fully explored instances, 10.7M states; 0 violations; longest
  runs ≤ 31 acts.

**Potentials that fail** (kept for reference): the snapshot `H`; per-vertex `chain` and `chain ∪ Fo`;
`Σ|chain ∪ Fo|` (ties); `Σ|V|` (ties on extended motifs); per-vertex `CA = chain(t)`; `κ` (gather-exit, above);
true depth of the parent (`ub_true.py`, 3,610 increases on `hand11`); first-resolution key (KEY, above).

### 4.5 Refuted approaches (do not retry)
* **RED / monotone values** (`chain ⊇ Fo(chain)`) is **false**: `tree_force.py` (ERRATA 6).
* **Depth sum** `Σ_a |chain a|` increases on sideways moves (`tree_deep.motif(2, 2, 0)`).
* **Snapshot potential** (`H(a)` = chain at the last act; S1 `chain ⊆ H`, S1ψ `Fo ⊆ H`, S2 strict shrink): false
  on `hand11` (8, 16 and 4 violations; `ub_laws.py`).  The earlier "0 violations" came from instances too small to
  contain an internal vertex whose predecessors all leave an ancestor's subtree.
* **`TREE-UB.list`** (unstable ⇒ listed): false (ERRATA 7, `ub_pyreplay.py`).
* **Per-vertex laws**, all false on `hand11` (`ub_laws.py`, `ub_props.py` names in brackets):
  * no down-wanting vertex [`ND`];
  * internal vertices reductive [`R1`];
  * the fork condition [`FORK2`];
  * per-vertex monotonicity of `chain` and of `chain ∪ Fo` (MONO).
  * In small instances (≤ 10 vertices without a deep nest) they all hold, which is why they looked like laws.
* **History-free inductive invariants**: every set tried has counterexamples to induction.
  * `{K3, DS, NC, R1, ND, FORK2, STAT}` already fails on a 7-vertex hand state (`ub_hand_cti.py`).
  * It also fails at 6 affected vertices (`ub_cti_search.py`).
  * Adding `IQ`/`IQI` (an internal `v` below `y` with all predecessors outside `liveSub(y)` targets at or above
    `t(y)`) or `PA` (no image of `v` is a strict ancestor of `par v`) does not close it.
  * The older list: `{K3, NC, W'}`, `{K3, DS, NC}`, `+NC', W', R1, R2`, `+ND`, `+STAT`.
  * Here `W'`: `w ⇝ u` avoiding the strict ancestors of `w`; `NC'`: reachable avoiding own live subtree; `R2`:
    ancestors of any candidate are reductive.
* **`Σ|chain ∪ Fo|`** (unresolved = all vertices) is non-increasing but **not strictly** decreasing: 2 zero-change
  moves on `hand11`.  The `post`/`pre` refinement `Σ|V|` (§4.4) also has ties.
* `R` (walks stay inside the live subtree) is false.  A rooted tree with `par v = nca(preds v)` need not be the
  dominator tree; soundness `K3` is essential.
* Refuted on 2026-11-11 (§4.4):
  * **A fixed vertex order** behind all parent edges: the union over all reachable states is cyclic (`ub_order.py`).
    Parent edges are not DFS-tree ancestors either.  The working order is the per-run first-resolution order.
  * **Set-based shadow:** chain ⊆ the textbook iterative `Dom` estimate `S` always holds, but acts do not shrink
    `S` (172 failures on `hand11`, `ub_shadow.py`).
  * **Static NOSINK** (`ub_nosink.py`): "no `t_w` strictly below `par v` when `v` has an image in `liveSub(w)`".
  * **`ANC-ANY`, `ANCH-CH`** (§4.4.5), and **`BMON`**: `β(t v)` can rise temporarily (`ub_beta.py`).
  * The `{K3, DS, STAT, HOrd, BETA, INV, LISTP, LISTD}` set has unreachable CTIs at 5 affected vertices
    (`ub_cti2.py`).

### 4.6 Cost (TREE-MEET; unconditional)
Unit model as in §2: a predecessor inspection costs 1, and an `lca`/`isAncestor` costs `n + 1` (live depth `≤ n`).
Write `M` for the number of acts, `P` for pops, `m_A := Σ_{x ∈ Aff} indeg' x ≤ m`, `Δ := max_{x ∈ Aff} indeg' x`.
* By (M5), `M ≤ |Aff|·n`.  The sharper bound is `|Aff|·(|Sub z| − 1)`.
* By (M6), `P ≤ min(|Aff| + m_A·n, (M + 1)·|Aff| + M)`.
* Per pop: the scan with `lca` folding costs `(1 + indeg' w)(n + 1)`; the meet costs another `n + 1`.
* Per act: the line-238 scan costs `|Aff|(n + 1)`, and the monitor tests cost `≤ m_A(n + 1)`.

    cost ≤ (n + 1)·((2 + Δ)·P + M·(|Aff| + m_A))  =  O(m·n³)  (O(m·n²) for bounded in-degree)

Compare the proved ORIG/MON bound of §2: `pops ≤ m(n+1)(m+1) + m`, moves `≤ m(n+1)`, cost `O(m²·n³)`.  TREE-MEET's
proved bound is better on every count:
* acts `≤ |Aff|·n ≤ n²`;
* pops `O(m·n)` instead of `O(m²·n)`;
* cost smaller by a factor of `m`.

Neither bound is the README's `O(mn)` (ERRATA E).  Lean: instantiate the weighted run of §2 with these `κ`/`μ`
weights and the counts `tree_bound`/`tree_pops`.

---

## 5. Ledger updates when done
* `claims.json`:
  * `dom:dec:tree:correct` → `verified` for TREE-MEET (partial correctness, acyclicity, termination);
  * `dom:dec:tree:cost` → `verified` for TREE-MEET (`tree_bound`, `tree_pops`, §4.6 cost).  The claim text must
    name the repaired rule (ERRATA B).  The unpatched line-230 rule stays unbounded/open;
  * `dom:dec:orig:cost` / `mon` cost and the immDom/J residuals → `verified` when §1/§2 land;
  * `dom:dec:semantic` detach → `verified` with §3.
* `PLAN.md` round table (D06 detach, D07/D08 cost, D09).
* `Audit.lean` `#print axioms` for every new root.
* ERRATA already records RED-false, the withdrawn snapshot claims (item 6) and the monitor-completeness failure
  (item 7).

## 6. Research scripts (`dom/verify/tree_research/`, run from that folder with `python -I`)
* `tree_mc.py` — instance builder (`instance_from_edges`) and the exhaustive all-pop-orders model checker.
* `tree_mc_run.py hub|rnd N k extra` — generators and a model-checking sweep.
* `tree_allinv.py hub|rnd N k extra` — reachable-state checks: K3, NC, R1, S1, S1ψ, S2, unstable⇒listed, terminal
  correctness.  Its small instances never contain the `hand11` pattern, so R1/S1/S1ψ/S2/listed pass there but are
  false in general (§4.5).
* `tree_snap.py` — the snapshot potential on the nested motif family (`tree_deep.motif`).
* `tree_ind.py INV,INV,... hub|rnd N k extra` — inductiveness checker over all phase-2 trees; prints CTIs.
  Invariant names: `K3 DS NC NCP W R1 R2 ND STAT`.
* `tree_force.py` — the RED counterexample trace.
* `replay_inv.py iters nodes seed methodIdx` — the replay invariant of §3.1.
* `ub_model.py` — compact explicit-state model (`M`: `step`, `explore`, ghost snapshots) and `instances(kind, …)`.
* `ub_props.py` — history-free properties of a tree state: `K3 DS NC RED R1 ND STAT FORK FORK2 IQ IQI PA`.
* `ub_laws.py hand11|families|motif N seed|rnd N seed` — full state graphs.  Checks:
  * `LISTP`;
  * the `V` potential;
  * no down move, down-wanting vertices never listed;
  * no tree cycle, no infinite pop order, terminal correctness.
  * `motif` adds 1-3 random vertices to the `tree_deep` motifs (how `hand11` was found).
* `ub_pyreplay.py` — literal transcription of `dominators.py` lines 205-247 with a forced pop order.  Reproduces
  ERRATA 7 against the real code.
* `ub_cyc.py` — state-graph builder and cycle (non-termination) finder.
* `ub_hand_cti.py` — the 7-vertex counterexample-to-induction for `{K3, DS, NC, R1, ND, FORK2, STAT}`.
* `ub_cti_search.py INVS kinds…` (env `AMAX`, `N`, `K`, `EXT`) — CTI search over phase-2 trees.
* §4.4 scripts (2026-11-11; same CLI pattern `hand11|families|motif N seed`):
  * `ub_hord.py`: the support order (H1) and `ANCH-CH`, with the first-resolution order as ghost.
  * `ub_order.py`: is there one fixed order?
  * `ub_beta.py`: `κ`/`β`, `BETA`, NET, `BMON`, `K1` (= `INV` + `LISTD` per state).
  * `ub_ca.py`, `ub_ca2.py`: target-depth laws (`CA`, NET-CARD, S1C).
  * `ub_shadow.py`: set-based shadow.
  * `ub_trans.py`: bystander want transitions by rehang case.
  * `ub_conf.py`, `ub_nosink.py`, `ub_sd.py`: the deepening/gathering configurations of §4.4.5.
  * `ub_cti2.py kinds…` (env `AMAX`, `NMAX`, `N`, `TL`, `WLMIN`): CTI search for the ghost-augmented set.
  * `ub_flat.py N seed`: flat old trees, exhaustive.
  * `ub_sim.py N seed runs` (env `ADV=1` for the adversarial pop policy): random pop orders on 14-30 vertices.
  * `ub_lp.py`: linear-potential LP over feature deltas (needs numpy/scipy; run without `-I`).
* TREE-MEET (2026-11-11):
  * `../tree_meet.py ITERS NODES SEED [OPS]` (run from `dom/`): reference implementation.  It runs random
    insert/delete sequences, checks each update with `check_dom`, asserts UPMOVE and BOUND on every call, then
    reruns with the unpatched rule and prints both work counters.
  * `ub_meet.py hand11|families|ctr|climb FILE|motif N seed` (env `CAP`): exhaustive all-pop-orders check of
    UPMOVE, SHRINK, `K3`, `LISTP`, terminal correctness, pop-cycle freedom and the act bound.
* Scripts added 2026-11-11 (the `TreeNET` refutation and `TreeNRP`, unpatched rule):
  * `ub_ctr1.py`, `ub_ctr2.py`: the gather-exit counterexamples to `TreeNET` (tie and strict increase).
  * `ub_ctr1b.py`, `ub_ctr1c.py`: HIST-UP\*/KEY on `ctr1`, and the full law checks (`LISTP`, `LISTD`, longest run).
  * `ub_nrp.py hand11|families|motif N seed|ctr`: `TreeNRP`, exhaustive with the parent-history ghost.
  * `ub_nrp_sim.py ctr|climb FILE|sim N seed`: `TreeNRP` along random pop orders.
  * `ub_climb.py seed steps` (env `GROW`): hill-climbing for gathering events; prints `DANGER` instances.
  * Refuted laws:
    * `ub_true.py`: true-depth measures;
    * `ub_lexit.py`: LCA-EXIT;
    * `ub_vdrop.py`: NETNOW/VDROP;
    * `ub_histup.py`, `ub_hu.py`, `ub_hucl.py`, `ub_hucase.py`: HIST-UP and its closed form;
    * `ub_key.py`, `ub_lk.py`: the first-resolution key order;
    * `ub_norev.py`: no reversal of ancestry (true, and a consequence of `HOrd`);
    * `ub_noret.py`: no return into a subtree (false).
  * Censuses and tools:
    * `ub_deep2.py`, `ub_deep3.py`: gathering-case censuses;
    * `ub_show.py`: prints an instance and a shortest pop path.
