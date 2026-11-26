module

public import SccReach.Proof.AddCorrect

/-! X01: the released insertion `do_inc_reach_scc` of `sccreach.py` (identical to the ICAI2026 tag), including its pruning
test `ycomp in reach[v]`, is correct.

Differences from Algorithm 1 as formalized in `AddRun` (divergences D1 to D3 of `audit/IMPLEMENTATION_DIVERGENCE.md`):
* the increment is `r = ({y_c} ∪ reach[y_c]) \ reach[x_c] \ {x_c}`, computed before the merge, not `reach[y_c] ∪ {y_c}`;
* the loop is seeded with the predecessor components of the merged component when components were merged, and with `{x_c}`
  otherwise;
* an ancestor `v` with `y_c ∈ reach[v]` is visited but not updated and its predecessors are not enqueued (pruning);
* the visited test is on roots (the fix of E04).
`IncRun` is the relation of the released code (the choice of `v` is free, as in `AddRun`). -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The increment `r` of `do_inc_reach_scc` (before the merge). -/
@[expose] def pyIncr (st : State n) (xc yc : Fin n) : VSet n :=
  VSet.ofPred fun w => (w = yc ∨ w ∈ st.reach yc) ∧ w ∉ st.reach xc ∧ w ≠ xc

/-- The `while` loop of `do_inc_reach_scc` with the pruning test; `yc` is the root of `y` before the merge. -/
inductive PyProp (G : Digraph n) (yc : Fin n) (r : VSet n) : State n → VSet n → VSet n → State n → Prop
  | done {st : State n} {P V : VSet n} : (∀ v, v ∉ P) → PyProp G yc r st P V st
  | prune {st st2 : State n} {P V : VSet n} {v : Fin n} :
      v ∈ P → yc ∈ st.reach v → PyProp G yc r st (P \ {v}) (V ∪ {v}) st2 → PyProp G yc r st P V st2
  | step {st st2 : State n} {P V : VSet n} {v : Fin n} :
      v ∈ P → yc ∉ st.reach v →
      PyProp G yc r (st.setReach v (st.reach v ∪ r))
        ((P \ {v}) ∪ newPreds Variant.fixed G st (V ∪ {v}) v) (V ∪ {v}) st2 → PyProp G yc r st P V st2

/-- `do_inc_reach_scc(x, y, ...)` of the released code, after the edge `(x, y)` has been added to `G`. -/
inductive IncRun {n : Nat} (G : Digraph n) (x y : Fin n) : State n → State n → Prop
  | loopNoRoot {st : State n} : x = y → x ∉ st.dom → IncRun G x y st st
  | loopRoot {st : State n} : x = y → x ∈ st.dom → IncRun G x y st (st.setReach x (st.reach x ∪ {y}))
  | same {st : State n} : x ≠ y → st.find x = st.find y → IncRun G x y st st
  | noMerge {st st2 : State n} :
      x ≠ y → st.find x ≠ st.find y → st.find x ∉ st.reach (st.find y) →
      PyProp G (st.find y) (pyIncr st (st.find x) (st.find y)) st {st.find x} ∅ st2 → IncRun G x y st st2
  | merge {st st2 : State n} :
      x ≠ y → st.find x ≠ st.find y → st.find x ∈ st.reach (st.find y) →
      PyProp G (st.find y) (pyIncr st (st.find x) (st.find y)) (mergePhase st (st.find x) (st.find y))
        (newPreds Variant.fixed G (mergePhase st (st.find x) (st.find y)) ∅ (st.find x)) ∅ st2 → IncRun G x y st st2

/-- The facts about the entry state `st0` of the loop that the proof of the pruned loop needs. `M` says that components
were merged; `xc = st0.find x`. -/
structure PyCtx {n : Nat} (G0 : Digraph n) (x y yc : Fin n) (M : Prop) (r R : VSet n) (st0 : State n) : Prop where
  mid : Mid G0 x y R st0
  RO : ∀ v, v ∈ st0.dom → (v ≠ st0.find x ∨ ¬ M) → ∀ w,
    w ∈ st0.reach v ↔ ∃ u, st0.find u = v ∧ G0.Reaches u w
  L1 : ∀ u, (st0.find u ≠ st0.find x ∨ ¬ M) → G0.SameSCC u (st0.find u)
  yc_scc : G0.SameSCC y yc
  hr1 : ∀ w, w ∈ r → G0.ReachesRefl y w
  hr2 : ∀ w, G0.ReachesRefl y w → w ∈ r ∨ G0.ReachesRefl x w
  hnm : ¬ M → ¬ G0.ReachesRefl y x
  hMx : M → ∀ w, w ∈ st0.reach (st0.find x) ↔ ∃ u, st0.find u = st0.find x ∧ (G0.insertEdge x y).Reaches u w

namespace PyCtx

variable {G0 : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 : State n}

/-- The exact new reach set of an affected root `v` that is not pruned: old reach set plus the increment. -/
theorem F_step (c : PyCtx G0 x y yc M r R st0) {v : Fin n} (hv : v ∈ st0.dom) (hvx : v ≠ st0.find x ∨ ¬ M)
    (ha : (G0.insertEdge x y).ReachesRefl v x) (w : Fin n) :
    (∃ u, st0.find u = v ∧ (G0.insertEdge x y).Reaches u w) ↔ w ∈ st0.reach v ∨ w ∈ r := by
  have hvx' : G0.ReachesRefl v x := (Digraph.insert_reachesRefl_iff G0 x y v).1 ha
  have hfv : st0.find v = v := (c.mid.dom_iff v).1 hv
  constructor
  · rintro ⟨u, hu, p⟩
    rcases (Digraph.reaches_insertEdge_iff G0 x y u w).1 p with p | ⟨_, hyw⟩
    · exact Or.inl ((c.RO v hv hvx w).2 ⟨u, hu, p⟩)
    · rcases c.hr2 w hyw with h | hxw
      · exact Or.inr h
      · left
        refine (c.RO v hv hvx w).2 ⟨v, hfv, ?_⟩
        by_cases hvx2 : v = x
        · subst hvx2
          have hnM : ¬ M := by
            rcases hvx with h | h
            · exact absurd hfv.symm h
            · exact h
          have hw : v ≠ w := by
            rintro rfl
            exact c.hnm hnM hyw
          rcases hxw with e | e
          · exact absurd e hw
          · exact e
        · have hs : G0.Reaches v x := by
            rcases hvx' with e | e
            · exact absurd e hvx2
            · exact e
          exact hs.trans_refl hxw
  · rintro (h | h)
    · obtain ⟨u, hu, p⟩ := (c.RO v hv hvx w).1 h
      exact ⟨u, hu, (Digraph.reaches_insertEdge_iff G0 x y u w).2 (Or.inl p)⟩
    · exact ⟨v, hfv, (Digraph.reaches_insertEdge_iff G0 x y v w).2 (Or.inr ⟨hvx', c.hr1 w h⟩)⟩

/-- A root whose reach set contains `y_c` (in the old graph) is already exact for the new graph. -/
theorem F_prune (c : PyCtx G0 x y yc M r R st0) {v : Fin n} (hv : v ∈ st0.dom) (hvx : v ≠ st0.find x ∨ ¬ M)
    (hp : yc ∈ st0.reach v) (w : Fin n) :
    (∃ u, st0.find u = v ∧ (G0.insertEdge x y).Reaches u w) ↔ w ∈ st0.reach v := by
  constructor
  · rintro ⟨u, hu, p⟩
    rcases (Digraph.reaches_insertEdge_iff G0 x y u w).1 p with p | ⟨_, hyw⟩
    · exact (c.RO v hv hvx w).2 ⟨u, hu, p⟩
    · obtain ⟨u', hu', q⟩ := (c.RO v hv hvx yc).1 hp
      exact (c.RO v hv hvx w).2 ⟨u', hu', (q.trans_refl c.yc_scc.refl_r).trans_refl hyw⟩
  · intro h
    obtain ⟨u, hu, p⟩ := (c.RO v hv hvx w).1 h
    exact ⟨u, hu, (Digraph.reaches_insertEdge_iff G0 x y u w).2 (Or.inl p)⟩

end PyCtx


/-- The loop invariant of the pruned loop. `st0` is the entry state, `P` the pending roots and `V` the visited roots. -/
structure QI {n : Nat} (G0 : Digraph n) (x y yc : Fin n) (M : Prop) (st0 st : State n) (P V : VSet n) : Prop where
  find_eq : st.find = st0.find
  dom_eq : st.dom = st0.dom
  scc_eq' : st.scc = st0.scc
  exact : ∀ v, v ∈ V → ∀ w, w ∈ st.reach v ↔ ∃ u, st0.find u = v ∧ (G0.insertEdge x y).Reaches u w
  base : ∀ v, v ∉ V → st.reach v = st0.reach v
  aff : ∀ v, (v ∈ P ∨ v ∈ V) → v ∈ st0.dom ∧ (G0.insertEdge x y).ReachesRefl v x
  disj : ∀ v, v ∈ P → v ∉ V
  noxc : M → st0.find x ∉ P ∧ st0.find x ∉ V
  closed : ∀ v, v ∈ V → yc ∉ st0.reach v → ∀ s, State.PredComp (G0.insertEdge x y) st0 s v → s ∈ P ∨ s ∈ V
  seed : M ∨ st0.find x ∈ P ∨ st0.find x ∈ V ∨ yc ∈ st0.reach (st0.find x)
  mclosed : M → ∀ s, State.PredComp (G0.insertEdge x y) st0 s (st0.find x) → s ∈ P ∨ s ∈ V

namespace QI

variable {G0 : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 st : State n} {P V : VSet n}

theorem not_xc (q : QI G0 x y yc M st0 st P V) {v : Fin n} (hv : v ∈ P) : v ≠ st0.find x ∨ ¬ M := by
  by_cases hM : M
  · left
    intro e
    exact (q.noxc hM).1 (e ▸ hv)
  · right
    exact hM

/-- Pruning an ancestor whose reach set already contains `y_c`. -/
theorem prune_step (c : PyCtx G0 x y yc M r R st0) (q : QI G0 x y yc M st0 st P V) {v : Fin n} (hv : v ∈ P)
    (hp : yc ∈ st.reach v) : QI G0 x y yc M st0 st (P \ {v}) (V ∪ {v}) := by
  have hvV : v ∉ V := q.disj v hv
  have hbase : st.reach v = st0.reach v := q.base v hvV
  have hva := q.aff v (Or.inl hv)
  have hvx := q.not_xc hv
  have hpr : yc ∈ st0.reach v := hbase ▸ hp
  refine ⟨q.find_eq, q.dom_eq, q.scc_eq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w
    rcases hu with hu | hu
    · exact q.exact u hu w
    · have : u = v := hu
      subst this
      rw [hbase]
      exact (c.F_prune hva.1 hvx hpr w).symm
  · intro u hu
    exact q.base u (fun h => hu (Or.inl h))
  · intro u hu
    rcases hu with hu | hu
    · exact q.aff u (Or.inl hu.1)
    · rcases hu with hu | hu
      · exact q.aff u (Or.inr hu)
      · have : u = v := hu
        subst this
        exact hva
  · intro u hu hu'
    rcases hu' with hu' | hu'
    · exact q.disj u hu.1 hu'
    · exact hu.2 hu'
  · intro hM
    refine ⟨fun h => (q.noxc hM).1 h.1, ?_⟩
    rintro (h | h)
    · exact (q.noxc hM).2 h
    · exact (q.noxc hM).1 (show st0.find x ∈ P from (h : st0.find x = v) ▸ hv)
  · intro u hu hnp s hs
    rcases hu with hu | hu
    · rcases q.closed u hu hnp s hs with h | h
      · by_cases hsv : s = v
        · exact Or.inr (Or.inr hsv)
        · exact Or.inl ⟨h, hsv⟩
      · exact Or.inr (Or.inl h)
    · have : u = v := hu
      subst this
      exact absurd hpr hnp
  · rcases q.seed with h | h | h | h
    · exact Or.inl h
    · by_cases hxv : st0.find x = v
      · exact Or.inr (Or.inr (Or.inl (Or.inr hxv)))
      · exact Or.inr (Or.inl ⟨h, hxv⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro hM s hs
    rcases q.mclosed hM s hs with h | h
    · by_cases hsv : s = v
      · exact Or.inr (Or.inr hsv)
      · exact Or.inl ⟨h, hsv⟩
    · exact Or.inr (Or.inl h)

/-- Visiting an ancestor that is not pruned: its reach set is extended by the increment `r`. -/
theorem step_step (c : PyCtx G0 x y yc M r R st0) (q : QI G0 x y yc M st0 st P V) {v : Fin n} (hv : v ∈ P)
    (hnp : yc ∉ st.reach v) :
    QI G0 x y yc M st0 (st.setReach v (st.reach v ∪ r))
      ((P \ {v}) ∪ newPreds Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v) (V ∪ {v}) := by
  have hvV : v ∉ V := q.disj v hv
  have hbase : st.reach v = st0.reach v := q.base v hvV
  have hva := q.aff v (Or.inl hv)
  have hvx := q.not_xc hv
  have hvd : v ∈ st0.dom := hva.1
  have hroot : ∀ z, z ∈ V ∪ {v} → st.find z = z := by
    intro z hz
    have hzd : z ∈ st0.dom := by
      rcases hz with hz | hz
      · exact (q.aff z (Or.inr hz)).1
      · have : z = v := hz
        subst this
        exact hvd
    rw [q.find_eq]
    exact (c.mid.dom_iff z).1 hzd
  have hnew : ∀ w, w ∈ st.reach v ∪ r ↔ ∃ u, st0.find u = v ∧ (G0.insertEdge x y).Reaches u w := by
    intro w
    rw [hbase]
    exact (c.F_step hvd hvx hva.2 w).symm
  have hzv : ∀ {z w : Fin n}, w ∈ st.scc v → (G0.insertEdge x y).Edge z w → z ∉ st.scc v →
      State.PredComp (G0.insertEdge x y) st0 (st.find z) v := by
    intro z w hw e hz
    have hfw : st0.find w = v := by
      have : w ∈ st0.scc v := by rw [← q.scc_eq']; exact hw
      exact (c.mid.scc_eq v hvd w).1 this
    have hzr : st0.find z = st.find z := by rw [q.find_eq]
    refine ⟨?_, ?_, w, z, hfw, e, hzr⟩
    · intro hrv
      apply hz
      rw [q.scc_eq']
      exact (c.mid.scc_eq v hvd z).2 (hzr.trans hrv)
    · rw [← hzr]
      exact c.mid.find_mem_dom z
  refine ⟨q.find_eq, q.dom_eq, q.scc_eq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w
    show w ∈ (if u = v then st.reach v ∪ r else st.reach u) ↔ _
    rcases hu with hu | hu
    · have huv : u ≠ v := fun e => hvV (e ▸ hu)
      rw [if_neg huv]
      exact q.exact u hu w
    · have : u = v := hu
      subst this
      rw [if_pos rfl]
      exact hnew w
  · intro u hu
    have huv : u ≠ v := fun e => hu (Or.inr e)
    show (if u = v then st.reach v ∪ r else st.reach u) = st0.reach u
    rw [if_neg huv]
    exact q.base u (fun h => hu (Or.inl h))
  · intro u hu
    rcases hu with hu | hu
    · rcases hu with hu | hu
      · exact q.aff u (Or.inl hu.1)
      · obtain ⟨w, z, hw, e, hz, _, hzr⟩ := hu
        have hzr' : st0.find z = u := by rw [← q.find_eq]; exact hzr
        have hfw : st0.find w = v := by
          have : w ∈ st0.scc v := by rw [← q.scc_eq']; exact hw
          exact (c.mid.scc_eq v hvd w).1 this
        have h1 : (G0.insertEdge x y).ReachesRefl (st0.find z) z := (c.mid.sameSCC_find z).refl_r
        have h2 : (G0.insertEdge x y).ReachesRefl z w := Or.inr (Digraph.Reaches.edge e)
        have h3 : (G0.insertEdge x y).ReachesRefl w v := by
          have := (c.mid.sameSCC_find w).refl_l
          rwa [hfw] at this
        refine ⟨hzr' ▸ c.mid.find_mem_dom z, ?_⟩
        rw [← hzr']
        exact h1.trans (h2.trans (h3.trans hva.2))
    · rcases hu with hu | hu
      · exact q.aff u (Or.inr hu)
      · have : u = v := hu
        subst this
        exact hva
  · intro u hu hu'
    rcases hu with hu | hu
    · exact hu'.elim (q.disj u hu.1) hu.2
    · obtain ⟨w, z, _, _, _, hnot, hzr⟩ := hu
      rw [← hzr] at hu'
      exact hnot hu'
  · intro hM
    have hxP := (q.noxc hM).1
    have hxV := (q.noxc hM).2
    have hxv : st0.find x ≠ v := fun e => hxP (e ▸ hv)
    refine ⟨?_, fun h => h.elim hxV hxv⟩
    rintro (h | h)
    · exact hxP h.1
    · obtain ⟨w, z, hw, e, hz, _, hzr⟩ := h
      have hzr' : st0.find z = st0.find x := by
        have := congrFun q.find_eq z
        rw [← this]
        exact hzr
      have hfw : st0.find w = v := by
        have : w ∈ st0.scc v := by rw [← q.scc_eq']; exact hw
        exact (c.mid.scc_eq v hvd w).1 this
      have h1 : (G0.insertEdge x y).ReachesRefl (st0.find x) z := by
        have := (c.mid.sameSCC_find z).refl_r
        rwa [hzr'] at this
      have h3 : (G0.insertEdge x y).ReachesRefl w v := by
        have := (c.mid.sameSCC_find w).refl_l
        rwa [hfw] at this
      have hxv' : (G0.insertEdge x y).Reaches (st0.find x) v :=
        (h1.tail e).trans_refl h3
      have hback : (G0.insertEdge x y).ReachesRefl v (st0.find x) :=
        hva.2.trans (c.mid.sameSCC_find x).refl_l
      have hs : (G0.insertEdge x y).SameSCC (st0.find x) v := by
        refine Or.inr ⟨hxv', ?_⟩
        rcases hback with e2 | e2
        · exact absurd e2.symm hxv
        · exact e2
      have := (c.mid.find_same (st0.find x) v).2 hs
      rw [c.mid.root_idem x, (c.mid.dom_iff v).1 hvd] at this
      exact hxv this
  · intro u hu hnp' s hs
    rcases hu with hu | hu
    · rcases q.closed u hu hnp' s hs with h | h
      · by_cases hsv : s = v
        · exact Or.inr (Or.inr hsv)
        · exact Or.inl (Or.inl ⟨h, hsv⟩)
      · exact Or.inr (Or.inl h)
    · have huv : u = v := hu
      rw [huv] at hs
      obtain ⟨hne, _, w, z, hw, e, hz⟩ := hs
      have hws : w ∈ st.scc v := by rw [q.scc_eq']; exact (c.mid.scc_eq v hvd w).2 hw
      have hzs : z ∉ st.scc v := by
        rw [q.scc_eq']
        intro h
        exact hne (hz.symm.trans ((c.mid.scc_eq v hvd z).1 h))
      have hz' : st.find z = s := by rw [q.find_eq]; exact hz
      rcases PI.newPreds_complete Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v hroot w z hws e hzs with h | h
      · rw [hz'] at h
        exact Or.inr h
      · rw [hz'] at h
        exact Or.inl (Or.inr h)
  · rcases q.seed with h | h | h | h
    · exact Or.inl h
    · by_cases hxv : st0.find x = v
      · exact Or.inr (Or.inr (Or.inl (Or.inr hxv)))
      · exact Or.inr (Or.inl (Or.inl ⟨h, hxv⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro hM s hs
    rcases q.mclosed hM s hs with h | h
    · by_cases hsv : s = v
      · exact Or.inr (Or.inr hsv)
      · exact Or.inl (Or.inl ⟨h, hsv⟩)
    · exact Or.inr (Or.inl h)

/-- A root is "settled" if it was visited, or its old reach set contains `y_c` (so it is pruned), or it is the merged root. -/
@[expose] def Settled (G0 : Digraph n) (x yc : Fin n) (M : Prop) (st0 : State n) (V : VSet n) (t : Fin n) : Prop :=
  t ∈ V ∨ ((∃ u, st0.find u = t ∧ G0.Reaches u yc) ∧ (t ≠ st0.find x ∨ ¬ M)) ∨ (M ∧ t = st0.find x)

/-- When no root is pending, the maintained reach sets are exact: `Inv` holds for `G + (x, y)`. -/
theorem done_inv (c : PyCtx G0 x y yc M r R st0) (q : QI G0 x y yc M st0 st P V) (hP : ∀ v, v ∉ P) :
    Inv (G0.insertEdge x y) st := by
  -- pruned reach sets propagate to predecessors along old edges
  have trans : ∀ b d : Fin n, G0.Edge b d → (∃ u0, st0.find u0 = st0.find d ∧ G0.Reaches u0 yc) →
      (st0.find d ≠ st0.find x ∨ ¬ M) → (st0.find b ≠ st0.find x ∨ ¬ M) →
      ∃ u, st0.find u = st0.find b ∧ G0.Reaches u yc := by
    intro b d e ⟨u0, hu0, hp⟩ hd hb
    refine ⟨st0.find b, c.mid.root_idem b, ?_⟩
    have hb1 : G0.ReachesRefl (st0.find b) b := (c.L1 b hb).refl_r
    have hd1 : G0.ReachesRefl d (st0.find d) := (c.L1 d hd).refl_l
    have hu1 : G0.ReachesRefl (st0.find d) u0 := by
      have h0 : st0.find u0 ≠ st0.find x ∨ ¬ M := by rw [hu0]; exact hd
      have := (c.L1 u0 h0).refl_r
      rwa [hu0] at this
    exact ((((hb1.tail e).trans_refl hd1).trans_refl hu1).trans hp)
  have good_edge : ∀ b d : Fin n, G0.Edge b d → Settled G0 x yc M st0 V (st0.find d) →
      Settled G0 x yc M st0 V (st0.find b) := by
    intro b d e hg
    by_cases has : st0.find b = st0.find d
    · rw [has]
      exact hg
    · have hpc : State.PredComp (G0.insertEdge x y) st0 (st0.find b) (st0.find d) :=
        ⟨has, c.mid.find_mem_dom b, d, b, rfl, (Digraph.edge_insertEdge G0 x y b d).2 (Or.inl e), rfl⟩
      by_cases hax : M ∧ st0.find b = st0.find x
      · exact Or.inr (Or.inr hax)
      · have hbx : st0.find b ≠ st0.find x ∨ ¬ M := by
          by_cases hM : M
          · left
            intro h
            exact hax ⟨hM, h⟩
          · right
            exact hM
        rcases hg with hV | ⟨hgp, hsx⟩ | ⟨hM, hs⟩
        · by_cases hpr : yc ∈ st0.reach (st0.find d)
          · have hvx : st0.find d ≠ st0.find x ∨ ¬ M := by
              by_cases hM : M
              · left
                intro h
                exact (q.noxc hM).2 (h ▸ hV)
              · right
                exact hM
            obtain ⟨u0, hu0, hp⟩ := (c.RO _ (c.mid.find_mem_dom d) hvx yc).1 hpr
            exact Or.inr (Or.inl ⟨trans b d e ⟨u0, hu0, hp⟩ hvx hbx, hbx⟩)
          · rcases q.closed _ hV hpr _ hpc with h | h
            · exact absurd h (hP _)
            · exact Or.inl h
        · exact Or.inr (Or.inl ⟨trans b d e hgp hsx hbx, hbx⟩)
        · rcases q.mclosed hM _ (hs ▸ hpc) with h | h
          · exact absurd h (hP _)
          · exact Or.inl h
  have base : Settled G0 x yc M st0 V (st0.find x) := by
    by_cases hM : M
    · exact Or.inr (Or.inr ⟨hM, rfl⟩)
    · rcases q.seed with h | h | h | h
      · exact absurd h hM
      · exact absurd h (hP _)
      · exact Or.inl h
      · obtain ⟨u0, hu0, hp⟩ := (c.RO _ (c.mid.find_mem_dom x) (Or.inr hM) yc).1 h
        exact Or.inr (Or.inl ⟨⟨u0, hu0, hp⟩, Or.inr hM⟩)
  have pathstep : ∀ a b : Fin n, G0.Reaches a b → Settled G0 x yc M st0 V (st0.find b) →
      Settled G0 x yc M st0 V (st0.find a) := by
    intro a b p
    induction p with
    | edge e => exact fun h => good_edge _ _ e h
    | tail _ e ih => exact fun h => ih (good_edge _ _ e h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [q.find_eq]
    exact c.mid.root_idem v
  · intro v
    rw [q.dom_eq, q.find_eq]
    exact c.mid.dom_iff v
  · intro v w
    rw [q.find_eq]
    exact c.mid.find_same v w
  · intro v hv w
    rw [q.dom_eq] at hv
    rw [q.scc_eq', q.find_eq]
    exact c.mid.scc_eq v hv w
  · intro v hv w
    rw [q.dom_eq] at hv
    rw [q.find_eq]
    have hfv : st0.find v = v := (c.mid.dom_iff v).1 hv
    by_cases ha : (G0.insertEdge x y).ReachesRefl v x
    · by_cases hvV : v ∈ V
      · exact q.exact v hvV w
      · have hg : Settled G0 x yc M st0 V (st0.find v) := by
          rcases (Digraph.insert_reachesRefl_iff G0 x y v).1 ha with h | h
          · have hh : st0.find v = st0.find x := by rw [h]
            rw [hh]
            exact base
          · exact pathstep v x h base
        rw [hfv] at hg
        rcases hg with hV | ⟨hgp, hsx⟩ | ⟨hM, hs⟩
        · exact absurd hV hvV
        · rw [q.base v hvV]
          have hp : yc ∈ st0.reach v := (c.RO v hv hsx yc).2 (by
            obtain ⟨u0, hu0, hp⟩ := hgp
            exact ⟨u0, hu0, hp⟩)
          exact (c.F_prune hv hsx hp w).symm
        · rw [q.base v hvV, hs]
          exact c.hMx hM w
    · have hvV : v ∉ V := fun h => ha (q.aff v (Or.inr h)).2
      rw [q.base v hvV]
      exact (c.mid.T_unaff hv ha w).symm

end QI

/-- Correctness of the pruned loop for every run. -/
theorem PyProp.correct {G0 : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 : State n}
    (c : PyCtx G0 x y yc M r R st0) {P V : VSet n} {st st2 : State n}
    (hrun : PyProp (G0.insertEdge x y) yc r st P V st2) (q : QI G0 x y yc M st0 st P V) :
    Inv (G0.insertEdge x y) st2 := by
  induction hrun with
  | done hP => exact q.done_inv c hP
  | prune hv hp _ ih => exact ih (q.prune_step c hv hp)
  | step hv hnp _ ih => exact ih (q.step_step c hv hnp)

namespace Inv

variable {G : Digraph n} {st : State n}

theorem pyIncr_hr1 (h : Inv G st) (x y : Fin n) {w : Fin n} (hw : w ∈ pyIncr st (st.find x) (st.find y)) :
    G.ReachesRefl y w := by
  obtain ⟨hw, _, _⟩ := hw
  rcases hw with rfl | hw
  · exact h.find_rl y
  · exact Or.inr ((h.reach_correct y w).1 hw)

theorem pyIncr_hr2 (h : Inv G st) (x y : Fin n) {w : Fin n} (hyw : G.ReachesRefl y w) :
    w ∈ pyIncr st (st.find x) (st.find y) ∨ G.ReachesRefl x w := by
  have hw := h.refl_mem_seed hyw
  by_cases h1 : w ∈ st.reach (st.find x) ∨ w = st.find x
  · right
    rcases h1 with h1 | h1
    · exact Or.inr ((h.reach_correct x w).1 h1)
    · rw [h1]
      exact h.find_rl x
  · left
    refine ⟨?_, fun h' => h1 (Or.inl h'), fun h' => h1 (Or.inr h')⟩
    rcases hw with hw | hw
    · exact Or.inr hw
    · exact Or.inl hw

/-- The context of the pruned loop when no components were merged. -/
theorem pyCtx_noMerge (h : Inv G st) {x y : Fin n} (hxy : x ≠ y) (hn : st.find x ∉ st.reach (st.find y)) :
    PyCtx G x y (st.find y) False (pyIncr st (st.find x) (st.find y)) (st.reach (st.find y) ∪ {st.find y}) st where
  mid := h.noMerge_mid hxy hn
  RO := fun v hv _ w => h.reach_eq v hv w
  L1 := fun u _ => h.find_sameSCC u
  yc_scc := h.find_sameSCC y
  hr1 := fun _ hw => h.pyIncr_hr1 x y hw
  hr2 := fun _ hyw => h.pyIncr_hr2 x y hyw
  hnm := fun _ hyx => by
    rcases hyx with e | p
    · exact hxy e.symm
    · exact hn ((h.reach_correct y (st.find x)).2 (p.trans_refl (h.find_rl x)))
  hMx := fun hM => hM.elim

theorem mergePhase_find (h : Inv G st) (x y u : Fin n) :
    (mergePhase st (st.find x) (st.find y)).find u =
      if (∃ v, st.Mrg x y v ∧ st.find u = v) then st.find x else st.find u := by
  have hxc : st.find (st.find x) = st.find x := h.root_idem x
  obtain ⟨_, _, f3, _⟩ := fold_spec st (st.find x) hxc (st.scc (st.find x))
    (st.reach (st.find x) ∪ {st.find x}) (st.mergeList (st.find y)) (st.mergeList_nodup _)
    (fun v hv => h.mergeList_root _ v hv)
  show (st.mergeAcc (st.find x) (st.find y)).st.find u = _
  exact f3 u

/-- The context of the pruned loop when components were merged. -/
theorem pyCtx_merge (h : Inv G st) {x y : Fin n} (hne : st.find x ≠ st.find y)
    (hm : st.find x ∈ st.reach (st.find y)) :
    PyCtx G x y (st.find y) True (pyIncr st (st.find x) (st.find y))
      ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x})
      (mergePhase st (st.find x) (st.find y)) where
  mid := h.mergePhase_mid hne hm
  RO := fun v hv hvx w => (h.mergePhase_mid hne hm).reach_old v hv (hvx.resolve_right (fun hh => hh trivial)) w
  L1 := by
    intro u hu
    have hu' := hu.resolve_right (fun hh => hh trivial)
    rw [h.mergePhase_find x y u] at hu' ⊢
    by_cases hc : ∃ v, st.Mrg x y v ∧ st.find u = v
    · rw [if_pos hc] at hu'
      exact absurd (h.mergePhase_find_x hm).symm hu'
    · rw [if_neg hc]
      exact h.find_sameSCC u
  yc_scc := h.find_sameSCC y
  hr1 := fun _ hw => h.pyIncr_hr1 x y hw
  hr2 := fun _ hyw => h.pyIncr_hr2 x y hyw
  hnm := fun hf => absurd trivial hf
  hMx := by
    intro _ w
    have mid := h.mergePhase_mid hne hm
    have hfx := h.mergePhase_find_x hm
    have hy : G.Reaches y (st.find x) := (h.reach_correct y (st.find x)).1 hm
    have hhi := mid.reach_hi
    have hlo := mid.reach_lo
    rw [hfx] at hhi hlo ⊢
    constructor
    · intro hw
      exact ⟨x, hfx, hhi w hw⟩
    · rintro ⟨u, hu, p⟩
      rcases (Digraph.reaches_insertEdge_iff G x y u w).1 p with p | ⟨_, hyw⟩
      · exact hlo u w hu p
      · rcases mid.seed_lo w hyw with h1 | h1
        · exact h1
        · have h1' : w = st.find x := h1
          have hsc : (G.insertEdge x y).SameSCC y x :=
            Or.inr ⟨(hy.trans_refl (h.find_rr x)).mono fun a b e => (Digraph.edge_insertEdge G x y a b).2 (Or.inl e),
              Digraph.Reaches.edge ((Digraph.edge_insertEdge G x y x y).2 (Or.inr ⟨rfl, rfl⟩))⟩
          have hfy : (mergePhase st (st.find x) (st.find y)).find y = st.find x := by
            have := (mid.find_same y x).2 hsc
            rw [hfx] at this
            exact this
          rw [h1']
          exact hlo y (st.find x) hfy hy

end Inv

namespace QI

variable {G0 : Digraph n} {x y yc : Fin n} {r R : VSet n} {st0 : State n}

theorem init_noMerge (c : PyCtx G0 x y yc False r R st0) :
    QI G0 x y yc False st0 st0 {st0.find x} ∅ := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, ?_, fun _ hv => ?_, fun hF => hF.elim, fun v hv => ?_,
    Or.inr (Or.inl rfl), fun hF => hF.elim⟩
  · intro v hv
    exact (VSet.mem_empty.1 hv).elim
  · intro v hv
    rcases hv with hv | hv
    · have : v = st0.find x := hv
      subst this
      exact ⟨c.mid.find_mem_dom x, (c.mid.sameSCC_find x).refl_r⟩
    · exact (VSet.mem_empty.1 hv).elim
  · exact VSet.mem_empty.1
  · exact (VSet.mem_empty.1 hv).elim

theorem init_merge (c : PyCtx G0 x y yc True r R st0) {xr : Fin n} (hxr : xr = st0.find x) :
    QI G0 x y yc True st0 st0 (newPreds Variant.fixed (G0.insertEdge x y) st0 ∅ xr) ∅ := by
  subst hxr
  have hxd : st0.find x ∈ st0.dom := c.mid.find_mem_dom x
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, ?_, ?_, ?_, fun v hv => ?_, Or.inl trivial, ?_⟩
  · intro v hv
    exact (VSet.mem_empty.1 hv).elim
  · intro v hv
    rcases hv with hu | hu
    · obtain ⟨w, z, hw, e, hz, _, hzr⟩ := hu
      have hfw : st0.find w = st0.find x := (c.mid.scc_eq _ hxd w).1 hw
      have h1 : (G0.insertEdge x y).ReachesRefl (st0.find z) z := (c.mid.sameSCC_find z).refl_r
      have h2 : (G0.insertEdge x y).ReachesRefl z w := Or.inr (Digraph.Reaches.edge e)
      have h3 : (G0.insertEdge x y).ReachesRefl w (st0.find x) := by
        have := (c.mid.sameSCC_find w).refl_l
        rwa [hfw] at this
      have h4 : (G0.insertEdge x y).ReachesRefl (st0.find x) x := (c.mid.sameSCC_find x).refl_r
      refine ⟨hzr ▸ c.mid.find_mem_dom z, ?_⟩
      rw [← hzr]
      exact h1.trans (h2.trans (h3.trans h4))
    · exact (VSet.mem_empty.1 hu).elim
  · intro v hv hv'
    exact VSet.mem_empty.1 hv'
  · intro _
    refine ⟨?_, VSet.mem_empty.1⟩
    rintro ⟨w, z, hw, e, hz, _, hzr⟩
    apply hz
    exact (c.mid.scc_eq _ hxd z).2 hzr
  · exact (VSet.mem_empty.1 hv).elim
  · intro _ s hs
    obtain ⟨hne, _, w, z, hw, e, hz⟩ := hs
    refine Or.inl ⟨w, z, (c.mid.scc_eq _ hxd w).2 hw, e, ?_, VSet.mem_empty.1, hz⟩
    intro hzs
    exact hne (hz.symm.trans ((c.mid.scc_eq _ hxd z).1 hzs))

end QI

/-- Correctness of the released insertion `do_inc_reach_scc`, with pruning: from a valid state, every run ends in a valid
state for `G + (x, y)`. -/
theorem IncRun.correct {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} (h : Inv G0 st)
    (hrun : IncRun (G0.insertEdge x y) x y st st2) : Inv (G0.insertEdge x y) st2 := by
  cases hrun with
  | loopNoRoot hxy hx => subst hxy; exact h.loop_nonroot hx
  | loopRoot hxy hx => subst hxy; exact h.loop_root hx
  | same hxy hs => exact h.same_scc hxy hs
  | noMerge hxy hne hn hprop =>
    have c := h.pyCtx_noMerge hxy hn
    exact PyProp.correct c hprop (QI.init_noMerge c)
  | merge hxy hne hm hprop =>
    have c := h.pyCtx_merge hne hm
    exact PyProp.correct c hprop (QI.init_merge c (h.mergePhase_find_x hm).symm)

/-! Totality: the loop cannot get stuck. The weight of the pending set decreases at every iteration, as for `AddRun`. -/

namespace QI

variable {G0 : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 st : State n} {P V : VSet n}

theorem wt_prune_lt (q : QI G0 x y yc M st0 st P V) {v : Fin n} (hv : v ∈ P) :
    wt (State.rank (G0.insertEdge x y) st0) (P \ {v}) < wt (State.rank (G0.insertEdge x y) st0) P := by
  rw [wt_split _ P hv]
  have : 0 < (n + 1) ^ State.rank (G0.insertEdge x y) st0 v := Nat.pow_pos (Nat.succ_pos n)
  omega

theorem wt_step_lt (c : PyCtx G0 x y yc M r R st0) (q : QI G0 x y yc M st0 st P V) {v : Fin n} (hv : v ∈ P) :
    wt (State.rank (G0.insertEdge x y) st0)
        ((P \ {v}) ∪ newPreds Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v) <
      wt (State.rank (G0.insertEdge x y) st0) P := by
  have hvd : v ∈ st0.dom := (q.aff v (Or.inl hv)).1
  rw [wt_split _ P hv]
  have hlow : wt (State.rank (G0.insertEdge x y) st0)
      (newPreds Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v) <
      (n + 1) ^ State.rank (G0.insertEdge x y) st0 v := by
    apply wt_lt_of_low
    intro s hs
    obtain ⟨w, z, hw, e, hz, _, hzr⟩ := hs
    have hzr' : st0.find z = s := by rw [← q.find_eq]; exact hzr
    have hws : w ∈ st0.scc v := by rw [← q.scc_eq']; exact hw
    have hzs : z ∉ st0.scc v := by rw [← q.scc_eq']; exact hz
    have hrne : s ≠ v := by
      intro hrv
      apply hzs
      exact (c.mid.scc_eq v hvd z).2 (hzr'.trans hrv)
    exact c.mid.rank_lt ⟨hrne, hzr' ▸ c.mid.find_mem_dom z, w, z, (c.mid.scc_eq v hvd w).1 hws, e, hzr'⟩
  have hu := wt_union_le (State.rank (G0.insertEdge x y) st0) (P \ {v})
    (newPreds Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v)
  omega

end QI

theorem PyProp.exists {G0 : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 : State n}
    (c : PyCtx G0 x y yc M r R st0) :
    ∀ (m : Nat) {st : State n} {P V : VSet n}, wt (State.rank (G0.insertEdge x y) st0) P = m →
      QI G0 x y yc M st0 st P V → ∃ st2, PyProp (G0.insertEdge x y) yc r st P V st2 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro st P V hm q
    by_cases hne : ∃ v, v ∈ P
    · obtain ⟨v, hv⟩ := hne
      by_cases hp : yc ∈ st.reach v
      · obtain ⟨st2, hr⟩ := ih _ (hm ▸ q.wt_prune_lt hv) rfl (q.prune_step c hv hp)
        exact ⟨st2, PyProp.prune hv hp hr⟩
      · obtain ⟨st2, hr⟩ := ih _ (hm ▸ q.wt_step_lt c hv) rfl (q.step_step c hv hp)
        exact ⟨st2, PyProp.step hv hp hr⟩
    · exact ⟨st, PyProp.done fun v hv => hne ⟨v, hv⟩⟩

/-- Totality of the released insertion: from a valid state a terminating run exists. -/
theorem IncRun.exists {n : Nat} {G0 : Digraph n} {st : State n} (h : Inv G0 st) (x y : Fin n) :
    ∃ st2, IncRun (G0.insertEdge x y) x y st st2 := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ st.dom
    · exact ⟨_, IncRun.loopRoot rfl hx⟩
    · exact ⟨_, IncRun.loopNoRoot rfl hx⟩
  · by_cases hs : st.find x = st.find y
    · exact ⟨_, IncRun.same hxy hs⟩
    · by_cases hm : st.find x ∈ st.reach (st.find y)
      · have c := h.pyCtx_merge hs hm
        obtain ⟨st2, hr⟩ := PyProp.exists c _ rfl (QI.init_merge c (h.mergePhase_find_x hm).symm)
        exact ⟨st2, IncRun.merge hxy hs hm hr⟩
      · have c := h.pyCtx_noMerge hxy hm
        obtain ⟨st2, hr⟩ := PyProp.exists c _ rfl (QI.init_noMerge c)
        exact ⟨st2, IncRun.noMerge hxy hs hm hr⟩

end

end SccReach
