module

public import SccReach.Proof.IncBatch5

/-! X19, part 6: the Nuutila stage of the repaired `do_inc_batch_reach_scc` on the whole batch.

`batchG G0 es` is the graph with the whole batch. `incGin` is the condensation graph the code hands to Nuutila (the edge
`z -> t` for every edge between a member of `z` and a member of `t`). `incAll` is the vertex set of the full rebuild, `incSub0`
that of the `subgnodes` variant.

`multiFull_inv`: after the merge loop of the full rebuild the state is valid for `batchG G0 es`.
`multiPart_inv`: with the `subgnodes` variant, the three closing loops finish the job. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The graph with the whole batch. -/
@[expose] def batchG (G0 : Digraph n) (es : List (Fin n × Fin n)) : Digraph n := G0.addAll fun x y => (x, y) ∈ es

/-- The graph given to Nuutila: the components of `s` as vertices. -/
@[expose] noncomputable def incGin (G : Digraph n) (s : State n) : Digraph n :=
  fun z => VSet.ofPred fun t => ∃ a b, s.find a = z ∧ G.Edge a b ∧ s.find b = t

theorem incGin_edge (G : Digraph n) (s : State n) (z t : Fin n) :
    (incGin G s).Edge z t ↔ ∃ a b, s.find a = z ∧ G.Edge a b ∧ s.find b = t := Iff.rfl

/-- The vertex set of the full rebuild: every root. -/
@[expose] def incAll (a : IB1 n) : VSet n := VSet.ofPred fun z => z ∈ a.st.dom

/-- The vertex set of the `subgnodes` variant: the roots among the ends of `edgesprop` and their reach sets. -/
@[expose] def incSub0 (a : IB1 n) : VSet n :=
  VSet.ofPred fun z => z ∈ a.st.dom ∧ ∃ p q, q ∈ a.E p ∧ (z = p ∨ z = q ∨ z ∈ a.st.reach p ∨ z ∈ a.st.reach q)

/-- The seeds of the closing loops: the roots of the outside predecessors of the components of `R`. -/
@[expose] def incSeeds (G : Digraph n) (R : VSet n) (s : State n) : VSet n :=
  VSet.ofPred fun q => ∃ xc w z, xc ∈ R ∧ w ∈ s.scc xc ∧ G.Edge z w ∧ z ∉ s.scc xc ∧ s.find z = q

theorem innerG_edge (G0 : Digraph n) (st : State n) (es : List (Fin n × Fin n)) (a b : Fin n) :
    (innerG G0 st es).Edge a b ↔ G0.Edge a b ∨ ((a, b) ∈ es ∧ st.find a = st.find b) :=
  Appendix.BatchInsert.edge_addAll _ _ _ _

theorem batchG_edge (G0 : Digraph n) (es : List (Fin n × Fin n)) (a b : Fin n) :
    (batchG G0 es).Edge a b ↔ G0.Edge a b ∨ (a, b) ∈ es :=
  Appendix.BatchInsert.edge_addAll _ _ _ _

theorem stage_mk {G1 G : Digraph n} {st1 : State n} {S0 : VSet n} (h1 : Inv G1 st1)
    (hle : ∀ a b, G1.Edge a b → G.Edge a b) (hd : ∀ z, z ∈ S0 → z ∈ st1.dom)
    (hnew : ∀ a b, G.Edge a b → ¬ G1.Edge a b → st1.find a ∈ S0)
    (hcl : ∀ a b, G.Edge a b → st1.find a ∈ S0 → st1.find b ∈ S0) :
    Stage G1 G st1 S0 ((incGin G st1).subGraph S0) where
  inv1 := h1
  le := hle
  S0dom := hd
  newsrc := hnew
  closed := hcl
  gs_edge := fun z t => by
    rw [Digraph.edge_subGraph, incGin_edge]
    constructor
    · rintro ⟨⟨a, b, ha, e, hb⟩, hz, ht⟩
      exact ⟨hz, ht, a, b, ha, e, hb⟩
    · rintro ⟨hz, ht, a, b, ha, e, hb⟩
      exact ⟨⟨a, b, ha, e, hb⟩, hz, ht⟩

section batch

variable {G0 : Digraph n} {st : State n} {es : List (Fin n × Fin n)}

theorem ib1_find (hI : Inv G0 st) (es : List (Fin n × Fin n)) (u : Fin n) : (ib1 st es).st.find u = st.find u :=
  congrFun (ib1_spec hI es).find u

theorem batch_le (es : List (Fin n × Fin n)) (st : State n) :
    ∀ a b, (innerG G0 st es).Edge a b → (batchG G0 es).Edge a b := by
  intro a b e
  rcases (innerG_edge _ _ _ _ _).1 e with e | ⟨e, _⟩
  · exact (batchG_edge _ _ _ _).2 (Or.inl e)
  · exact (batchG_edge _ _ _ _).2 (Or.inr e)

/-- A batch edge that is not inside a component of the batch is recorded in `edgesprop`. -/
theorem batch_cross (hI : Inv G0 st) {a b : Fin n} (e : (batchG G0 es).Edge a b) (hn : ¬ (innerG G0 st es).Edge a b) :
    st.find a ≠ st.find b ∧ st.find b ∈ (ib1 st es).E (st.find a) := by
  have B := ib1_spec hI es
  have hm : (a, b) ∈ es := by
    rcases (batchG_edge _ _ _ _).1 e with e | e
    · exact absurd ((innerG_edge _ _ _ _ _).2 (Or.inl e)) hn
    · exact e
  have hne : st.find a ≠ st.find b := fun h => hn ((innerG_edge _ _ _ _ _).2 (Or.inr ⟨hm, h⟩))
  exact ⟨hne, (B.E_iff _ _).2 ⟨a, b, hm, hne, rfl, rfl⟩⟩

theorem E_dom (hI : Inv G0 st) {p q : Fin n} (h : q ∈ (ib1 st es).E p) :
    p ∈ (ib1 st es).st.dom ∧ q ∈ (ib1 st es).st.dom := by
  have B := ib1_spec hI es
  obtain ⟨x, y, _, _, rfl, rfl⟩ := (B.E_iff _ _).1 h
  exact ⟨by rw [B.dom]; exact hI.find_mem_dom x, by rw [B.dom]; exact hI.find_mem_dom y⟩

/-- The full rebuild: Nuutila runs on every root. -/
theorem stage_full (hI : Inv G0 st) (es : List (Fin n × Fin n)) :
    Stage (innerG G0 st es) (batchG G0 es) (ib1 st es).st (incAll (ib1 st es))
      ((incGin (batchG G0 es) (ib1 st es).st).subGraph (incAll (ib1 st es))) := by
  have B := ib1_spec hI es
  exact stage_mk B.inv (batch_le es st) (fun z hz => hz)
    (fun a b _ _ => B.inv.find_mem_dom a) (fun a b _ _ => B.inv.find_mem_dom b)

/-- The `subgnodes` variant. -/
theorem stage_part (hI : Inv G0 st) (es : List (Fin n × Fin n)) :
    Stage (innerG G0 st es) (batchG G0 es) (ib1 st es).st (incSub0 (ib1 st es))
      ((incGin (batchG G0 es) (ib1 st es).st).subGraph (incSub0 (ib1 st es))) := by
  have B := ib1_spec hI es
  have hf := ib1_find hI es
  refine stage_mk B.inv (batch_le es st) (fun z hz => hz.1) (fun a b e hn => ?_) (fun a b e ha => ?_)
  · obtain ⟨_, hE⟩ := batch_cross hI e hn
    exact ⟨B.inv.find_mem_dom a, st.find a, st.find b, hE, Or.inl (hf a)⟩
  · by_cases hn : (innerG G0 st es).Edge a b
    · obtain ⟨_, p, q, hq, hz⟩ := ha
      have hpd := (E_dom hI hq).1
      have hqd := (E_dom hI hq).2
      -- a root `p0` of the list with a vertex `u` of its component reaching `a`
      have key : ∃ p0 u, (p0 = p ∨ p0 = q) ∧ (ib1 st es).st.find u = p0 ∧
          (innerG G0 st es).ReachesRefl u a := by
        rcases hz with hz | hz | hz | hz
        · exact ⟨p, a, Or.inl rfl, hz, Or.inl rfl⟩
        · exact ⟨q, a, Or.inr rfl, hz, Or.inl rfl⟩
        · obtain ⟨u, hu, pa⟩ := (B.inv.reach_eq p hpd _).1 hz
          exact ⟨p, u, Or.inl rfl, hu, Digraph.ReachesRefl.of_reaches (pa.trans_refl (B.inv.find_rr a))⟩
        · obtain ⟨u, hu, pa⟩ := (B.inv.reach_eq q hqd _).1 hz
          exact ⟨q, u, Or.inr rfl, hu, Digraph.ReachesRefl.of_reaches (pa.trans_refl (B.inv.find_rr a))⟩
      obtain ⟨p0, u, hp0, hu, pu⟩ := key
      have hab : (innerG G0 st es).Edge a b := hn
      have hub : (innerG G0 st es).Reaches u b := pu.tail hab
      have hub' : (innerG G0 st es).Reaches u ((ib1 st es).st.find b) := hub.trans_refl (B.inv.find_rl b)
      have hmem : (ib1 st es).st.find b ∈ (ib1 st es).st.reach p0 := by
        have := (B.inv.reach_correct u _).2 hub'
        rwa [hu] at this
      refine ⟨B.inv.find_mem_dom b, ?_⟩
      -- p0 is one of the ends: use the entry `hq`
      rcases hp0 with h0 | h0
      · rw [h0] at hmem
        exact ⟨p, q, hq, Or.inr (Or.inr (Or.inl hmem))⟩
      · rw [h0] at hmem
        exact ⟨p, q, hq, Or.inr (Or.inr (Or.inr hmem))⟩
    · obtain ⟨_, hE⟩ := batch_cross hI e hn
      exact ⟨B.inv.find_mem_dom b, st.find a, st.find b, hE, Or.inr (Or.inl (hf b))⟩

end batch

/-! ### The merge loop on the whole batch -/

section multi

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n} {lw : Fin n → List (Fin n)}

theorem multi_IM (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {lroots : List (Fin n)} (hnd : lroots.Nodup) (hroots : ∀ v, v ∈ lroots ↔ v ∈ sub.roots) :
    IM G st1 sub lroots (lroots.foldl (incStep sub lw) st1) := by
  have := IM.fold c hok hlw lroots [] st1 hnd (fun v hv => ⟨(hroots v).1 hv, by simp⟩) (by simp)
    (IM.init G st1 sub)
  simpa using this

theorem Merged.inv_of_all {s : State n} {R : VSet n} (m : Merged G1 G s R) (hall : ∀ r, r ∈ s.dom → r ∈ R) :
    Inv G s :=
  ⟨m.fo.root_idem, m.fo.dom_iff, m.fo.find_same, m.fo.scc_eq, fun r hr w => m.R_exact r (hall r hr) w⟩

/-- With every root in the Nuutila call, the merge loop leaves a valid state. -/
theorem multiFull_inv (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {lroots : List (Fin n)} (hnd : lroots.Nodup) (hroots : ∀ v, v ∈ lroots ↔ v ∈ sub.roots)
    (hall : ∀ r, r ∈ st1.dom → r ∈ S0) : Inv G (lroots.foldl (incStep sub lw) st1) := by
  have hIM := multi_IM c hok hlw hnd hroots
  refine (IM.final c hok hroots hIM).inv_of_all fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := (hIM.dom r).1 hr
  obtain ⟨v, hv, hc⟩ := hok.cover r (hall r hr1)
  exact hr2 v ((hroots v).2 hv) hc ▸ hv

/-- With the `subgnodes` variant, the closing loops finish the job. -/
theorem multiPart_inv (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {lroots : List (Fin n)} (hnd : lroots.Nodup) (hroots : ∀ v, v ∈ lroots ↔ v ∈ sub.roots)
    {pr : Fin n → List (Fin n)} (hp : PredOK G pr) {s2 : State n}
    (h : IncLoops3 pr (lroots.foldl (incStep sub lw) st1)
      (incSeeds G sub.roots (lroots.foldl (incStep sub lw) st1)) sub.roots s2) : Inv G s2 :=
  IncLoops3.correct (IM.final c hok hroots (multi_IM c hok hlw hnd hroots)) hp (fun _ => Iff.rfl) h

end multi

end

end SccReach
