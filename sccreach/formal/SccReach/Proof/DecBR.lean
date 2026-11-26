module

public import SccReach.Proof.DecLost

/-! X09, part 2: the state after the rebuild block of the released batch deletion.

`BR` collects what the rebuild block (`unmerge` of the components with a deleted inner edge, `nuutila_reach_scc` on their
union `oldscc`, the unions and `reach[v] = rs[v] | subreach[v]` for the new roots) establishes. `BR.lostCtx` derives the context of the
final loop from it; the fold that produces such a state is proved in `DecBatch.lean`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- Delete a list of edges. -/
@[expose] def delEdges (G : Digraph n) (es : List (Fin n × Fin n)) : Digraph n :=
  es.foldl (fun H e => H.deleteEdge e.1 e.2) G

theorem edge_delEdges (G : Digraph n) (es : List (Fin n × Fin n)) (a b : Fin n) :
    (delEdges G es).Edge a b ↔ G.Edge a b ∧ (a, b) ∉ es := by
  induction es generalizing G with
  | nil => simp [delEdges]
  | cons e es ih =>
    have : delEdges G (e :: es) = delEdges (G.deleteEdge e.1 e.2) es := rfl
    rw [this, ih, Digraph.edge_deleteEdge, List.mem_cons]
    rcases e with ⟨x, y⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun h => h.elim h2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩

theorem delEdges_append (G : Digraph n) (l m : List (Fin n × Fin n)) :
    delEdges G (l ++ m) = delEdges (delEdges G l) m := by
  simp [delEdges, List.foldl_append]

theorem subGraph_le_of_subset (G : Digraph n) {S T : VSet n} (h : ∀ x, x ∈ S → x ∈ T) : (G.subGraph S).Le (G.subGraph T) := by
  intro a b e
  obtain ⟨e1, e2, e3⟩ := (Digraph.edge_subGraph G S a b).1 e
  exact (Digraph.edge_subGraph G T a b).2 ⟨e1, h _ e2, h _ e3⟩

theorem sameSCC_mono {H G : Digraph n} (h : H.Le G) {a b : Fin n} (hs : H.SameSCC a b) : G.SameSCC a b := by
  rw [Digraph.sameSCC_iff_mutualRefl] at hs ⊢
  exact ⟨hs.1.mono h, hs.2.mono h⟩

/-- `rs[w] = reach[z] - sccs[z]` for `w` in the old component `z`. -/
@[expose] def rsOf (st1 : State n) (w : Fin n) : VSet n := st1.reach (st1.find w) \ st1.scc (st1.find w)

/-- The state `s1` produced by the rebuild block, seen from `st1` (the state before the block, valid for `G1`). `Z` is the set
of rebuilt components, `oldscc` their union, `sub` the answer of `nuutila_reach_scc` on `oldscc`. -/
structure BR (G1 G : Digraph n) (st1 : State n) (Z oldscc : VSet n) (sub : SubResult n) (s1 : State n) : Prop where
  inv : Inv G1 st1
  le : G.Le G1
  zroot : ∀ z, z ∈ Z → st1.find z = z
  old_iff : ∀ w, w ∈ oldscc ↔ st1.find w ∈ Z
  noD : ∀ a b, G1.Edge a b → ¬ G.Edge a b → st1.find a = st1.find b → st1.find a ∈ Z
  ok : SubOK G oldscc sub
  find_out : ∀ u, u ∉ oldscc → s1.find u = st1.find u
  find_in : ∀ u, u ∈ oldscc → s1.find u ∈ sub.roots ∧ u ∈ sub.comp (s1.find u)
  dom_iff : ∀ r, r ∈ s1.dom ↔ (r ∈ st1.dom ∧ r ∉ Z) ∨ r ∈ sub.roots
  scc_new : ∀ r, r ∈ sub.roots → s1.scc r = sub.comp r
  scc_old : ∀ r, r ∉ sub.roots → s1.scc r = st1.scc r
  reach_new : ∀ r, r ∈ sub.roots → s1.reach r = rsOf st1 r ∪ sub.subreach r
  reach_old : ∀ r, r ∉ sub.roots → s1.reach r = st1.reach r

namespace BR

variable {G1 G : Digraph n} {st1 : State n} {Z oldscc : VSet n} {sub : SubResult n} {s1 : State n}

theorem roots_old (h : BR G1 G st1 Z oldscc sub s1) {r : Fin n} (hr : r ∈ sub.roots) : r ∈ oldscc := h.ok.roots_sub r hr

theorem find_self (h : BR G1 G st1 Z oldscc sub s1) {r : Fin n} (hr : r ∈ sub.roots) : s1.find r = r := by
  obtain ⟨h1, h2⟩ := h.find_in r (h.roots_old hr)
  exact h.ok.comp_unique h1 hr h2 (h.ok.self_mem hr)

theorem find_out_old (h : BR G1 G st1 Z oldscc sub s1) {v : Fin n} (hv : v ∉ oldscc) : st1.find v ∉ oldscc := by
  intro hh
  apply hv
  rw [h.old_iff] at hh ⊢
  rwa [h.inv.root_idem v] at hh

theorem root_idem (h : BR G1 G st1 Z oldscc sub s1) (v : Fin n) : s1.find (s1.find v) = s1.find v := by
  by_cases hv : v ∈ oldscc
  · exact h.find_self (h.find_in v hv).1
  · rw [h.find_out v hv, h.find_out _ (h.find_out_old hv), h.inv.root_idem]

/-- Members of a component of the oracle are in the old SCC of the root. -/
theorem find_of_find (h : BR G1 G st1 Z oldscc sub s1) {u r : Fin n} (hr : r ∈ sub.roots) (hu : s1.find u = r) :
    u ∈ oldscc ∧ u ∈ sub.comp r := by
  by_cases huo : u ∈ oldscc
  · exact ⟨huo, by have := (h.find_in u huo).2; rwa [hu] at this⟩
  · exfalso
    have := h.find_out u huo
    rw [hu] at this
    exact h.find_out_old huo (this ▸ h.roots_old hr)

theorem same_G (h : BR G1 G st1 Z oldscc sub s1) {u w : Fin n} (hs : G.SameSCC u w) : st1.find u = st1.find w :=
  (h.inv.find_same u w).2 (sameSCC_mono h.le hs)

/-- A component that is not rebuilt stays strongly connected after the batch. -/
theorem survive (h : BR G1 G st1 Z oldscc sub s1) {u w : Fin n} (hs : st1.find u = st1.find w) (hz : st1.find u ∉ Z) :
    G.SameSCC u w := by
  have hS : ∀ v, v ∈ st1.scc (st1.find u) ↔ st1.find v = st1.find u := fun v =>
    h.inv.scc_eq _ (h.inv.find_mem_dom u) v
  have hconv : G1.Convex (st1.scc (st1.find u)) := by
    rw [h.inv.scc_correct u]
    exact Digraph.convex_sccOf G1 u
  have hG1 : G1.SameSCC u w := (h.inv.find_same u w).1 hs
  have hint : ∀ a b, (G1.subGraph (st1.scc (st1.find u))).Edge a b → G.Edge a b := by
    intro a b e
    obtain ⟨e1, e2, e3⟩ := (Digraph.edge_subGraph G1 _ a b).1 e
    refine Classical.byContradiction fun hn => hz ?_
    have ha := (hS a).1 e2
    have hb := (hS b).1 e3
    have := h.noD a b e1 hn (ha.trans hb.symm)
    rwa [ha] at this
  have hreach : ∀ a b, a ∈ st1.scc (st1.find u) → b ∈ st1.scc (st1.find u) → G1.Reaches a b → G.Reaches a b := by
    intro a b ha hb p
    exact (Digraph.reaches_subGraph_of_convex (fun x y e => e) hconv ha hb p).mono hint
  have hu : u ∈ st1.scc (st1.find u) := (hS u).2 rfl
  have hw : w ∈ st1.scc (st1.find u) := (hS w).2 hs.symm
  rw [Digraph.sameSCC_iff_mutualRefl] at hG1 ⊢
  refine ⟨?_, ?_⟩
  · rcases hG1.1 with rfl | p
    · exact Or.inl rfl
    · exact Or.inr (hreach _ _ hu hw p)
  · rcases hG1.2 with rfl | p
    · exact Or.inl rfl
    · exact Or.inr (hreach _ _ hw hu p)

/-- Inside the rebuilt components, `G`-equivalence is equivalence in the sub-graph on `oldscc`. -/
theorem same_sub (h : BR G1 G st1 Z oldscc sub s1) {u w : Fin n} (hu : u ∈ oldscc) (hw : w ∈ oldscc) :
    G.SameSCC u w ↔ (G.subGraph oldscc).SameSCC u w := by
  constructor
  · intro hs
    have hf : st1.find u = st1.find w := h.same_G hs
    have hz : st1.find u ∈ Z := (h.old_iff u).1 hu
    have hS : ∀ v, v ∈ st1.scc (st1.find u) ↔ st1.find v = st1.find u := fun v =>
      h.inv.scc_eq _ (h.inv.find_mem_dom u) v
    have hconv : G1.Convex (st1.scc (st1.find u)) := by
      rw [h.inv.scc_correct u]
      exact Digraph.convex_sccOf G1 u
    have hsub : ∀ v, v ∈ st1.scc (st1.find u) → v ∈ oldscc := fun v hv =>
      (h.old_iff v).2 (by rw [(hS v).1 hv]; exact hz)
    have hu' : u ∈ st1.scc (st1.find u) := (hS u).2 rfl
    have hw' : w ∈ st1.scc (st1.find u) := (hS w).2 hf.symm
    have hmono := subGraph_le_of_subset G hsub
    rw [Digraph.sameSCC_iff_mutualRefl] at hs ⊢
    refine ⟨?_, ?_⟩
    · rcases hs.1 with rfl | p
      · exact Or.inl rfl
      · exact Or.inr ((Digraph.reaches_subGraph_of_convex h.le hconv hu' hw' p).mono hmono)
    · rcases hs.2 with rfl | p
      · exact Or.inl rfl
      · exact Or.inr ((Digraph.reaches_subGraph_of_convex h.le hconv hw' hu' p).mono hmono)
  · exact sameSCC_mono (Digraph.le_subGraph G _)

theorem findOK (h : BR G1 G st1 Z oldscc sub s1) : FindOK G s1 where
  root_idem := h.root_idem
  dom_iff := by
    intro r
    rw [h.dom_iff]
    constructor
    · rintro (⟨hd, hz⟩ | hr)
      · have hr' : st1.find r = r := (h.inv.dom_iff r).1 hd
        have hro : r ∉ oldscc := fun hh => hz (by rw [← hr']; exact (h.old_iff r).1 hh)
        rw [h.find_out r hro, hr']
      · exact h.find_self hr
    · intro hr
      by_cases hro : r ∈ oldscc
      · exact Or.inr (hr ▸ (h.find_in r hro).1)
      · left
        rw [h.find_out r hro] at hr
        refine ⟨(h.inv.dom_iff r).2 hr, fun hz => hro ((h.old_iff r).2 (by rw [hr]; exact hz))⟩
  find_same := by
    intro u w
    by_cases hu : u ∈ oldscc <;> by_cases hw : w ∈ oldscc
    · obtain ⟨hr1, hc1⟩ := h.find_in u hu
      obtain ⟨hr2, hc2⟩ := h.find_in w hw
      rw [h.same_sub hu hw]
      constructor
      · intro e
        rw [e] at hc1
        have q1 := ((h.ok.comp_eq _ hr2 u).1 hc1).2
        have q2 := ((h.ok.comp_eq _ hr2 w).1 hc2).2
        exact Digraph.sameSCC_trans (Digraph.sameSCC_symm q1) q2
      · intro hs
        have q1 := ((h.ok.comp_eq _ hr1 u).1 hc1).2
        have q2 := ((h.ok.comp_eq _ hr2 w).1 hc2).2
        have q3 : (G.subGraph oldscc).SameSCC (s1.find u) (s1.find w) :=
          Digraph.sameSCC_trans q1 (Digraph.sameSCC_trans hs (Digraph.sameSCC_symm q2))
        exact h.ok.roots_unique _ _ hr1 hr2 q3
    · rw [h.find_out w hw]
      constructor
      · intro e
        exfalso
        exact h.find_out_old hw (e ▸ (h.find_in u hu).1 |> h.roots_old)
      · intro hs
        exfalso
        have := h.same_G hs
        exact hw ((h.old_iff w).2 (by rw [← this]; exact (h.old_iff u).1 hu))
    · rw [h.find_out u hu]
      constructor
      · intro e
        exfalso
        exact h.find_out_old hu (e.symm ▸ (h.find_in w hw).1 |> h.roots_old)
      · intro hs
        exfalso
        have := h.same_G hs
        exact hu ((h.old_iff u).2 (by rw [this]; exact (h.old_iff w).1 hw))
    · rw [h.find_out u hu, h.find_out w hw]
      constructor
      · intro e
        have hz : st1.find u ∉ Z := fun hz => hu ((h.old_iff u).2 hz)
        exact h.survive e hz
      · exact h.same_G
  scc_eq := by
    intro r hr w
    rw [h.dom_iff] at hr
    rcases hr with ⟨hd, hz⟩ | hr
    · have hrr : r ∉ sub.roots := fun hh => by
        have hro := h.roots_old hh
        exact hz ((h.old_iff r).1 hro |> fun hh' => by rwa [(h.inv.dom_iff r).1 hd] at hh')
      rw [h.scc_old r hrr, h.inv.scc_eq r hd w]
      have hr' : st1.find r = r := (h.inv.dom_iff r).1 hd
      have hro : r ∉ oldscc := fun hh => hz (by rw [← hr']; exact (h.old_iff r).1 hh)
      by_cases hw : w ∈ oldscc
      · constructor
        · intro e
          exact absurd ((h.old_iff w).1 hw) (e ▸ hz)
        · intro e
          exact absurd (e ▸ (h.find_in w hw).1 |> h.roots_old) hro
      · rw [h.find_out w hw]
    · rw [h.scc_new r hr]
      constructor
      · intro hc
        have hwo := h.ok.comp_sub hr hc
        have := (h.find_in w hwo)
        exact h.ok.comp_unique this.1 hr this.2 hc
      · intro e
        exact (h.find_of_find hr e).2

theorem comp_find (h : BR G1 G st1 Z oldscc sub s1) {r u : Fin n} (hr : r ∈ sub.roots) (hu : s1.find u = r) :
    st1.find u = st1.find r := by
  obtain ⟨_, huc⟩ := h.find_of_find hr hu
  have hs := ((h.ok.comp_eq r hr u).1 huc).2
  exact h.same_G (sameSCC_mono (Digraph.le_subGraph G _) (Digraph.sameSCC_symm hs))

theorem refl_find (h : BR G1 G st1 Z oldscc sub s1) (t : Fin n) : G.ReachesRefl t (s1.find t) :=
  h.findOK.refl_of_find (h.root_idem t).symm

/-- The vertices of the reach part `rs` are reached from the old component, and so is the root of their new component. -/
theorem rs_find (h : BR G1 G st1 Z oldscc sub s1) {r t : Fin n} (ht : t ∈ st1.reach (st1.find r)) :
    s1.find t ∈ st1.reach (st1.find r) := by
  have hd : st1.find r ∈ st1.dom := h.inv.find_mem_dom r
  obtain ⟨u', hu', p'⟩ := (h.inv.reach_eq _ hd t).1 ht
  exact (h.inv.reach_eq _ hd _).2 ⟨u', hu', Digraph.Reaches.trans_refl p' ((h.refl_find t).mono h.le)⟩

theorem lostCtx (h : BR G1 G st1 Z oldscc sub s1) {A0 RS' seeds Rs : VSet n}
    (hseeds : ∀ q, q ∈ seeds ↔ (q ∈ A0 ∧ q ∉ oldscc) ∨ q ∈ sub.roots)
    (hRs : ∀ v, v ∈ Rs ↔ v ∈ RS' ∧ v ∈ s1.dom)
    (hA0 : ∀ q, q ∈ A0 → st1.find q = q)
    (hDsrc : ∀ a b, G1.Edge a b → ¬ G.Edge a b → st1.find a ∈ A0 ∨ st1.find a ∈ Z)
    (hcov : ∀ a b, G1.Edge a b → ¬ G.Edge a b → ∀ v, G.ReachesRefl b v → v ∈ RS')
    (hRZ : ∀ z, z ∈ Z → ∀ v, v ∈ st1.reach z → v ∈ RS') :
    LostCtx G1 G s1 seeds Rs (fun r => r ∉ sub.roots) := by
  have fo := h.findOK
  have hzdom : ∀ r, st1.find r ∈ st1.dom := fun r => h.inv.find_mem_dom r
  have hzZ : ∀ r, r ∈ sub.roots → st1.find r ∈ Z := fun r hr => (h.old_iff r).1 (h.roots_old hr)
  have hnew : ∀ r, s1.find r = r → ¬ (r ∉ sub.roots) → r ∈ sub.roots := fun r _ hn =>
    Classical.byContradiction fun hh => hn hh
  refine
  { le := h.le
    fo := fo
    seed_root := fun q hq => ?_
    Rroot := fun z hz => (fo.dom_iff z).1 ((hRs z).1 hz).2
    lost_src := fun u t p hn => ?_
    lost_dst := fun u t p hn => ?_
    old := fun r hr hold t => ?_
    new_seed := fun r hr hn => (hseeds r).2 (Or.inr (hnew r hr hn))
    newH2 := fun r hr hn t => ?_
    newH3 := fun r hr hn t => ?_
    newH4 := fun r hr hn t => ?_ }
  · rcases (hseeds q).1 hq with ⟨hq1, hq2⟩ | hq1
    · exact (h.find_out q hq2).trans (hA0 q hq1)
    · exact h.find_self hq1
  · rcases first_lost p with hg | ⟨a, b, e1, e2, e3⟩
    · exact absurd hg hn
    · refine ⟨a, e3, (hseeds _).2 ?_⟩
      by_cases ha : a ∈ oldscc
      · exact Or.inr (h.find_in a ha).1
      · left
        rcases hDsrc a b e1 e2 with hA | hZ
        · refine ⟨?_, ?_⟩
          · rw [h.find_out a ha]; exact hA
          · rw [h.find_out a ha]; exact h.find_out_old ha
        · exact absurd ((h.old_iff a).2 hZ) ha
  · rcases last_lost p with hg | ⟨a, b, e1, e2, e3⟩
    · exact absurd hg hn
    · exact (hRs _).2 ⟨hcov a b e1 e2 _ (e3.trans (h.refl_find t)), (fo.dom_iff _).2 (h.root_idem t)⟩
  · have hd : r ∈ s1.dom := (fo.dom_iff r).2 hr
    rcases (h.dom_iff r).1 hd with ⟨hd1, hz⟩ | hrr
    · have hr' : st1.find r = r := (h.inv.dom_iff r).1 hd1
      have hro : r ∉ oldscc := fun hh => hz (by rw [← hr']; exact (h.old_iff r).1 hh)
      rw [h.reach_old r hold, h.inv.reach_eq r hd1 t]
      refine exists_congr fun u => and_congr_left fun _ => ?_
      by_cases hu : u ∈ oldscc
      · constructor
        · intro e
          exact absurd (e ▸ (h.old_iff u).1 hu) hz
        · intro e
          exact absurd (e ▸ (h.find_in u hu).1) hold
      · rw [h.find_out u hu]
    · exact absurd hrr hold
  · have hrr := hnew r hr hn
    rintro ⟨u, hu, p⟩
    rw [h.reach_new r hrr]
    obtain ⟨huo, huc⟩ := h.find_of_find hrr hu
    have hfu := h.comp_find hrr hu
    by_cases ht : t ∈ st1.scc (st1.find r)
    · refine VSet.mem_union.2 (Or.inr ((h.ok.subreach_eq r hrr t).2 ?_))
      have hconv : G1.Convex (st1.scc (st1.find r)) := by
        rw [h.inv.scc_correct r]
        exact Digraph.convex_sccOf G1 r
      have hu' : u ∈ st1.scc (st1.find r) := (h.inv.scc_eq _ (hzdom r) u).2 hfu
      have hsub : ∀ v, v ∈ st1.scc (st1.find r) → v ∈ oldscc := fun v hv =>
        (h.old_iff v).2 (by rw [(h.inv.scc_eq _ (hzdom r) v).1 hv]; exact hzZ r hrr)
      have pst := (Digraph.reaches_subGraph_of_convex h.le hconv hu' ht p).mono (subGraph_le_of_subset G hsub)
      exact Digraph.ReachesRefl.trans_reaches (h.ok.mutual_refl hrr huc).1 pst
    · refine VSet.mem_union.2 (Or.inl (VSet.mem_sdiff.2 ⟨?_, ht⟩))
      exact (h.inv.reach_eq _ (hzdom r) t).2 ⟨u, hfu, p.mono h.le⟩
  · have hrr := hnew r hr hn
    intro ht hno
    rw [h.reach_new r hrr] at ht
    rcases VSet.mem_union.1 ht with hrs | hsub
    · obtain ⟨hre, _⟩ := VSet.mem_sdiff.1 hrs
      exact (hRs _).2 ⟨hRZ _ (hzZ r hrr) _ (h.rs_find hre), (fo.dom_iff _).2 (h.root_idem t)⟩
    · exact absurd ⟨r, hr, ((h.ok.subreach_eq r hrr t).1 hsub).mono (Digraph.le_subGraph G _)⟩ hno
  · have hrr := hnew r hr hn
    intro ht
    rw [h.reach_new r hrr] at ht ⊢
    rcases VSet.mem_union.1 ht with hrs | hsub
    · obtain ⟨hre, hnot⟩ := VSet.mem_sdiff.1 hrs
      refine VSet.mem_union.2 (Or.inl (VSet.mem_sdiff.2 ⟨h.rs_find hre, fun hv => hnot ?_⟩))
      have e1 : st1.find (s1.find t) = st1.find r := (h.inv.scc_eq _ (hzdom r) _).1 hv
      have e2 : st1.find t = st1.find (s1.find t) :=
        h.same_G (fo.refl_of_find (h.root_idem t).symm |> fun _ => (fo.find_same t (s1.find t)).1 (h.root_idem t).symm)
      exact (h.inv.scc_eq _ (hzdom r) t).2 (e2.trans e1)
    · refine VSet.mem_union.2 (Or.inr ?_)
      have p := (h.ok.subreach_eq r hrr t).1 hsub
      have hto : t ∈ oldscc := reaches_subGraph_target p
      obtain ⟨hvr, htc⟩ := h.find_in t hto
      have hs := ((h.ok.comp_eq _ hvr t).1 htc).2
      have hs' := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 hs
      exact (h.ok.subreach_eq r hrr _).2 (Digraph.Reaches.trans_refl p hs'.2)

end BR

end

end SccReach
