module

public import SccReach.Proof.IncBatch1
public import SccReach.Proof.DecBatch2

/-! X19, part 2: the Nuutila stage of the repaired `do_inc_batch_reach_scc`.

`Stage` collects what is known about the state `st1` after the first loop, the new graph `G` and the vertex set `S0` of the
Nuutila call (all roots in the full rebuild, the roots in `subgnodes` otherwise): `G` extends `G1` by edges that start in
`S0`, and `S0` is closed under the successors in `G`. Then the condensation graph `Gs` restricted to `S0` has the reachability
of `G` between roots of `S0` (`gs_reaches_iff`), and the same strongly connected components (`gs_sameSCC_iff`).

`IM` is the invariant of the merge loop over the roots returned by Nuutila, in any order (`IM.fold`): merged components, their
union-find roots, and the reach sets of the processed roots are those of `G`; everything else is untouched. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

theorem sameSCC_mono' {G H : Digraph n} (h : ∀ a b, G.Edge a b → H.Edge a b) {x y : Fin n} (hs : G.SameSCC x y) :
    H.SameSCC x y := by
  rcases hs with rfl | ⟨p, q⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p.mono h, q.mono h⟩

/-- The data of the Nuutila stage. -/
structure Stage (G1 G : Digraph n) (st1 : State n) (S0 : VSet n) (Gs : Digraph n) : Prop where
  inv1 : Inv G1 st1
  le : ∀ a b, G1.Edge a b → G.Edge a b
  S0dom : ∀ z, z ∈ S0 → z ∈ st1.dom
  newsrc : ∀ a b, G.Edge a b → ¬ G1.Edge a b → st1.find a ∈ S0
  closed : ∀ a b, G.Edge a b → st1.find a ∈ S0 → st1.find b ∈ S0
  gs_edge : ∀ z t, Gs.Edge z t ↔ z ∈ S0 ∧ t ∈ S0 ∧ ∃ a b, st1.find a = z ∧ G.Edge a b ∧ st1.find b = t

namespace Stage

variable {G1 G : Digraph n} {st1 : State n} {S0 : VSet n} {Gs : Digraph n}

theorem sameSCC_find (c : Stage G1 G st1 S0 Gs) (u : Fin n) : G.SameSCC u (st1.find u) :=
  sameSCC_mono' c.le (c.inv1.find_sameSCC u)

theorem refl_of_find (c : Stage G1 G st1 S0 Gs) {a b : Fin n} (e : st1.find a = st1.find b) : G.ReachesRefl a b :=
  ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (sameSCC_mono' c.le ((c.inv1.find_same a b).1 e))).1

theorem root_of_S0 (c : Stage G1 G st1 S0 Gs) {z : Fin n} (hz : z ∈ S0) : st1.find z = z :=
  (c.inv1.dom_iff z).1 (c.S0dom z hz)

theorem closed_reaches (c : Stage G1 G st1 S0 Gs) {a b : Fin n} (hf : st1.find a ∈ S0) (p : G.Reaches a b) :
    st1.find b ∈ S0 := by
  induction p with
  | edge e => exact c.closed _ _ e hf
  | tail p e ih => exact c.closed _ _ e ih

theorem gs_reaches_iff (c : Stage G1 G st1 S0 Gs) {z t : Fin n} (hz : z ∈ S0) (ht : t ∈ S0) :
    Gs.Reaches z t ↔ ∃ a b, st1.find a = z ∧ st1.find b = t ∧ G.Reaches a b := by
  constructor
  · intro p
    induction p with
    | edge e =>
      obtain ⟨_, _, a, b, ha, hab, hb⟩ := (c.gs_edge _ _).1 e
      exact ⟨a, b, ha, hb, Digraph.Reaches.edge hab⟩
    | @tail y t' _ e ih =>
      have hy : y ∈ S0 := ((c.gs_edge _ _).1 e).1
      obtain ⟨a, b, ha, hb, hp⟩ := ih hy
      obtain ⟨_, _, a', b', ha', hab', hb'⟩ := (c.gs_edge _ _).1 e
      have hr : G.ReachesRefl b a' := c.refl_of_find (hb.trans ha'.symm)
      exact ⟨a, b', ha, hb', (hp.trans_refl hr).tail hab'⟩
  · rintro ⟨a, b, ha, hb, p⟩
    have key : ∀ a b, G.Reaches a b → st1.find a ∈ S0 → Gs.Reaches (st1.find a) (st1.find b) := by
      intro a b p
      induction p with
      | edge e => exact fun hfa => Digraph.Reaches.edge ((c.gs_edge _ _).2 ⟨hfa, c.closed _ _ e hfa, _, _, rfl, e, rfl⟩)
      | tail p e ih =>
        intro hfa
        have hy := c.closed_reaches hfa p
        exact (ih hfa).tail ((c.gs_edge _ _).2 ⟨hy, c.closed _ _ e hy, _, _, rfl, e, rfl⟩)
    have := key a b p (ha ▸ hz)
    rw [ha, hb] at this
    exact this

theorem gs_sameSCC_iff (c : Stage G1 G st1 S0 Gs) {z t : Fin n} (hz : z ∈ S0) (ht : t ∈ S0) :
    Gs.SameSCC z t ↔ G.SameSCC z t := by
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · obtain ⟨a, b, ha, hb, p⟩ := (c.gs_reaches_iff hz ht).1 p
      obtain ⟨a', b', ha', hb', q⟩ := (c.gs_reaches_iff ht hz).1 q
      have rz : st1.find z = z := c.root_of_S0 hz
      have rt : st1.find t = t := c.root_of_S0 ht
      refine Or.inr ⟨?_, ?_⟩
      · exact (c.refl_of_find (rz.trans ha.symm)).trans_reaches (p.trans_refl (c.refl_of_find (hb.trans rt.symm)))
      · exact (c.refl_of_find (rt.trans ha'.symm)).trans_reaches (q.trans_refl (c.refl_of_find (hb'.trans rz.symm)))
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · have rz : st1.find z = z := c.root_of_S0 hz
      have rt : st1.find t = t := c.root_of_S0 ht
      exact Or.inr ⟨(c.gs_reaches_iff hz ht).2 ⟨z, t, rz, rt, p⟩, (c.gs_reaches_iff ht hz).2 ⟨t, z, rt, rz, q⟩⟩

/-- A path that stays outside `S0` uses only edges of `G1`. -/
theorem outside_reaches (c : Stage G1 G st1 S0 Gs) {a b : Fin n} (ha : st1.find a ∉ S0) (hb : st1.find b ∉ S0)
    (p : G.Reaches a b) : G1.Reaches a b := by
  induction p with
  | edge e =>
    refine Digraph.Reaches.edge ?_
    exact Classical.byContradiction fun h => ha (c.newsrc _ _ e h)
  | @tail y z p e ih =>
    have hy : st1.find y ∉ S0 := fun h => hb (c.closed _ _ e h)
    have hn : G1.Edge y z := Classical.byContradiction fun h => hy (c.newsrc _ _ e h)
    exact (ih hy).tail hn

end Stage

/-! ### The merge loop -/

/-- One iteration of the merge loop (lines 266-276 of the repaired code): `reach[v]` collects `subreach[v]` and, for every
alive `z` in it, `sccs[z]` (the repair of E28 drops the redundant `reach[z]`, which costs `O(n^3)`); the other members of the group are united into `v` and deleted. -/
@[expose] noncomputable def incStep (sub : SubResult n) (lw : Fin n → List (Fin n)) (s : State n) (v : Fin n) : State n :=
  (((lw v).foldl (fun a w => (a.union v w).deleteRoot w) s).setScc v
      (s.scc v ∪ VSet.ofPred fun t => ∃ w, w ∈ lw v ∧ t ∈ s.scc w)).setReach v
    (s.reach v ∪ sub.subreach v ∪
      VSet.ofPred fun t => ∃ z, z ∈ sub.subreach v ∧ z ∈ s.dom ∧ t ∈ s.scc z)

theorem fold_incUnion_fields (v : Fin n) (l : List (Fin n)) :
    ∀ (s : State n), (l.foldl (fun a w => (a.union v w).deleteRoot w) s).scc = s.scc ∧
      (l.foldl (fun a w => (a.union v w).deleteRoot w) s).reach = s.reach ∧
      ∀ r, r ∈ (l.foldl (fun a w => (a.union v w).deleteRoot w) s).dom ↔ r ∈ s.dom ∧ r ∉ l := by
  induction l with
  | nil => intro s; exact ⟨rfl, rfl, fun r => by simp⟩
  | cons w l ih =>
    intro s
    obtain ⟨h1, h2, h3⟩ := ih ((s.union v w).deleteRoot w)
    refine ⟨h1, h2, fun r => ?_⟩
    show r ∈ (l.foldl (fun a w => (a.union v w).deleteRoot w) ((s.union v w).deleteRoot w)).dom ↔ _
    rw [h3 r]
    show (r ∈ s.dom \ {w} ∧ r ∉ l) ↔ _
    rw [VSet.mem_sdiff, VSet.mem_singleton, List.mem_cons]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨a, fun h => h.elim b c⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a, fun h => b (Or.inl h)⟩, fun h => b (Or.inr h)⟩

theorem fold_incUnion_find (v : Fin n) (l : List (Fin n)) (hnd : l.Nodup) (hv : v ∉ l) :
    ∀ (s : State n), s.find v = v → (∀ w, w ∈ l → s.find w = w) →
      ∀ u, (l.foldl (fun a w => (a.union v w).deleteRoot w) s).find u = if s.find u ∈ l then v else s.find u := by
  induction l with
  | nil => intro s _ _ u; simp
  | cons w l ih =>
    intro s hfv hroot u
    have hwl : w ∉ l := (List.nodup_cons.1 hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.1 hnd).2
    have hvl : v ∉ l := fun h => hv (List.mem_cons_of_mem _ h)
    have hvw : v ≠ w := fun e => hv (e ▸ List.mem_cons_self)
    have hfw : s.find w = w := hroot w List.mem_cons_self
    have hfind : ∀ u, ((s.union v w).deleteRoot w).find u = if s.find u = w then v else s.find u := by
      intro u
      show (if s.find u = s.find w then s.find v else s.find u) = _
      rw [hfw, hfv]
    show (l.foldl (fun a w => (a.union v w).deleteRoot w) ((s.union v w).deleteRoot w)).find u = _
    rw [ih hnd' hvl ((s.union v w).deleteRoot w) ?_ ?_ u]
    · rw [hfind u]
      by_cases hu : s.find u = w
      · rw [if_pos hu, if_neg hvl, if_pos (by rw [hu]; exact List.mem_cons_self)]
      · rw [if_neg hu]
        by_cases hl : s.find u ∈ l
        · rw [if_pos hl, if_pos (List.mem_cons_of_mem _ hl)]
        · rw [if_neg hl, if_neg]
          intro hh
          rcases List.mem_cons.1 hh with e | e
          · exact hu e
          · exact hl e
    · rw [hfind v, if_neg (by rw [hfv]; exact hvw), hfv]
    · intro w' hw'
      have : s.find w' = w' := hroot w' (List.mem_cons_of_mem _ hw')
      rw [hfind w', this, if_neg (fun e : w' = w => hwl (e ▸ hw'))]

/-- The invariant of the merge loop after the roots `done` have been processed. `sub` is the answer of Nuutila, `G` the new
graph. -/
structure IM (G : Digraph n) (st1 : State n) (sub : SubResult n) (done : List (Fin n)) (s : State n) : Prop where
  find_done : ∀ v, v ∈ done → ∀ u, st1.find u ∈ sub.comp v → s.find u = v
  find_rest : ∀ u, (∀ v, v ∈ done → st1.find u ∉ sub.comp v) → s.find u = st1.find u
  dom : ∀ r, r ∈ s.dom ↔ r ∈ st1.dom ∧ ∀ v, v ∈ done → r ∈ sub.comp v → r = v
  scc_done : ∀ v, v ∈ done → ∀ u, u ∈ s.scc v ↔ st1.find u ∈ sub.comp v
  scc_rest : ∀ r, r ∉ done → s.scc r = st1.scc r
  reach_done : ∀ v, v ∈ done → ∀ t, t ∈ s.reach v ↔ ∃ u, st1.find u ∈ sub.comp v ∧ G.Reaches u t
  reach_rest : ∀ r, r ∉ done → s.reach r = st1.reach r

theorem IM.init (G : Digraph n) (st1 : State n) (sub : SubResult n) : IM G st1 sub [] st1 where
  find_done := fun v hv => by simp at hv
  find_rest := fun u _ => rfl
  dom := fun r => by simp
  scc_done := fun v hv => by simp at hv
  scc_rest := fun r _ => rfl
  reach_done := fun v hv => by simp at hv
  reach_rest := fun r _ => rfl

end

end SccReach
