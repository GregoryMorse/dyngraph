module

public import SccReach.Update.Insert

/-! Graph theory of edge deletion (R17): everything Algorithm 2 relies on, independent of the algorithm.
Throughout `G' = G.deleteEdge a b` with `(a, b)` an edge of `G`. -/

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- Edge inclusion. -/
@[expose] def Le (H G : Digraph n) : Prop := ∀ x y, H.Edge x y → G.Edge x y

theorem le_deleteEdge (G : Digraph n) (a b : Fin n) : (G.deleteEdge a b).Le G :=
  fun x y e => ((edge_deleteEdge G a b x y).1 e).1

/-- A path between distinct vertices never needs a self-loop (ALG-7 for removal). -/
theorem reaches_delete_loop_of_ne (G : Digraph n) (a : Fin n) {u v : Fin n} (huv : u ≠ v)
    (p : G.Reaches u v) : (G.deleteEdge a a).Reaches u v := by
  rcases reaches_deleteEdge_cases G a a p with q | ⟨q1, q2⟩
  · exact q
  · rcases q1 with rfl | q1
    · rcases q2 with rfl | q2
      · exact absurd rfl huv
      · exact q2
    · exact q1.trans_refl q2

/-- Self-loop deletion: the only pair that can be lost is `(a, a)` (and only when `a` lies on no other cycle). -/
theorem reaches_delete_loop (G : Digraph n) (a u v : Fin n) :
    (G.deleteEdge a a).Reaches u v ↔
      G.Reaches u v ∧ (u = a → v = a → (G.deleteEdge a a).Reaches a a) := by
  constructor
  · intro p
    refine ⟨reaches_deleteEdge_mono G a a p, ?_⟩
    rintro rfl rfl
    exact p
  · rintro ⟨p, h⟩
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = a
      · subst hu; exact h rfl rfl
      · -- a cycle through u that is not the loop at a
        rcases reaches_deleteEdge_cases G a a p with q | ⟨q1, q2⟩
        · exact q
        · rcases q1 with rfl | q1
          · exact absurd rfl hu
          · exact q1.trans_refl q2
    · exact reaches_delete_loop_of_ne G a huv p

/-- Deleting a self-loop leaves the SCC partition unchanged. -/
theorem sameSCC_delete_loop (G : Digraph n) (a u v : Fin n) :
    (G.deleteEdge a a).SameSCC u v ↔ G.SameSCC u v := by
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨reaches_deleteEdge_mono G a a p, reaches_deleteEdge_mono G a a q⟩
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨reaches_delete_loop_of_ne G a huv p, reaches_delete_loop_of_ne G a (Ne.symm huv) q⟩

/-- After deleting the loop at `a`, `a` still lies on a cycle iff its SCC has another vertex. -/
theorem reaches_self_delete_loop_iff (G : Digraph n) (a : Fin n) :
    (G.deleteEdge a a).Reaches a a ↔ ∃ w, w ≠ a ∧ w ∈ G.sccOf a := by
  have := nontrivial_iff (G.deleteEdge a a) a
  unfold Nontrivial at this
  rw [this]
  constructor
  · rintro (⟨w, hw, hmem⟩ | e)
    · exact ⟨w, hw, (sameSCC_delete_loop G a a w).1 hmem⟩
    · exact absurd ⟨rfl, rfl⟩ ((edge_deleteEdge G a a a a).1 e).2
  · rintro ⟨w, hw, hmem⟩
    exact Or.inl ⟨w, hw, (sameSCC_delete_loop G a a w).2 hmem⟩

/-- ALG-5 / COR-11: if `a` still reaches `b` after the deletion, nothing changes at all. -/
theorem reaches_delete_of_reaches (G : Digraph n) {a b : Fin n} (h : G.Edge a b)
    (hab : (G.deleteEdge a b).Reaches a b) (u v : Fin n) :
    (G.deleteEdge a b).Reaches u v ↔ G.Reaches u v := by
  constructor
  · exact reaches_deleteEdge_mono G a b
  · intro p
    rcases reaches_deleteEdge_cases G a b p with q | ⟨q1, q2⟩
    · exact q
    · exact (q1.trans_reaches hab).trans_refl q2

/-- The converse direction for the partition: if `a` no longer reaches `b`, they are in different SCCs. -/
theorem not_sameSCC_of_not_reaches {G : Digraph n} {a b : Fin n} (hab : a ≠ b) (h : ¬ G.Reaches a b) :
    ¬ G.SameSCC a b := by
  rintro (rfl | ⟨p, _⟩)
  · exact hab rfl
  · exact h p

/-- Lost-set lemma: a pair lost by the deletion is split at the deleted edge (so the lost target lies in `R = reach(b) ∪ {b}`
and the source is an ancestor of `a`). -/
theorem lost_pair (G : Digraph n) {a b : Fin n} (h : G.Edge a b) {u t : Fin n} (p : G.Reaches u t)
    (hl : ¬ (G.deleteEdge a b).Reaches u t) :
    (G.deleteEdge a b).ReachesRefl u a ∧ (G.deleteEdge a b).ReachesRefl b t := by
  rcases reaches_deleteEdge_cases G a b p with q | q
  · exact absurd q hl
  · exact q

/-- Convex sets: everything on a path between two members is a member. SCCs are convex. -/
@[expose] def Convex (G : Digraph n) (S : VSet n) : Prop :=
  ∀ s, s ∈ S → ∀ t, t ∈ S → ∀ w, G.ReachesRefl s w → G.ReachesRefl w t → w ∈ S

theorem convex_sccOf (G : Digraph n) (v : Fin n) : G.Convex (G.sccOf v) := by
  intro s hs t ht w h1 h2
  have hs' : G.SameSCC v s := hs
  have ht' : G.SameSCC v t := ht
  have hst : G.SameSCC s t := sameSCC_trans (sameSCC_symm hs') ht'
  rw [sameSCC_iff_mutualRefl] at hst hs'
  have h3 : G.ReachesRefl w s := h2.trans hst.2
  show G.SameSCC v w
  rw [sameSCC_iff_mutualRefl]
  exact ⟨hs'.1.trans h1, h3.trans hs'.2⟩

/-- Locality (ALG-12): a path of a subgraph `H` of `G` between members of a convex set stays inside it. -/
theorem reaches_subGraph_of_convex {G H : Digraph n} (hH : H.Le G) {S : VSet n} (hS : G.Convex S) {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) (p : H.Reaches u v) : (H.subGraph S).Reaches u v := by
  have key : ∀ w, H.Reaches u w → H.ReachesRefl w v → w ∈ S ∧ (H.subGraph S).Reaches u w := by
    intro w pw
    induction pw with
    | @edge w e =>
      intro rw
      have hw : w ∈ S := hS u hu v hv w (Or.inr (Reaches.edge (hH _ _ e))) (rw.mono hH)
      exact ⟨hw, Reaches.edge ((edge_subGraph H S u w).2 ⟨e, hu, hw⟩)⟩
    | @tail m w pm e ih =>
      intro rw
      have rm : H.ReachesRefl m v := Or.inr (ReachesRefl.head e rw)
      obtain ⟨hm, sm⟩ := ih rm
      have hw : w ∈ S := hS u hu v hv w (Or.inr ((pm.tail e).mono hH)) (rw.mono hH)
      exact ⟨hw, sm.tail ((edge_subGraph H S m w).2 ⟨e, hm, hw⟩)⟩
  exact (key v p (Digraph.ReachesRefl.refl H v)).2

/-- Successor decomposition of reachability from a component: either the component is on a cycle and `w` lies in it,
or the path leaves the component through an edge `u -> z` with `u` in the component and `z` outside. -/
theorem reaches_succ_decomp (G : Digraph n) (v w : Fin n) :
    G.Reaches v w ↔ (G.Reaches v v ∧ G.SameSCC v w) ∨
      ∃ u z, G.SameSCC v u ∧ ¬ G.SameSCC v z ∧ G.Edge u z ∧ G.ReachesRefl z w := by
  constructor
  · intro p
    by_cases hw : G.SameSCC v w
    · left
      refine ⟨?_, hw⟩
      rcases hw with rfl | ⟨_, q⟩
      · exact p
      · exact p.trans q
    · right
      have key : ∀ w', G.Reaches v w' → ¬ G.SameSCC v w' →
          ∃ u z, G.SameSCC v u ∧ ¬ G.SameSCC v z ∧ G.Edge u z ∧ G.ReachesRefl z w' := by
        intro w' pw
        induction pw with
        | @edge w' e =>
          intro hn
          exact ⟨v, w', sameSCC_refl G v, hn, e, .refl G _⟩
        | @tail m w' pm e ih =>
          intro hn
          by_cases hm : G.SameSCC v m
          · exact ⟨m, w', hm, hn, e, .refl G _⟩
          · obtain ⟨u, z, h1, h2, h3, h4⟩ := ih hm
            exact ⟨u, z, h1, h2, h3, h4.trans (Or.inr (Reaches.edge e))⟩
      exact key w p hw
  · rintro (⟨hv, hw⟩ | ⟨u, z, h1, h2, h3, h4⟩)
    · rcases hw with rfl | ⟨q, _⟩
      · exact hv
      · exact q
    · rw [sameSCC_iff_mutualRefl] at h1
      exact (h1.1.tail h3).trans_refl h4

/-- Case classification of a deletion (ALG-6, cases iii-iv): loop, inside an SCC, between SCCs. -/
theorem delete_cases (G : Digraph n) (a b : Fin n) :
    a = b ∨ (a ≠ b ∧ G.SameSCC a b) ∨ (a ≠ b ∧ ¬ G.SameSCC a b) := by
  by_cases h1 : a = b
  · exact Or.inl h1
  · by_cases h2 : G.SameSCC a b
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem le_subGraph (H : Digraph n) (S : VSet n) : (H.subGraph S).Le H :=
  fun x y e => ((edge_subGraph H S x y).1 e).1

/-- ALG-5: an SCC `S ∋ a, b` stays one SCC after deleting the edge `(a, b)` iff `a` still reaches `b`. -/
theorem scc_intact_iff (G : Digraph n) {a b : Fin n} (h : G.Edge a b) (hab : a ≠ b) (hs : G.SameSCC a b) :
    (∀ u v, (G.deleteEdge a b).SameSCC u v ↔ G.SameSCC u v) ↔ (G.deleteEdge a b).Reaches a b := by
  constructor
  · intro H
    have := (H a b).2 hs
    rcases this with rfl | ⟨p, _⟩
    · exact absurd rfl hab
    · exact p
  · intro hr u v
    constructor
    · exact fun x => x.imp_right fun ⟨p, q⟩ => ⟨reaches_deleteEdge_mono G a b p, reaches_deleteEdge_mono G a b q⟩
    · exact fun x => x.imp_right fun ⟨p, q⟩ =>
        ⟨(reaches_delete_of_reaches G h hr u v).2 p, (reaches_delete_of_reaches G h hr v u).2 q⟩

/-- Inserting an edge inside an SCC leaves the SCC partition unchanged. -/
theorem sameSCC_insert_of_sameSCC (G : Digraph n) {a b : Fin n} (hab : a ≠ b) (h : G.SameSCC a b)
    (u v : Fin n) : (G.insertEdge a b).SameSCC u v ↔ G.SameSCC u v := by
  constructor
  · exact fun x => x.imp_right fun ⟨p, q⟩ =>
      ⟨(reaches_insert_sameSCC G hab h u v).1 p, (reaches_insert_sameSCC G hab h v u).1 q⟩
  · exact fun x => x.imp_right fun ⟨p, q⟩ =>
      ⟨(reaches_insert_sameSCC G hab h u v).2 p, (reaches_insert_sameSCC G hab h v u).2 q⟩

/-- ALG-8: an insertion `(a, b)` changes the SCC partition iff `b` reaches `a` and `a, b` were in different SCCs. -/
theorem insert_changes_scc_iff (G : Digraph n) {a b : Fin n} (hab : a ≠ b) :
    (∃ u v, (G.insertEdge a b).SameSCC u v ∧ ¬ G.SameSCC u v) ↔ (¬ G.SameSCC a b ∧ G.Reaches b a) := by
  constructor
  · rintro ⟨u, v, h1, h2⟩
    by_cases hba : G.Reaches b a
    · refine ⟨fun hs => ?_, hba⟩
      exact h2 ((sameSCC_insert_of_sameSCC G hab hs u v).1 h1)
    · exact absurd ((sameSCC_insert_of_not_reaches G hab hba u v).1 h1) h2
  · rintro ⟨hs, hba⟩
    refine ⟨a, b, ?_, hs⟩
    exact (sameSCC_insert_merge G hba a b).2 (Or.inr ⟨⟨Or.inr hba, .refl G a⟩, ⟨.refl G b, Or.inr hba⟩⟩)

/-- ALG-12: the SCCs of `G'` inside an SCC `S` of `G` are the SCCs of the induced subgraph `subGraph(S)`. -/
theorem sameSCC_subGraph_iff {G H : Digraph n} (hH : H.Le G) (v : Fin n) {u w : Fin n}
    (hu : u ∈ G.sccOf v) (hw : w ∈ G.sccOf v) :
    H.SameSCC u w ↔ (H.subGraph (G.sccOf v)).SameSCC u w := by
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨reaches_subGraph_of_convex hH (convex_sccOf G v) hu hw p,
        reaches_subGraph_of_convex hH (convex_sccOf G v) hw hu q⟩
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p.mono (le_subGraph H _), q.mono (le_subGraph H _)⟩

end Digraph

end

end SccReach
