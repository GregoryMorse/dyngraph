module

public import SccReach.Update.Dfs

/-! The DFS over predecessor components meets the selection rule (R18b, ALG-14, COR-4). -/

namespace SccReach

public section

open Classical

theorem tg_head {α : Type} {R : α → α → Prop} {a b c : α} (h : R a b) (t : Relation.TransGen R b c) :
    Relation.TransGen R a c := by
  induction t with
  | single e => exact Relation.TransGen.tail (Relation.TransGen.single h) e
  | tail _ e ih => exact Relation.TransGen.tail ih e

namespace State

variable {n : Nat}

/-- `y` is a predecessor component of the root `x`: an edge leads from the component of `y` into the component of `x`. -/
@[expose] def PredComp (G : Digraph n) (st : State n) (y x : Fin n) : Prop :=
  y ≠ x ∧ y ∈ st.dom ∧ ∃ w z, st.find w = x ∧ G.Edge z w ∧ st.find z = y

/-- The predecessor-component adjacency lists of the roots. -/
@[expose] noncomputable def predAdj (G : Digraph n) (st : State n) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun y => decide (PredComp G st y x)

theorem mem_predAdj (G : Digraph n) (st : State n) (x y : Fin n) : y ∈ predAdj G st x ↔ PredComp G st y x := by
  unfold predAdj
  simp [List.mem_filter]

end State

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

theorem predComp_reaches (h : Inv G st) {y x : Fin n} (hy : State.PredComp G st y x) (hx : x ∈ st.dom) :
    G.Reaches y x ∧ ¬ G.SameSCC y x := by
  obtain ⟨hne, hyd, w, z, hw, e, hz⟩ := hy
  have sw : G.SameSCC w x := by
    have := (h.find_same w x).1 (by rw [hw, (h.dom_iff x).1 hx])
    exact this
  have sz : G.SameSCC z y := by
    have := (h.find_same z y).1 (by rw [hz, (h.dom_iff y).1 hyd])
    exact this
  refine ⟨?_, fun hs => hne ?_⟩
  · rw [Digraph.sameSCC_iff_mutualRefl] at sw sz
    exact (sz.2.tail e).trans_refl sw.1
  · exact h.root_eq_of_sameSCC hyd hx hs

/-- The predecessor-component relation is acyclic. -/
theorem predComp_acyclic (h : Inv G st) (x : Fin n) :
    ¬ Relation.TransGen (fun u v => v ∈ State.predAdj G st u) x x := by
  intro t
  -- reverse the chain
  have rev : ∀ a b, Relation.TransGen (fun u v => v ∈ State.predAdj G st u) a b →
      Relation.TransGen (fun u v => u ∈ State.predAdj G st v) b a := by
    intro a b t
    induction t with
    | single e => exact Relation.TransGen.single e
    | tail _ e ih => exact tg_head e ih
  have key : ∀ a b, (b ∈ State.predAdj G st a) → a ∈ st.dom → G.Reaches b a ∧ ¬ G.SameSCC b a := fun a b e ha =>
    h.predComp_reaches ((State.mem_predAdj G st a b).1 e) ha
  have hdom : ∀ a b, b ∈ State.predAdj G st a → a ∈ st.dom := by
    intro a b e
    obtain ⟨_, _, w, _, hw, _, _⟩ := (State.mem_predAdj G st a b).1 e
    rw [← hw]; exact h.find_mem_dom w
  have := Digraph.transGen_reaches_not_back (G := G) (R := fun a b => a ∈ State.predAdj G st b)
    (fun a b e => key b a e (hdom b a e)) (rev x x t)
  exact this.2 (Digraph.sameSCC_refl G x)

/-- A strict successor root is reachable backwards along predecessor components (links `SR` with the DFS). -/
theorem Sr_transGen (h : Inv G st) {a b : Fin n} (ha : a ∈ st.dom) (hb : b ∈ st.dom) (hs : st.Sr a b) :
    Relation.TransGen (fun u v => v ∈ State.predAdj G st u) b a := by
  have p := h.Sr_reaches ha hs
  have fa := (h.dom_iff a).1 ha
  -- every vertex reached from `a` lies in the component of `a` or has `a` as an ancestor component
  have key : ∀ w, G.Reaches a w →
      st.find w = a ∨ Relation.TransGen (fun u v => v ∈ State.predAdj G st u) (st.find w) a := by
    intro w pw
    induction pw with
    | @edge w e =>
      by_cases hw : st.find w = a
      · exact Or.inl hw
      · refine Or.inr (Relation.TransGen.single ?_)
        rw [State.mem_predAdj]
        exact ⟨fun h' => hw h'.symm, ha, w, a, rfl, e, fa⟩
    | @tail m w pm e ih =>
      by_cases hw : st.find w = st.find m
      · rw [hw]; exact ih
      · have em : st.find m ∈ st.dom := h.find_mem_dom m
        have pc : st.find m ∈ State.predAdj G st (st.find w) := by
          rw [State.mem_predAdj]
          exact ⟨fun h' => hw h'.symm, em, w, m, rfl, e, rfl⟩
        rcases ih with h1 | h1
        · rw [h1] at pc; exact Or.inr (Relation.TransGen.single pc)
        · exact Or.inr (tg_head pc h1)
  rcases key b p with h1 | h1
  · exact absurd (((h.dom_iff b).1 hb).symm.trans h1) hs.2
  · rwa [(h.dom_iff b).1 hb] at h1

theorem dfs_mem_dom (h : Inv G st) {s0 : Fin n} (hs0 : s0 ∈ st.dom) {x : Fin n}
    (hx : x ∈ (Dfs.run (State.predAdj G st) s0).order) : x ∈ st.dom := by
  obtain ⟨_, _, iff, _⟩ := Dfs.dfs_reverse_postorder (State.predAdj G st) h.predComp_acyclic s0
  rcases (iff x).1 hx with rfl | t
  · exact hs0
  · induction t with
    | single e => exact ((State.mem_predAdj G st _ _).1 e).2.1
    | tail _ e _ => exact ((State.mem_predAdj G st _ _).1 e).2.1

/-- COR-4 / ALG-14: following the reverse postorder of a DFS over predecessor components from the seed meets the
selection rule at every step: no component still to be processed is a successor of the one being processed. -/
theorem dfs_meets_selection_rule (h : Inv G st) {s0 : Fin n} (hs0 : s0 ∈ st.dom) {l1 : List (Fin n)} {v : Fin n}
    {l2 : List (Fin n)} (hL : (Dfs.run (State.predAdj G st) s0).order = l1 ++ v :: l2) :
    ∀ q, q ∈ l2 → ¬ st.Sr v q := by
  intro q hq hs
  have hvdom : v ∈ st.dom := h.dfs_mem_dom hs0 (by rw [hL]; simp)
  have hqdom : q ∈ st.dom := h.dfs_mem_dom hs0 (by rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  exact Dfs.dfs_order_rule (State.predAdj G st) h.predComp_acyclic s0 hL q hq (h.Sr_transGen hvdom hqdom hs)

end Inv

end

end SccReach
