module

public import SccReach.Complexity.IncBatchCost1

/-! X19, cost, part 2: the graph given to Nuutila by the repaired `do_inc_batch_reach_scc` has no more edges than the graph.

`incGin_edgeCount_le`: the condensation graph `incGin G s` (the dictionary `{z: {find(w) for v in sccs[z] for w in succ[v]}}`)
has at most `m` edges. A set covered by the image of a list is no larger than the list (`card_le_of_cover`); the pairs `(a, b)`
with `find a = z` and `a -> b` an edge cover the successors of `z`; and the lists for the different `z` partition the edges. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

namespace Complexity

theorem cnt_sdiff_single_le (A : VSet n) (c : Fin n) :
    ∀ (L : List (Fin n)), L.Nodup → VSet.cnt A L ≤ VSet.cnt (A \ {c}) L + (if c ∈ L then 1 else 0)
  | [], _ => by simp [VSet.cnt]
  | a :: L, hnd => by
    have h := List.nodup_cons.1 hnd
    have ih := cnt_sdiff_single_le A c L h.2
    rw [VSet.cnt_cons, VSet.cnt_cons]
    by_cases hac : a = c
    · subst hac
      have hnl : a ∉ L := h.1
      have h2 : a ∉ A \ {a} := fun hh => (VSet.mem_sdiff.1 hh).2 rfl
      have e1 : (if a ∈ A \ {a} then 1 else 0) = 0 := if_neg h2
      have e2 : (if a ∈ a :: L then 1 else 0) = 1 := if_pos List.mem_cons_self
      rw [e1, e2]
      rw [if_neg hnl] at ih
      by_cases ha : a ∈ A
      · rw [if_pos ha]; omega
      · rw [if_neg ha]; omega
    · have h3 : (a ∈ A \ {c}) ↔ a ∈ A := by
        rw [VSet.mem_sdiff, VSet.mem_singleton]; simp [hac]
      have h4 : (c ∈ a :: L) ↔ c ∈ L := by
        simp [List.mem_cons, Ne.symm hac]
      have e5 : (if a ∈ A \ {c} then 1 else 0) = (if a ∈ A then 1 else 0) := by
        by_cases ha : a ∈ A <;> simp [ha, h3]
      have e6 : (if c ∈ a :: L then 1 else 0) = (if c ∈ L then 1 else 0) := by
        by_cases hc : c ∈ L <;> simp [hc, h4]
      rw [e5, e6]
      omega

theorem card_sdiff_single_le (A : VSet n) (c : Fin n) : A.card ≤ (A \ {c}).card + 1 := by
  have := cnt_sdiff_single_le A c (List.finRange n) (List.nodup_finRange n)
  unfold VSet.card
  have h2 : (if c ∈ List.finRange n then 1 else 0) = 1 := by simp
  omega

/-- A set covered by the image of a list is no larger than the list. -/
theorem card_le_of_cover {α : Type} (f : α → Fin n) :
    ∀ (l : List α) (A : VSet n), (∀ t, t ∈ A → ∃ x, x ∈ l ∧ f x = t) → A.card ≤ l.length
  | [], A, h => by
    unfold VSet.card VSet.cnt
    have : (List.finRange n).filter (fun v => decide (v ∈ A)) = [] := by
      apply List.filter_eq_nil_iff.2
      intro v _
      simp only [decide_eq_true_eq]
      intro hv
      obtain ⟨x, hx, _⟩ := h v hv
      simp at hx
    rw [this]
    simp
  | x :: l, A, h => by
    have ih := card_le_of_cover f l (A \ {f x}) (fun t ht => by
      obtain ⟨hA, hne⟩ := VSet.mem_sdiff.1 ht
      obtain ⟨y, hy, hyt⟩ := h t hA
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd (VSet.mem_singleton.2 hyt.symm) hne
      · exact ⟨y, hy, hyt⟩)
    have := card_sdiff_single_le A (f x)
    simp only [List.length_cons]
    omega

theorem sum_filter_length {α : Type} (g : α → Fin n) :
    ∀ (L : List α), ((List.finRange n).map fun z => (L.filter fun e => decide (g e = z)).length).sum = L.length
  | [] => by simp [Digraph.sum_const]
  | e :: L => by
    have ih := sum_filter_length g L
    have h1 : ∀ z : Fin n, ((e :: L).filter fun e' => decide (g e' = z)).length =
        (L.filter fun e' => decide (g e' = z)).length + (if g e = z then 1 else 0) := by
      intro z
      by_cases h : g e = z <;> simp [List.filter_cons, h]
    rw [List.map_congr_left (fun z _ => h1 z), Digraph.sum_add (fun z => (L.filter fun e' => decide (g e' = z)).length)
      (fun z => if g e = z then 1 else 0), ih, Digraph.sum_ind_eq (g e) (List.finRange n) (List.nodup_finRange n)
      (List.mem_finRange _)]
    simp

/-- All edges of `G` as a list of pairs. -/
@[expose] noncomputable def edgeList (G : Digraph n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => ((List.finRange n).filter fun b => decide (G.Edge a b)).map fun b => (a, b)

theorem edgeList_length (G : Digraph n) : (edgeList G).length = G.edgeCount := by
  unfold edgeList Digraph.edgeCount
  rw [List.length_flatMap]
  simp only [List.length_map]
  congr 1

theorem mem_edgeList (G : Digraph n) (a b : Fin n) : (a, b) ∈ edgeList G ↔ G.Edge a b := by
  unfold edgeList
  simp [List.mem_flatMap, List.mem_filter, List.mem_map]

end Complexity

/-- **The condensation graph handed to Nuutila has at most `m` edges.** -/
theorem incGin_edgeCount_le (G : Digraph n) (s : State n) : (incGin G s).edgeCount ≤ G.edgeCount := by
  have hz : ∀ z : Fin n, (incGin G s z).card ≤ ((Complexity.edgeList G).filter fun e => decide (s.find e.1 = z)).length := by
    intro z
    apply Complexity.card_le_of_cover (fun e : Fin n × Fin n => s.find e.2)
    intro t ht
    obtain ⟨a, b, ha, e, hb⟩ := (incGin_edge G s z t).1 ht
    refine ⟨(a, b), ?_, hb⟩
    rw [List.mem_filter]
    exact ⟨(Complexity.mem_edgeList G a b).2 e, by simpa using ha⟩
  have h2 := Complexity.sum_filter_length (n := n) (fun e : Fin n × Fin n => s.find e.1) (Complexity.edgeList G)
  have h3 := Complexity.edgeList_length G
  have h4 : ((List.finRange n).map fun z => (incGin G s z).card).sum ≤
      ((List.finRange n).map fun z => ((Complexity.edgeList G).filter fun e => decide (s.find e.1 = z)).length).sum :=
    Digraph.sum_le _ _ _ (fun z _ => hz z)
  unfold Digraph.edgeCount at *
  omega

end

end SccReach
