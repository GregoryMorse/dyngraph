module

public import SccReach.Spec.Offline

/-! The halves family (R35; COR-19). On `n = 2h + 2` vertices, `h` vertices `a` with an edge to a hub `p`, and `h` vertices `b`
with an edge from a hub `q`. Inserting the edge `(p, q)` creates exactly `(n/2)^2 = (h+1)^2` new reachable pairs
`(A + p) x (B + q)`, and deleting it destroys exactly as many. Every valid state answers the queries correctly
(`Inv.query_correct`), so any valid structure must change the answer of exactly `(n/2)^2` queries in one update:
Theta(n^2) work for any structure that stores the answers (set unions in the paper). -/

namespace SccReach

public section

open Classical

namespace Complexity

namespace Halves

theorem finRange_val (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.finRange]

theorem count_range (lo hi : Nat) :
    ∀ n, ((List.range n).filter fun x => decide (lo ≤ x ∧ x < hi)).length = min n hi - min n lo := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : lo ≤ n ∧ n < hi
    · simp [h]; omega
    · simp [h]; omega

theorem card_interval (n lo hi : Nat) :
    (VSet.ofPred fun v : Fin n => lo ≤ v.val ∧ v.val < hi).card = min n hi - min n lo := by
  unfold VSet.card VSet.cnt
  have e : (List.finRange n).filter (fun v => decide (v ∈ (VSet.ofPred fun v : Fin n => lo ≤ v.val ∧ v.val < hi))) =
      (List.finRange n).filter (fun v => decide (lo ≤ v.val ∧ v.val < hi)) :=
    List.filter_congr fun v _ => (decide_eq_decide).2 Iff.rfl
  rw [e, ← count_range lo hi n, ← finRange_val n, List.filter_map, List.length_map]
  rfl

theorem sum_ite_mul {α : Type} (l : List α) (c : α → Prop) (K : Nat) :
    (l.map fun u => if c u then K else 0).sum = K * (l.map fun u => if c u then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : c a
    · simp [h, Nat.mul_add]
    · simp [h]

theorem card_empty'' {n : Nat} : (∅ : VSet n).card = 0 := by
  have : (List.finRange n).filter (fun v => decide (v ∈ (∅ : VSet n))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro a _ h
    exact VSet.mem_empty.1 (of_decide_eq_true h)
  unfold VSet.card VSet.cnt
  rw [this]
  rfl

/-- Number of pairs `(u, w)` satisfying `P`, counted row by row. -/
@[expose] noncomputable def pairs (n : Nat) (P : Fin n → Fin n → Prop) : Nat :=
  ((List.finRange n).map fun u => (VSet.ofPred (P u)).card).sum

theorem pairs_product (n : Nat) (S T : VSet n) : pairs n (fun u w => u ∈ S ∧ w ∈ T) = S.card * T.card := by
  unfold pairs
  have inner : ∀ u : Fin n, (VSet.ofPred fun w => u ∈ S ∧ w ∈ T).card = if u ∈ S then T.card else 0 := by
    intro u
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      have : (VSet.ofPred fun w => u ∈ S ∧ w ∈ T) = T := VSet.ext fun w => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
      rw [this]
    · rw [if_neg hu]
      have : (VSet.ofPred fun w => u ∈ S ∧ w ∈ T) = ∅ := VSet.ext fun w => ⟨fun h => absurd h.1 hu, fun h => h.elim⟩
      rw [this, card_empty'']
  rw [List.map_congr_left (fun u _ => inner u), sum_ite_mul, Digraph.card_eq_sum S, Nat.mul_comm]

/-- The family: `0` is the hub `p` with sources `1..h`; `h + 1` is the hub `q` with targets `h + 2 .. 2h + 1`. -/
@[expose] def edge (h u w : Nat) : Prop := (1 ≤ u ∧ u ≤ h ∧ w = 0) ∨ (u = h + 1 ∧ h + 2 ≤ w)

@[expose] def graph (h : Nat) : Digraph (2 * h + 2) := fun u => VSet.ofPred fun w => edge h u.val w.val

theorem reaches_edge {h : Nat} {u w : Fin (2 * h + 2)} (p : (graph h).Reaches u w) : edge h u.val w.val := by
  induction p with
  | edge e => exact e
  | tail _ e ih =>
    have e' : edge h _ _ := e
    unfold edge at ih e'
    omega

/-- The inserted edge `(p, q)`. -/
@[expose] def pv (h : Nat) : Fin (2 * h + 2) := ⟨0, by omega⟩
@[expose] def qv (h : Nat) : Fin (2 * h + 2) := ⟨h + 1, by omega⟩

theorem pv_val (h : Nat) : (pv h).val = 0 := rfl
theorem qv_val (h : Nat) : (qv h).val = h + 1 := rfl

theorem new_pair_iff (h : Nat) (u w : Fin (2 * h + 2)) :
    (((graph h).insertEdge (pv h) (qv h)).Reaches u w ∧ ¬ (graph h).Reaches u w) ↔ (u.val < h + 1 ∧ h + 1 ≤ w.val) := by
  have hr : ∀ a b : Fin (2 * h + 2), (graph h).Reaches a b ↔ edge h a.val b.val :=
    fun a b => ⟨reaches_edge, fun e => Digraph.Reaches.edge e⟩
  rw [Digraph.reaches_insertEdge_iff, hr]
  have hu : (graph h).ReachesRefl u (pv h) ↔ u.val < h + 1 := by
    constructor
    · rintro (e | e)
      · have := congrArg Fin.val e; rw [pv_val] at this; omega
      · have := (hr _ _).1 e; unfold edge at this; rw [pv_val] at this; omega
    · intro hlt
      by_cases h0 : u.val = 0
      · exact Or.inl (Fin.ext (by rw [pv_val]; exact h0))
      · exact Or.inr ((hr _ _).2 (by unfold edge; rw [pv_val]; omega))
  have hw : (graph h).ReachesRefl (qv h) w ↔ h + 1 ≤ w.val := by
    constructor
    · rintro (e | e)
      · have := congrArg Fin.val e; rw [qv_val] at this; omega
      · have := (hr _ _).1 e; unfold edge at this; rw [qv_val] at this; omega
    · intro hle
      by_cases h1 : w.val = h + 1
      · exact Or.inl (Fin.ext (by rw [qv_val]; exact h1.symm))
      · exact Or.inr ((hr _ _).2 (by unfold edge; rw [qv_val]; omega))
  rw [hu, hw]
  constructor
  · rintro ⟨hh | hh, hn⟩
    · exact absurd hh hn
    · exact hh
  · intro ⟨h1, h2⟩
    refine ⟨Or.inr ⟨h1, h2⟩, ?_⟩
    intro hh
    unfold edge at hh
    omega

/-- **COR-19 (insertion).** Any two valid states, before and after the insertion of `(p, q)`, differ in the answer of exactly
`(h+1)^2 = (n/2)^2` queries (all of them turn from `false` to `true`). -/
theorem insertion_flips (h : Nat) {st st' : State (2 * h + 2)} (hI : Inv (graph h) st)
    (hI' : Inv ((graph h).insertEdge (pv h) (qv h)) st') :
    pairs (2 * h + 2) (fun u w => st'.query u w ∧ ¬ st.query u w) = (h + 1) * (h + 1) := by
  have e : (fun u w => st'.query u w ∧ ¬ st.query u w) =
      fun u w : Fin (2 * h + 2) => u ∈ (VSet.ofPred fun v : Fin (2 * h + 2) => 0 ≤ v.val ∧ v.val < h + 1) ∧
        w ∈ (VSet.ofPred fun v : Fin (2 * h + 2) => h + 1 ≤ v.val ∧ v.val < 2 * h + 2) := by
    funext u w
    apply propext
    rw [hI'.query_correct, hI.query_correct, new_pair_iff]
    show _ ↔ (0 ≤ u.val ∧ u.val < h + 1) ∧ (h + 1 ≤ w.val ∧ w.val < 2 * h + 2)
    have := u.isLt
    have := w.isLt
    omega
  rw [e, pairs_product, card_interval, card_interval]
  have a1 : min (2 * h + 2) (h + 1) = h + 1 := by omega
  have a2 : min (2 * h + 2) 0 = 0 := by omega
  have a3 : min (2 * h + 2) (2 * h + 2) = 2 * h + 2 := by omega
  rw [a1, a2, a3]
  congr 1 <;> omega

/-- **COR-19 (deletion).** Deleting `(p, q)` again turns exactly `(h+1)^2` answers from `true` to `false`. -/
theorem deletion_flips (h : Nat) {st st' : State (2 * h + 2)} (hI : Inv (graph h) st)
    (hI' : Inv ((graph h).insertEdge (pv h) (qv h)) st') :
    pairs (2 * h + 2) (fun u w => st.query u w ∧ ¬ st'.query u w) = 0 ∧
    pairs (2 * h + 2) (fun u w => st'.query u w ∧ ¬ st.query u w) = (h + 1) * (h + 1) := by
  refine ⟨?_, insertion_flips h hI hI'⟩
  unfold pairs
  have row : ∀ u ∈ List.finRange (2 * h + 2),
      (VSet.ofPred fun w => st.query u w ∧ ¬ st'.query u w).card = 0 := by
    intro u _
    have : (VSet.ofPred fun w => st.query u w ∧ ¬ st'.query u w) = ∅ := by
      apply VSet.ext
      intro w
      constructor
      · intro hh
        apply False.elim
        have h1 : st.query u w → st'.query u w := by
          rw [hI.query_correct, hI'.query_correct]
          exact fun p => p.mono (fun a b e => (Digraph.edge_insertEdge _ _ _ a b).2 (Or.inl e))
        exact hh.2 (h1 hh.1)
      · intro hh; exact hh.elim
    rw [this, card_empty'']
  rw [List.map_congr_left row, Digraph.sum_const, Nat.mul_zero]

end Halves

end Complexity

end

end SccReach
