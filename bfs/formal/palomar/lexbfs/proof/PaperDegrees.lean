module
public import CircularRawUpdate

@[expose] public section

/-! Paper dependencies: LEX:thm:complexity and LEX:lem:events.
An edited arc has its tail in the retained prefix. Therefore the old outgoing
degree term on the remaining vertices is paid for by the new successor lists.
No total-time, expectation, or scan-multiplicity hypothesis is used here. -/
namespace DynamicLexBFS.PaperDegrees
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

theorem old_degree_le_successors (ins : Bool) (E : α → α → Bool)
    (pivot y v : α) (V : List α) (succ : α → List α)
    (hn : V.Nodup) (hv : v ≠ pivot)
    (hsucc : ∀ u w, w ∈ succ u ↔ Dynamic.update ins E pivot y u w = true) :
    Size.degree E V v ≤ (succ v).length := by
  have hf : (V.filter (E v)).Nodup := hn.filter (E v)
  apply hf.length_le_of_subset
  intro w hw
  apply (hsucc v w).mpr
  rw [Dynamic.unchanged_tail ins E pivot y v hv]
  exact (List.mem_filter.mp hw).2

theorem old_weight_le_successor_mass (ins : Bool) (E : α → α → Bool)
    (pivot y : α) (V xs : List α) (succ : α → List α)
    (hn : V.Nodup) (hx : ∀ v ∈ xs, v ≠ pivot)
    (hsucc : ∀ u w, w ∈ succ u ↔ Dynamic.update ins E pivot y u w = true) :
    Size.weight (Size.degree E V) xs ≤ mass (fun v => (succ v).length) xs := by
  induction xs with
  | nil => simp [Size.weight, mass]
  | cons v vs ih =>
    have hv := old_degree_le_successors ins E pivot y v V succ hn (hx v (by simp)) hsucc
    have ht := ih (by intro w hw; exact hx w (by simp [hw]))
    simp only [Size.weight, List.map_cons, List.sum_cons, mass] at *
    omega

theorem remaining_weight_le_successor_mass (ins : Bool) (E : α → α → Bool)
    (pivot y : α) (V pre : List α) (succ : α → List α)
    (hn : V.Nodup)
    (hsucc : ∀ u w, w ∈ succ u ↔ Dynamic.update ins E pivot y u w = true) :
    Size.weight (Size.degree E V) (remaining V (pre ++ [pivot])) ≤
      mass (fun v => (succ v).length) (remaining V (pre ++ [pivot])) := by
  apply old_weight_le_successor_mass ins E pivot y V _ succ hn _ hsucc
  intro v hv he
  have hnot := ((mem_remaining V (pre ++ [pivot]) v).mp hv).2
  exact hnot (by simp [he])

theorem remaining_positive (pivot y : α) (V pre : List α)
    (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) :
    0 < (remaining V (pre ++ [pivot])).length := by
  have hm := (mem_remaining V (pre ++ [pivot]) y).mpr ⟨hy,hkeep⟩
  cases he : remaining V (pre ++ [pivot]) with
  | nil => simp [he] at hm
  | cons v vs => simp

end DynamicLexBFS.PaperDegrees
