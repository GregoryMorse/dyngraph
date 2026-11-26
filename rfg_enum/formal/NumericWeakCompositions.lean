module
public import ColorPopulationRealizer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The production weak-composition generator, including its arity-one
shortcut. The argument order is arity then total. -/
def numericWeakCompositions : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | 1, total => [[total]]
  | arity + 2, total => (List.range (total + 1)).flatMap (fun first =>
      (numericWeakCompositions (arity + 1) (total - first)).map (fun rest => first :: rest))

theorem numeric_weak_compositions_zero (total : Nat) :
    numericWeakCompositions 0 total = if total = 0 then [[]] else [] := rfl

theorem numeric_weak_compositions_one (total : Nat) :
    numericWeakCompositions 1 total = [[total]] := rfl

/-- Completeness and soundness, without a realizability oracle. -/
theorem numeric_weak_compositions_mem (arity total : Nat) (row : List Nat) :
    row ∈ numericWeakCompositions arity total ↔ row.length = arity ∧ row.sum = total := by
  induction arity generalizing total row with
  | zero =>
    cases row with
    | nil => simp [numericWeakCompositions, eq_comm]
    | cons first rest => simp [numericWeakCompositions]
  | succ arity ih =>
    cases arity with
    | zero =>
      cases row with
      | nil => simp [numericWeakCompositions]
      | cons first rest =>
        cases rest with
        | nil => simp [numericWeakCompositions, eq_comm]
        | cons second tail => simp [numericWeakCompositions]
    | succ arity =>
      cases row with
      | nil => simp [numericWeakCompositions]
      | cons first rest =>
        constructor
        · intro member
          obtain ⟨head, bounded, tailMember⟩ := List.mem_flatMap.mp member
          obtain ⟨tail, included, same⟩ := List.mem_map.mp tailMember
          obtain ⟨headEq, tailEq⟩ := List.cons.inj same
          subst head
          subst tail
          have tailFacts := (ih (total - first) rest).mp included
          have firstBound : first < total + 1 := List.mem_range.mp bounded
          constructor
          · simp only [List.length_cons]
            omega
          · simp only [List.sum_cons]
            omega
        · intro facts
          have firstBound : first < total + 1 := by
            simp only [List.sum_cons] at facts
            omega
          have tailLength : rest.length = arity + 1 := by
            simp only [List.length_cons] at facts
            omega
          have tailSum : rest.sum = total - first := by
            simp only [List.sum_cons] at facts
            omega
          apply List.mem_flatMap.mpr
          refine ⟨first, List.mem_range.mpr firstBound, ?_⟩
          exact List.mem_map.mpr ⟨rest, (ih (total - first) rest).mpr ⟨tailLength, tailSum⟩, rfl⟩

/-- Each valid row appears exactly once, so composition iteration does
not silently multiply transition weights by duplicate enumerations. -/
theorem numeric_weak_compositions_nodup (arity total : Nat) :
    (numericWeakCompositions arity total).Nodup := by
  induction arity generalizing total with
  | zero =>
    by_cases zero : total = 0 <;> simp [numericWeakCompositions, zero]
  | succ arity ih =>
    cases arity with
    | zero => simp [numericWeakCompositions]
    | succ arity =>
      unfold numericWeakCompositions
      apply List.pairwise_flatMap.mpr
      constructor
      · intro first _
        exact List.Pairwise.map (fun rest => first :: rest)
          (fun left right different same => different (List.cons.inj same).2) (ih (total - first))
      · refine List.Pairwise.imp ?_ (List.nodup_range)
        intro first second different left leftMember right rightMember same
        obtain ⟨leftTail, _, leftShape⟩ := List.mem_map.mp leftMember
        obtain ⟨rightTail, _, rightShape⟩ := List.mem_map.mp rightMember
        rw [← leftShape, ← rightShape] at same
        exact different (List.cons.inj same).1

theorem numeric_weak_compositions_zero_total (arity : Nat) (row : List Nat)
    (member : row ∈ numericWeakCompositions arity 0) :
    row.length = arity ∧ row.sum = 0 :=
  (numeric_weak_compositions_mem arity 0 row).mp member

end ReducibleFlow.Formal

