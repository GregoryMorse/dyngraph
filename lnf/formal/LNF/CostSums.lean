module

public import Init.Data.List.Perm

public section

/-!
Finite natural-weight sums, preserving list multiplicity. Nodup+subset bounds
are used only for genuinely duplicate-free phases. Sublist bounds also apply
to chronological prefixes with repeated keys. No desired cost is assumed.
-/

set_option autoImplicit false
namespace LNF
universe u v
variable {V : Type u} {W : Type v}

@[expose] def vertexWeightSum (weight : V → Nat) (nodes : List V) : Nat := (nodes.map weight).sum

theorem vertexWeightSum_nil (weight : V → Nat) : vertexWeightSum weight [] = 0 := rfl

theorem vertexWeightSum_cons (weight : V → Nat) (node : V) (rest : List V) :
    vertexWeightSum weight (node :: rest) = weight node + vertexWeightSum weight rest := rfl

theorem vertexWeightSum_append (weight : V → Nat) (left right : List V) :
    vertexWeightSum weight (left ++ right) = vertexWeightSum weight left + vertexWeightSum weight right := by
  induction left with
  | nil => simp [vertexWeightSum]
  | cons first rest ih => simp only [List.cons_append, vertexWeightSum_cons, ih, Nat.add_assoc]

theorem vertexWeightSum_zero (nodes : List V) : vertexWeightSum (fun _ => 0) nodes = 0 := by
  induction nodes with
  | nil => rfl
  | cons first rest ih => rw [vertexWeightSum_cons, ih]

theorem vertexWeightSum_add (first second : V → Nat) (nodes : List V) :
    vertexWeightSum (fun node => first node + second node) nodes =
      vertexWeightSum first nodes + vertexWeightSum second nodes := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    simp only [vertexWeightSum_cons, ih]
    omega

theorem vertexWeightSum_mul_right (weight : V → Nat) (factor : Nat) (nodes : List V) :
    vertexWeightSum (fun node => weight node * factor) nodes = vertexWeightSum weight nodes * factor := by
  induction nodes with
  | nil => simp only [vertexWeightSum_nil, Nat.zero_mul]
  | cons node rest ih => rw [vertexWeightSum_cons, vertexWeightSum_cons, ih, Nat.add_mul]

theorem vertexWeightSum_mono (first second : V → Nat) (nodes : List V)
    (bound : ∀ node, node ∈ nodes → first node ≤ second node) :
    vertexWeightSum first nodes ≤ vertexWeightSum second nodes := by
  induction nodes with
  | nil => exact Nat.le_refl _
  | cons node rest ih =>
    rw [vertexWeightSum_cons, vertexWeightSum_cons]
    exact Nat.add_le_add (bound node List.mem_cons_self)
      (ih (fun key member => bound key (List.mem_cons_of_mem node member)))

theorem vertexWeightSum_permutation (weight : V → Nat) {left right : List V}
    (permutation : left.Perm right) : vertexWeightSum weight left = vertexWeightSum weight right :=
  (permutation.map weight).sum_nat

/-- A genuine Nodup phase can charge each registered vertex's weight once. -/
theorem vertexWeightSum_le_of_nodup_subset (weight : V → Nat) {nodes registry : List V}
    (unique : nodes.Nodup) (contained : nodes ⊆ registry) :
    vertexWeightSum weight nodes ≤ vertexWeightSum weight registry := by
  classical
  induction nodes generalizing registry with
  | nil => exact Nat.zero_le _
  | cons node rest ih =>
    have shape := List.nodup_cons.mp unique
    have included : node ∈ registry := contained List.mem_cons_self
    have remainder : rest ⊆ registry.erase node := by
      intro key member
      have different : key ≠ node := fun equal => shape.1 (equal ▸ member)
      exact (List.mem_erase_of_ne different).mpr (contained (List.mem_cons_of_mem node member))
    have tailBound := ih shape.2 remainder
    have decomposition := vertexWeightSum_permutation weight (List.perm_cons_erase included)
    rw [vertexWeightSum_cons] at decomposition ⊢
    rw [decomposition]
    exact Nat.add_le_add_left tailBound _

/-- Unlike a set-subset bound, this preserves repeated chronological charges. -/
theorem vertexWeightSum_le_of_sublist (weight : V → Nat) {left right : List V}
    (sublist : left.Sublist right) : vertexWeightSum weight left ≤ vertexWeightSum weight right := by
  induction sublist with
  | slnil => exact Nat.le_refl _
  | cons node _ ih =>
    rw [vertexWeightSum_cons]
    omega
  | cons_cons node _ ih =>
    rw [vertexWeightSum_cons, vertexWeightSum_cons]
    exact Nat.add_le_add_left ih _

theorem vertexWeightSum_filter (weight : V → Nat) (test : V → Bool) (nodes : List V) :
    vertexWeightSum weight (nodes.filter test) =
      vertexWeightSum (fun node => if test node then weight node else 0) nodes := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    cases selected : test node <;>
      simp [selected, vertexWeightSum_cons, ih]

/-- Finite double counting of a rectangular matrix of natural charges. -/
theorem vertexWeightSum_swap (matrix : V → W → Nat) (rows : List V) (columns : List W) :
    vertexWeightSum (fun row => vertexWeightSum (matrix row) columns) rows =
      vertexWeightSum (fun column => vertexWeightSum (fun row => matrix row column) rows) columns := by
  induction rows with
  | nil => simp only [vertexWeightSum_nil, vertexWeightSum_zero]
  | cons row rest ih =>
    rw [vertexWeightSum_cons, ih]
    symm
    exact vertexWeightSum_add _ _ columns



theorem vertexWeightSum_one (nodes : List V) : vertexWeightSum (fun _ => 1) nodes = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    rw [vertexWeightSum_cons, ih, List.length_cons]
    omega

end LNF
