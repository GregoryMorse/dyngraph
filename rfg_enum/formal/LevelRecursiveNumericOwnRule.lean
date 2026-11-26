module
public import LevelRecursiveArithmeticEscapeFactors

@[expose] public section

/-! Original forced own escape is exactly the arithmetic d-r_d=0
condition on the actual recursive entry coefficient, for every content. -/
namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {V : Type w} {h : V}

def LevelRecursiveNumericOwnRule (contentKey : R → Nat × Bool) (ownEscape : R → Bool) : Prop :=
  ∀ root, (contentKey root).1 - bitValue (contentKey root).2 = 0 → ownEscape root = true

theorem level_partial_recursive_nonreturn_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (root : LevelPartialRoot partition) :
    (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).1 -
      bitValue (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).2 =
    levelActualNonReturnDegree (levelPartialFiberListing listing partition root) (contents root).val
      (levelPartialContentReturn partition ret root) (levelPartialFiberRoot partition root) := by
  have split := level_actual_out_degree_split (levelPartialFiberListing listing partition root) (contents root).val
    (levelPartialContentReturn partition ret root) (levelPartialFiberRoot partition root)
  change (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).1 =
    levelActualNonReturnDegree (levelPartialFiberListing listing partition root) (contents root).val
      (levelPartialContentReturn partition ret root) (levelPartialFiberRoot partition root) +
    bitValue (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).2 at split
  omega

theorem level_partial_recursive_nonreturn_out_numeric (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (root : LevelPartialRoot partition) :
    (∃ vertex : LevelPartialFiber partition root, (∀ r, ret = some r → vertex.val ≠ r) ∧
      (contents root).val (levelPartialFiberRoot partition root) vertex) ↔
    0 < (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).1 -
      bitValue (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).2 := by
  rw [level_partial_recursive_nonreturn_coefficient listing partition seeds ret contents root,
    levelActualNonReturnDegree, selection_size_positive_iff_exists]
  apply exists_congr
  intro vertex
  apply and_congr
  · exact (level_cone_nonreturn_target_iff ret vertex.val).trans
      (not_congr (level_partial_content_return_some_iff partition ret root vertex)).symm
  · exact Iff.rfl

theorem level_partial_recursive_own_rule_numeric (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (ownEscape : LevelPartialRoot partition → Bool) :
    (∀ root, ¬ (∃ vertex : LevelPartialFiber partition root, (∀ r, ret = some r → vertex.val ≠ r) ∧
      (contents root).val (levelPartialFiberRoot partition root) vertex) → ownEscape root = true) ↔
    LevelRecursiveNumericOwnRule (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents) ownEscape := by
  have absent (root : LevelPartialRoot partition) :
      ¬ (∃ vertex : LevelPartialFiber partition root, (∀ r, ret = some r → vertex.val ≠ r) ∧
        (contents root).val (levelPartialFiberRoot partition root) vertex) ↔
      (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).1 -
        bitValue (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root).2 = 0 := by
    rw [level_partial_recursive_nonreturn_out_numeric listing partition seeds ret contents root]
    omega
  constructor
  · intro forced root zero
    exact forced root ((absent root).mpr zero)
  · intro forced root zero
    exact forced root ((absent root).mp zero)

end ReducibleFlow.Formal

