module
public import LevelPartialReturnBudgets

@[expose] public section

/-! Exact actual slot sizes for disjoint mark/child colors and the literal
physical return. Ordinary filler labels exclude the entry and return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

def LevelOrdinaryFiller (h : V) (marks children : V → Prop) (ret : Option V) (v : V) : Prop :=
  v ≠ h ∧ ¬ marks v ∧ ¬ children v ∧ ret ≠ some v

theorem level_disjoint_colored_label_size (labels : List V) (marks children returned : V → Prop)
    (disjoint : ∀ v, marks v → ¬ children v)
    (returnSeparate : ∀ v, returned v → ¬ marks v ∧ ¬ children v) :
    labels.length = selectionSize labels marks + selectionSize labels children + selectionSize labels returned +
      selectionSize labels (fun v => ¬ marks v ∧ ¬ children v ∧ ¬ returned v) := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
      by_cases marked : marks a
      · have noChild := disjoint a marked
        have noReturn : ¬ returned a := fun hit => (returnSeparate a hit).1 marked
        simp [selectionSize, marked, noChild, noReturn] at ih ⊢
        omega
      · by_cases child : children a
        · have noReturn : ¬ returned a := fun hit => (returnSeparate a hit).2 child
          simp [selectionSize, marked, child, noReturn] at ih ⊢
          omega
        · by_cases isReturn : returned a <;>
            simp [selectionSize, marked, child, isReturn] at ih ⊢ <;> omega

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
  (marks children : V → Prop) (markIsSeed : ∀ v, marks v → seeds v)
  (childIsSeed : ∀ v, children v → seeds v) (disjoint : ∀ v, marks v → ¬ children v)

include spec markIsSeed childIsSeed disjoint in
theorem level_marked_slot_label_size (c : LevelPartialRoot partition) :
    (levelPartialFiberListing listing partition c).elements.length =
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => marks a.val) +
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val) +
    bitValue (levelPartialContentReturn partition ret c).isSome +
    selectionSize (levelPartialFiberListing listing partition c).elements
      (fun a => LevelOrdinaryFiller h marks children ret a.val) := by
  have size := level_disjoint_colored_label_size (levelPartialFiberListing listing partition c).elements
    (fun a => marks a.val) (fun a => children a.val) (fun a => ret = some a.val)
    (fun a => disjoint a.val) (fun a returned =>
      ⟨fun marked => (spec.properReturn a.val returned).2 (markIsSeed a.val marked),
       fun child => (spec.properReturn a.val returned).2 (childIsSeed a.val child)⟩)
  have fillers : (fun a : LevelPartialFiber partition c => ¬ marks a.val ∧ ¬ children a.val ∧ ¬ ret = some a.val) =
      (fun a => LevelOrdinaryFiller h marks children ret a.val) := by
    funext a
    simp [LevelOrdinaryFiller, level_partial_fiber_nonentry partition c a]
  rw [fillers, level_partial_fiber_return_label_count] at size
  exact size

include spec markIsSeed childIsSeed disjoint in
theorem level_marked_slot_ordinary_filler_size (c : LevelPartialRoot partition) :
    (levelPartialFiberListing listing partition c).elements.length -
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => marks a.val) -
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val) -
      bitValue (levelPartialContentReturn partition ret c).isSome =
    selectionSize (levelPartialFiberListing listing partition c).elements
      (fun a => LevelOrdinaryFiller h marks children ret a.val) := by
  have size := level_marked_slot_label_size listing partition data seeds ret spec marks children markIsSeed childIsSeed disjoint c
  omega

theorem level_partial_recursive_label_size (c : LevelPartialRoot partition) :
    (subtypeListing (levelPartialFiberListing listing partition c) (fun a => a ≠ data.root c)).elements.length =
      (levelPartialFiberListing listing partition c).elements.length - 1 := by
  rw [selection_size_listing]
  have split := selection_size_complement (levelPartialFiberListing listing partition c).elements (fun a => a = data.root c)
  have one := level_optional_return_label_count (levelPartialFiberListing listing partition c) (some (data.root c))
  have same : (fun a : LevelPartialFiber partition c => some (data.root c) = some a) = (fun a => a = data.root c) := by
    funext a
    exact propext ⟨fun eq => (Option.some.inj eq).symm, fun eq => congrArg some eq.symm⟩
  rw [same] at one
  change selectionSize (levelPartialFiberListing listing partition c).elements (fun a => a = data.root c) = 1 at one
  rw [one] at split
  change selectionSize (levelPartialFiberListing listing partition c).elements (fun a => a ≠ data.root c) + 1 =
    (levelPartialFiberListing listing partition c).elements.length at split
  omega

end ReducibleFlow.Formal

