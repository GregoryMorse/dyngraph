module
public import LevelPartialColorConservation

@[expose] public section

/-! The complete actual child-key histogram is the sum of recursive
interior-child histograms and the literal child-root key contributions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelActualChildKeyHistogram (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) : Nat :=
  selectionSize listing.elements (fun v => children v ∧
    (levelActualNonReturnDegree listing E ret v, levelActualReturnShot E ret v) = tag)

noncomputable def levelConeInteriorChildKeyHistogram (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (children : V → Prop) (c : LevelPartialRoot partition) (tag : Nat × Bool) : Nat :=
  selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val ∧ a ≠ data.root c ∧
    (levelActualNonReturnDegree (levelPartialFiberListing listing partition c) (data.content c)
      (levelPartialContentReturn partition ret c) a,
      levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a) = tag)

noncomputable def levelConeChildRootKey (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) : Nat × Bool :=
  (levelConeContentDegree listing partition data c - bitValue (levelConeContentReturnShot partition data ret c) +
    bitValue (data.ownEscape c), levelConeContentReturnShot partition data ret c)

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_fiber_child_key_histogram (children : V → Prop) (c : LevelPartialRoot partition) (tag : Nat × Bool) :
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val ∧
      (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret a.val,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val) = tag) =
    levelConeInteriorChildKeyHistogram listing partition data ret children c tag +
      bitValue (decide (children c.val ∧ levelConeChildRootKey listing partition data ret c = tag)) := by
  let fiber := levelPartialFiberListing listing partition c
  let actual := fun a : LevelPartialFiber partition c => children a.val ∧
    (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret a.val,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val) = tag
  have split := selection_size_test_partition fiber.elements actual (fun a => a = data.root c)
  have interior : (fun a : LevelPartialFiber partition c => ¬ a = data.root c ∧ actual a) =
      (fun a => children a.val ∧ a ≠ data.root c ∧
        (levelActualNonReturnDegree fiber (data.content c) (levelPartialContentReturn partition ret c) a,
          levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a) = tag) := by
    funext a
    apply propext
    constructor
    · rintro ⟨nonroot, child, key⟩
      rw [level_marked_interior_refined_key listing partition data seeds ret spec c a nonroot] at key
      exact ⟨child, nonroot, key⟩
    · rintro ⟨child, nonroot, key⟩
      refine ⟨nonroot, child, ?_⟩
      rw [level_marked_interior_refined_key listing partition data seeds ret spec c a nonroot]
      exact key
  have root := selection_size_at_point fiber (data.root c) actual
  have value : (data.root c).val = c.val := congrArg Subtype.val (spec.roots c)
  have flags : @decide (actual (data.root c)) (Classical.propDecidable _) = decide (children (data.root c).val ∧
      (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret (data.root c).val,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret (data.root c).val) = tag) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Iff.rfl
  rw [flags] at root
  rw [value, level_marked_root_refined_key listing partition data seeds ret spec c] at root
  rw [interior, root] at split
  exact split

include spec in
theorem level_marked_child_key_histogram_convolution (children : V → Prop)
    (childIsSeed : ∀ v, children v → seeds v) (tag : Nat × Bool) :
    levelActualChildKeyHistogram listing (levelPartialGraftRelation partition data) ret children tag =
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      levelConeInteriorChildKeyHistogram listing partition data ret children c tag +
        bitValue (decide (children c.val ∧ levelConeChildRootKey listing partition data ret c = tag)))).sum := by
  have owned := level_partial_color_conservation listing partition
    (fun v => children v ∧ (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret v,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret v) = tag)
    (fun v selected => spec.covered v (childIsSeed v selected.1))
  calc
    levelActualChildKeyHistogram listing (levelPartialGraftRelation partition data) ret children tag = _ := owned
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      exact level_marked_fiber_child_key_histogram listing partition data seeds ret spec children c tag

end ReducibleFlow.Formal

