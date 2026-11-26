module
public import LevelMarkedGraphChildHistogram

@[expose] public section

/-! Literal color budgets of independent cone contents. Removing a
colored entry subtracts exactly its one root-color indicator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_color_budget (color : V → Prop) (colorIsSeed : ∀ v, color v → seeds v) :
    selectionSize listing.elements color =
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val))).sum :=
  level_partial_color_conservation listing partition color (fun v selected => spec.covered v (colorIsSeed v selected))

include spec in
theorem level_marked_fiber_color_split (color : V → Prop) (c : LevelPartialRoot partition) :
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val) =
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val ∧ a ≠ data.root c) +
        bitValue (decide (color c.val)) := by
  let fiber := levelPartialFiberListing listing partition c
  have split := selection_size_test_partition fiber.elements (fun a => color a.val) (fun a => a = data.root c)
  have interior : (fun a : LevelPartialFiber partition c => ¬ a = data.root c ∧ color a.val) =
      (fun a => color a.val ∧ a ≠ data.root c) := by
    funext a
    exact propext And.comm
  have root := selection_size_at_point fiber (data.root c) (fun a => color a.val)
  have value : (data.root c).val = c.val := congrArg Subtype.val (spec.roots c)
  rw [value] at root
  rw [interior, root] at split
  exact split

include spec in
theorem level_marked_recursive_color_budget (color : V → Prop) (c : LevelPartialRoot partition) :
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val) - bitValue (decide (color c.val)) =
      selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val ∧ a ≠ data.root c) := by
  have split := level_marked_fiber_color_split listing partition data seeds ret spec color c
  omega

end ReducibleFlow.Formal

