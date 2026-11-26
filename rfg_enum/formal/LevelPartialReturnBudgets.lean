module
public import LevelMarkedGraphReturnInDegree

@[expose] public section

/-! The literal distinguished return occupies exactly one actual cone
fiber or one residual free label. These are label counts, not q keys. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

theorem level_optional_return_label_count (listing : FiniteListing V) (ret : Option V) :
    selectionSize listing.elements (fun v => ret = some v) = bitValue ret.isSome := by
  rw [selection_size_unique_bit_indicator listing (fun v => ret = some v)
    (fun a b first second => Option.some.inj (first.symm.trans second))]
  cases ret <;> simp [bitValue]

theorem level_partial_fiber_return_label_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (ret : Option V) (c : LevelPartialRoot partition) :
    selectionSize (levelPartialFiberListing listing partition c).elements (fun a => ret = some a.val) =
      bitValue (levelPartialContentReturn partition ret c).isSome := by
  have predicates : (fun a : LevelPartialFiber partition c => ret = some a.val) =
      (fun a => levelPartialContentReturn partition ret c = some a) := by
    funext a
    exact propext (level_partial_content_return_some_iff partition ret c a).symm
  rw [predicates, level_optional_return_label_count]

theorem level_partial_free_return_label_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (ret : Option V) :
    selectionSize (levelPartialFreeListing listing partition).elements (fun f => ret = some f.val) =
      bitValue (levelPartialAssemblyReturn partition ret).isSome := by
  have predicates : (fun f : LevelPartialFree partition => ret = some f.val) =
      (fun f => levelPartialAssemblyReturn partition ret = some f) := by
    funext f
    exact propext (level_partial_return_flag_some_iff partition ret f).symm
  rw [predicates, level_optional_return_label_count]

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_return_label_budget :
    bitValue ret.isSome =
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      bitValue (levelPartialContentReturn partition ret c).isSome)).sum +
    bitValue (levelPartialAssemblyReturn partition ret).isSome := by
  have split := level_partial_vertex_selection_split listing partition (fun v => ret = some v)
  have notEntry : ¬ ret = some h := fun returned => (spec.properReturn h returned).1 rfl
  rw [level_optional_return_label_count] at split
  simp only [notEntry, ite_false, Nat.zero_add, level_partial_fiber_return_label_count,
    level_partial_free_return_label_count] at split
  exact split

include spec in
theorem level_marked_absorbed_return_budget :
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      bitValue (levelPartialContentReturn partition ret c).isSome)).sum ≤ bitValue ret.isSome := by
  have split := level_marked_return_label_budget listing partition data seeds ret spec
  omega

include spec in
theorem level_marked_residual_return_budget :
    bitValue (levelPartialAssemblyReturn partition ret).isSome = bitValue ret.isSome -
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      bitValue (levelPartialContentReturn partition ret c).isSome)).sum := by
  have split := level_marked_return_label_budget listing partition data seeds ret spec
  omega

end ReducibleFlow.Formal

