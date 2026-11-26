module
public import LevelMarkedSlotLabelSizes

@[expose] public section

/-! Actual residual label budgets: free labels, ordinary fillers and
the physical return are related by exact source-label conservation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

theorem level_partial_nonentry_label_budget (listing : FiniteListing V) (partition : LevelPartialPartition V h) :
    listing.elements.length - 1 =
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      (levelPartialFiberListing listing partition c).elements.length)).sum +
    (levelPartialFreeListing listing partition).elements.length := by
  have split := level_partial_vertex_selection_split listing partition (fun _ => True)
  simp [selectionSize] at split
  have full {A : Type u} (labels : List A) : labels.filter (fun _ => true) = labels :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [full] at split
  omega

theorem level_partial_free_label_budget (listing : FiniteListing V) (partition : LevelPartialPartition V h) :
    (levelPartialFreeListing listing partition).elements.length = listing.elements.length - 1 -
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      (levelPartialFiberListing listing partition c).elements.length - 1)).sum -
    (levelPartialRootListing listing partition).elements.length := by
  have positive (c : LevelPartialRoot partition) : 0 < (levelPartialFiberListing listing partition c).elements.length := by
    have member := (levelPartialFiberListing listing partition c).complete (levelPartialFiberRoot partition c)
    exact List.length_pos_of_mem member
  have totals (cones : List (LevelPartialRoot partition)) :
      (cones.map (fun c => (levelPartialFiberListing listing partition c).elements.length)).sum =
      (cones.map (fun c => (levelPartialFiberListing listing partition c).elements.length - 1)).sum + cones.length := by
    induction cones with
    | nil => rfl
    | cons c cones ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have nonempty := positive c
        omega
  have budget := level_partial_nonentry_label_budget listing partition
  rw [totals] at budget
  omega

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
  (marks children : V → Prop) (markIsSeed : ∀ v, marks v → seeds v)
  (childIsSeed : ∀ v, children v → seeds v)

include spec markIsSeed childIsSeed in
theorem level_marked_free_ordinary_filler_size :
    selectionSize (levelPartialFreeListing listing partition).elements
      (fun f => LevelOrdinaryFiller h marks children ret f.val) =
    (levelPartialFreeListing listing partition).elements.length -
      bitValue (levelPartialAssemblyReturn partition ret).isSome := by
  have split := selection_size_complement (levelPartialFreeListing listing partition).elements
    (fun f => ret = some f.val)
  have predicates : (fun f : LevelPartialFree partition => ¬ ret = some f.val) =
      (fun f => LevelOrdinaryFiller h marks children ret f.val) := by
    funext f
    have noSeed : ¬ seeds f.val := fun seed => spec.covered f.val seed f.property.2
    have noMark : ¬ marks f.val := fun mark => noSeed (markIsSeed f.val mark)
    have noChild : ¬ children f.val := fun child => noSeed (childIsSeed f.val child)
    simp [LevelOrdinaryFiller, f.property.1, noMark, noChild]
  rw [predicates, level_partial_free_return_label_count] at split
  omega

include spec markIsSeed childIsSeed in
theorem level_marked_ordinary_filler_budget :
    selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) =
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      selectionSize (levelPartialFiberListing listing partition c).elements
        (fun a => LevelOrdinaryFiller h marks children ret a.val))).sum +
    ((levelPartialFreeListing listing partition).elements.length -
      bitValue (levelPartialAssemblyReturn partition ret).isSome) := by
  have split := level_partial_vertex_selection_split listing partition (LevelOrdinaryFiller h marks children ret)
  have notEntry : ¬ LevelOrdinaryFiller h marks children ret h := fun filler => filler.1 rfl
  simp only [notEntry, ite_false, Nat.zero_add] at split
  rw [level_marked_free_ordinary_filler_size listing partition data seeds ret spec marks children markIsSeed childIsSeed] at split
  exact split

include spec markIsSeed childIsSeed in
theorem level_marked_residual_ordinary_filler_budget :
    (levelPartialFreeListing listing partition).elements.length -
      bitValue (levelPartialAssemblyReturn partition ret).isSome =
    selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      selectionSize (levelPartialFiberListing listing partition c).elements
        (fun a => LevelOrdinaryFiller h marks children ret a.val))).sum := by
  have split := level_marked_ordinary_filler_budget listing partition data seeds ret spec marks children markIsSeed childIsSeed
  omega

end ReducibleFlow.Formal

