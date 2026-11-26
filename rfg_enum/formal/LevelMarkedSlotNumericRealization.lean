module
public import LevelSlotNumericCounts

@[expose] public section

/-! Actual source slots inhabit the exact numerical strata in their
literal remaining color pools. No pool sizes or flags are assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_remaining_slot_pool_spec (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (marks children : V → Prop) (ret : Option V) :
    LevelSlotPoolSpec h marks children ret (LevelPartialRemainingColor partition prior marks)
      (LevelPartialRemainingColor partition prior children)
      (LevelPartialRemainingColor partition prior (LevelOrdinaryFiller h marks children ret)) where
  marked := fun _ => And.left
  child := fun _ => And.left
  filler := fun _ => And.left

variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

theorem level_marked_ordered_slot_color_count (ordered : Ordered) (i : Fin c) (color : V → Prop) :
    selectionSize listing.elements (fun v => ordered.fst.val.fst.owner v =
      some (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val ∧ color v) =
    selectionSize (levelPartialFiberListing listing ordered.fst.val.fst
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements (fun a => color a.val) :=
  (level_pointed_slot_local_color_count listing
    (levelMarkedOrderedSlotBlock listing h marks children ret c selected ordered i) color).symm

noncomputable def levelMarkedOrderedSlotNumeric (ordered : Ordered) (i : Fin c)
    (prior : List (LevelPartialRoot ordered.fst.val.fst))
    (fresh : levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i ∉ prior)
    (color : LevelSlotRootColor)
    (rooted : levelSlotRootPredicate color marks children (LevelOrdinaryFiller h marks children ret)
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val) :
    LevelSlotNumericStratum listing h marks children ret
      (LevelPartialRemainingColor ordered.fst.val.fst prior marks)
      (LevelPartialRemainingColor ordered.fst.val.fst prior children)
      (LevelPartialRemainingColor ordered.fst.val.fst prior (LevelOrdinaryFiller h marks children ret))
      (selectionSize (levelPartialFiberListing listing ordered.fst.val.fst
        (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements (fun a => marks a.val))
      (selectionSize (levelPartialFiberListing listing ordered.fst.val.fst
        (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements (fun a => children a.val))
      (selectionSize (levelPartialFiberListing listing ordered.fst.val.fst
        (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements
        (fun a => LevelOrdinaryFiller h marks children ret a.val))
      (levelPartialContentReturn ordered.fst.val.fst ret
        (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).isSome color := by
  let root := levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i
  let data := levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i
  refine ⟨data, ?_⟩
  refine {
    marked := ?_
    child := ?_
    filler := ?_
    markSize := level_marked_ordered_slot_color_count listing h marks children ret c selected ordered i marks
    childSize := level_marked_ordered_slot_color_count listing h marks children ret c selected ordered i children
    fillerSize := level_marked_ordered_slot_color_count listing h marks children ret c selected ordered i
      (LevelOrdinaryFiller h marks children ret)
    returnFlag := level_marked_ordered_colored_slot_return listing h marks children ret c selected ordered i
    rootColor := ?_
  }
  · intro v member
    change ordered.fst.val.fst.owner v = some root.val ∧ marks v at member
    exact level_partial_unspent_fiber_color ordered.fst.val.fst prior marks root fresh v ⟨member.2, member.1⟩
  · intro v member
    change ordered.fst.val.fst.owner v = some root.val ∧ children v at member
    exact level_partial_unspent_fiber_color ordered.fst.val.fst prior children root fresh v ⟨member.2, member.1⟩
  · intro v member
    change ordered.fst.val.fst.owner v = some root.val ∧ LevelOrdinaryFiller h marks children ret v at member
    exact level_partial_unspent_fiber_color ordered.fst.val.fst prior (LevelOrdinaryFiller h marks children ret) root fresh v
      ⟨member.2, member.1⟩
  · cases color with
    | mark => exact ⟨root.property, rooted⟩
    | child => exact ⟨root.property, rooted⟩
    | filler => exact ⟨root.property, rooted⟩

theorem level_marked_ordered_slot_numeric_data (ordered : Ordered) (i : Fin c)
    (prior : List (LevelPartialRoot ordered.fst.val.fst))
    (fresh : levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i ∉ prior)
    (color : LevelSlotRootColor)
    (rooted : levelSlotRootPredicate color marks children (LevelOrdinaryFiller h marks children ret)
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val) :
    (levelMarkedOrderedSlotNumeric listing h marks children ret c selected ordered i prior fresh color rooted).val =
      levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i := rfl

theorem level_marked_ordered_slot_joined_size (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) (i : Fin c) :
    selectionSize listing.elements (levelColoredSlotJoinedLabels
      (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i)) =
    (levelPartialFiberListing listing ordered.fst.val.fst
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements.length := by
  have joined := congrArg (fun block : LevelPointedSlotBlock V h ret => block.val.1)
    (level_marked_ordered_colored_slot_join listing h marks children ret c selected disjoint ordered i)
  change levelColoredSlotJoinedLabels (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i) =
    (fun v => ordered.fst.val.fst.owner v = some (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val) at joined
  rw [joined, ← selection_size_listing]
  rfl

end ReducibleFlow.Formal

