module
public import LevelOrderedActualSlotTuples

@[expose] public section

/-! Every original ordered source decoration has a genuine sequential
label selection at its actual full sizes, original colors and return bits. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

noncomputable def levelMarkedOrderedSignatureTuple (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing marks children (LevelOrdinaryFiller h marks children ret)
      (List.ofFn (fun i => levelSlotActualSignature listing
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i))) :=
  levelOrderedActualSlotTuple listing
    (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered) c
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val
    (level_ordered_slot_joined_color_disjoint _
      (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).property.1)

theorem level_marked_ordered_signature_tuple_data (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    (levelMarkedOrderedSignatureTuple listing h marks children ret c selected disjoint ordered).val =
    List.ofFn (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered) := by
  change List.ofFn (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val = _
  apply congrArg List.ofFn
  funext i
  exact level_marked_ordered_color_allocation_slot listing h marks children ret c selected disjoint ordered i

noncomputable def levelMarkedOrderedSequentialSlots (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    LevelSequentialSlotSelections listing h marks children ret marks children (LevelOrdinaryFiller h marks children ret)
      (List.ofFn (fun i => levelSlotActualSignature listing
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i))) :=
  levelFixedSlotTupleToSequential listing h marks children ret marks children (LevelOrdinaryFiller h marks children ret) _
    (levelMarkedOrderedSignatureTuple listing h marks children ret c selected disjoint ordered)

theorem level_marked_ordered_sequential_slots_recover (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    (levelSequentialSlotToTuple listing h marks children ret marks children (LevelOrdinaryFiller h marks children ret) _
      (levelMarkedOrderedSequentialSlots listing h marks children ret c selected disjoint ordered)).val =
    List.ofFn (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered) := by
  rw [levelMarkedOrderedSequentialSlots, level_sequential_slot_tuple_roundtrip]
  exact level_marked_ordered_signature_tuple_data listing h marks children ret c selected disjoint ordered

end ReducibleFlow.Formal

