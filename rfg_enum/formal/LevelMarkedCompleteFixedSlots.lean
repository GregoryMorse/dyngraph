module
public import LevelCompleteFixedSlotCounts

@[expose] public section

/-! Every original ordered source allocation inhabits its exact complete
fixed-signature stratum. Joined disjointness and coverage are inherited. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

noncomputable def levelMarkedOrderedCompleteFixedSlots (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    LevelCompleteFixedSlotArray listing h marks children ret
      (List.ofFn (fun i => levelSlotActualSignature listing
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i))) := by
  let allocation := levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered
  let signatures := List.ofFn (fun i => levelSlotActualSignature listing (allocation.val i))
  let index : Fin signatures.length → Fin c := fun i => ⟨i.val, by simpa only [signatures, List.length_ofFn] using i.isLt⟩
  let liftIndex : Fin c → Fin signatures.length := fun i => ⟨i.val, by simpa only [signatures, List.length_ofFn] using i.isLt⟩
  have indexLift (i : Fin c) : index (liftIndex i) = i := Fin.ext rfl
  let data := fun i => allocation.val (index i)
  change LevelCompleteFixedSlotArray listing h marks children ret signatures
  refine ⟨⟨data, ?_, ?_⟩, ?_⟩
  · intro i j different v first second
    have injective : index i ≠ index j := fun same => different (Fin.ext (congrArg (fun k : Fin c => k.val) same))
    exact allocation.property.1 (index i) (index j) injective v first second
  · intro v seed
    obtain ⟨i, member⟩ := allocation.property.2 v seed
    refine ⟨liftIndex i, ?_⟩
    change levelColoredSlotJoinedLabels (allocation.val (index (liftIndex i))) v
    rw [indexLift]
    exact member
  · intro i
    have numeric := level_slot_actual_signature_spec listing
      (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered) (allocation.val (index i))
    simpa only [signatures, List.getElem_ofFn, data, index] using numeric

theorem level_marked_ordered_complete_fixed_slots_data (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    List.ofFn (levelMarkedOrderedCompleteFixedSlots listing h marks children ret c selected disjoint ordered).val.val =
    List.ofFn (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  · intro i first second
    simp only [List.getElem_ofFn, levelMarkedOrderedCompleteFixedSlots]
    exact level_marked_ordered_color_allocation_slot listing h marks children ret c selected disjoint ordered _

theorem level_marked_ordered_complete_fixed_slots_guard (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      (List.ofFn (fun i => levelSlotActualSignature listing
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i))) = true := by
  let original := levelMarkedOrderedCompleteFixedSlots listing h marks children ret c selected disjoint ordered
  let extracted := levelCompleteFixedSlotExtract listing h marks children ret _ original
  exact (level_fixed_slot_array_complete_guard_iff listing
    (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered) _ extracted.val).mp extracted.property

end ReducibleFlow.Formal

