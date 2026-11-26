module
public import LevelNamedInputCompleteKeys

@[expose] public section

/-! Complete genuine named-table totals count the ENTIRE ORIGINAL labeled
family. Every graph has one bounded key and every fiber uses the real native evaluator. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeNamedTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List ((LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) × Nat) :=
  (levelReturnNativeNamedKeyListing parentSize chi).elements.map
    (fun key => (key, levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn key.1 key.2.val))

def levelRefinedNativeNamedTotal (parentSize mu chi : Nat) (parentReturn : Bool) : Nat :=
  ((levelRefinedNativeNamedTable parentSize mu chi parentReturn).map Prod.snd).sum

universe u
variable {V : Type u}

noncomputable def levelNamedInputKeyGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    LabelIso (LevelNamedInputKeyFiber listing h seeds children ret indexing key)
      {graph : LevelMarkedFlatGraph V h seeds ret // LevelNamedChildInputSelection listing indexing ret key.1 key.2.val graph} where
  forward := fun graph => ⟨graph.val, (level_actual_named_child_input_key_selection listing indexing graph.val key).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_actual_named_child_input_key_selection listing indexing graph.val key).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_named_input_key_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    finiteCardinality ⟨levelNamedInputKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret indexing key⟩ =
      levelRefinedNativeNamedChildCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key.1 key.2.val := by
  let labels := levelNamedInputKeyGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret indexing key
  have counted := cardinality_bijection
    ⟨levelNamedInputKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret indexing key⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNamedChildInputSelection listing indexing ret key.1 key.2.val)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_named_input_native_coefficient_count listing colors indexing key.1 key.2.val)

theorem level_named_input_native_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      levelRefinedNativeNamedTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  have grouped := level_named_input_complete_key_sum listing h (fun vertex => marks vertex ∨ children vertex) children ret indexing
  rw [levelRefinedNativeNamedTotal, levelRefinedNativeNamedTable, List.map_map]
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_named_input_key_native_count listing colors indexing key

theorem level_named_input_native_totals_equal (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    levelRefinedNativeNamedTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome =
        levelRefinedNativeTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome :=
  (level_named_input_native_total_count listing colors indexing).symm.trans (level_marked_input_native_total_count listing colors)

theorem level_numeric_native_named_totals_equal (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeNamedTotal parentSize mu chi parentReturn = levelRefinedNativeTotal parentSize mu chi parentReturn := by
  let listing := levelNumericInputListing parentSize mu chi parentReturn
  let indexing := (finLabelIso (level_numeric_input_child_count parentSize mu chi parentReturn)).trans
    (levelCanonicalChildVertexLabels parentSize mu chi parentReturn)
  have counted := level_named_input_native_totals_equal listing (levelNumericInputColorSpec parentSize mu chi parentReturn) indexing
  rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard, level_numeric_input_mark_count,
    level_numeric_input_child_count, level_numeric_input_return_flag] at counted
  exact counted

end ReducibleFlow.Formal

