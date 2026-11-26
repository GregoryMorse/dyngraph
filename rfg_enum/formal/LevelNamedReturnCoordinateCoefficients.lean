module
public import LevelNonReturnNamedInputBridges

@[expose] public section

/-! The corrected paper M keeps FULL Q and nonreturn child degrees.
The tower marginal omits CHILD shots only and restores the entry shot. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def levelNativeNamedReturnCoordinateCoefficient (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) : Nat :=
  levelNativeNonReturnNamedChildCoefficient parentSize mu chi parentReturn word
    (if hardReturn then returnIn + levelChildDegreeWordShots word else returnIn)

def levelPaperReturnNativeCoefficient (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (returnIn : Nat) : Nat :=
  levelNativeNamedReturnCoordinateCoefficient vertices marks children true false word returnIn

def levelTowerReturnNativeCoefficient (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (hardIn : Nat) : Nat :=
  levelNativeNamedReturnCoordinateCoefficient vertices marks children true true word hardIn

theorem level_tower_paper_return_coordinate (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (hardIn : Nat) :
    levelTowerReturnNativeCoefficient vertices children marks word hardIn =
      levelPaperReturnNativeCoefficient vertices children marks word (hardIn + levelChildDegreeWordShots word) := rfl

theorem level_named_hard_nonreturn_input_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V}
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (hardIn : Nat) (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelNonReturnNamedChildInputSelection listing indexing ret true word hardIn graph ↔
      LevelNonReturnNamedChildInputSelection listing indexing ret false word
        (hardIn + levelChildDegreeWordShots word) graph := by
  constructor
  · intro selected
    have shots := level_nonreturn_named_child_return_shots_selected listing indexing true word hardIn graph selected
    have partition := level_actual_full_hard_return_partition listing indexing graph.val ret
    refine ⟨selected.1, ?_⟩
    change levelActualReturnInDegree listing graph.val ret = _
    rw [shots] at partition
    have returned : levelActualHardReturnInDegree listing children graph.val ret = hardIn := selected.2
    omega
  · intro selected
    have shots := level_nonreturn_named_child_return_shots_selected listing indexing false word
      (hardIn + levelChildDegreeWordShots word) graph selected
    have partition := level_actual_full_hard_return_partition listing indexing graph.val ret
    refine ⟨selected.1, ?_⟩
    change levelActualHardReturnInDegree listing children graph.val ret = _
    rw [shots] at partition
    have returned : levelActualReturnInDegree listing graph.val ret = hardIn + levelChildDegreeWordShots word := selected.2
    omega

def levelNamedReturnCoordinateInputLabels (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (h : V) (seeds : V → Prop) (ret : Option V) (hardReturn : Bool)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    LabelIso
      {graph : LevelMarkedFlatGraph V h seeds ret //
        LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn graph}
      {graph : LevelMarkedFlatGraph V h seeds ret //
        LevelNonReturnNamedChildInputSelection listing indexing ret false word
          (if hardReturn then returnIn + levelChildDegreeWordShots word else returnIn) graph} := by
  cases hardReturn with
  | false => exact { forward := id, backward := id, left_inverse := fun _ => rfl, right_inverse := fun _ => rfl }
  | true => exact {
      forward := fun graph => ⟨graph.val, (level_named_hard_nonreturn_input_selection listing indexing word returnIn graph.val).mp graph.property⟩
      backward := fun graph => ⟨graph.val, (level_named_hard_nonreturn_input_selection listing indexing word returnIn graph.val).mpr graph.property⟩
      left_inverse := fun _ => rfl
      right_inverse := fun _ => rfl }

theorem level_named_return_coordinate_input_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool) (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn)⟩ =
        levelNativeNamedReturnCoordinateCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome hardReturn word returnIn := by
  let labels := levelNamedReturnCoordinateInputLabels listing indexing h
    (fun vertex => marks vertex ∨ children vertex) ret hardReturn word returnIn
  have counted := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn)⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNonReturnNamedChildInputSelection listing indexing ret false word
        (if hardReturn then returnIn + levelChildDegreeWordShots word else returnIn))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_nonreturn_named_input_native_count listing colors indexing word _)

theorem level_paper_return_input_native_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNonReturnNamedChildInputSelection listing indexing (some r) false word returnIn)⟩ =
        levelPaperReturnNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word returnIn :=
  level_named_return_coordinate_input_native_count listing colors indexing false word returnIn

theorem level_tower_return_input_native_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (hardIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNonReturnNamedChildInputSelection listing indexing (some r) true word hardIn)⟩ =
        levelTowerReturnNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word hardIn :=
  level_named_return_coordinate_input_native_count listing colors indexing true word hardIn

theorem level_refined_native_full_named_child_unsupported (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (unsupported : ¬ LevelChildWordFullReturnSupport word) :
    levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn = 0 := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [← level_native_named_child_source_count parentSize mu chi parentReturn guard word returnIn]
    apply cardinality_empty
    intro graph
    apply unsupported
    intro child
    have degree := congrArg (fun key : Nat × Bool => key.1) (graph.property.1 child)
    have shot := congrArg (fun key : Nat × Bool => key.2) (graph.property.1 child)
    have split := level_actual_out_degree_split (levelNumericInputListing parentSize mu chi parentReturn)
      graph.val.val (levelNumericInputReturn parentSize mu chi parentReturn)
      (levelNumericChildVertex parentSize mu chi parentReturn child)
    dsimp only at degree shot
    rw [degree, shot] at split
    omega
  · exact level_refined_native_named_child_invalid parentSize mu chi parentReturn word returnIn guard

theorem level_native_nonreturn_named_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelNativeNonReturnNamedChildCoefficient parentSize mu chi parentReturn word returnIn = 0 := by
  by_cases supported : LevelChildWordLiftReturnSupport word
  · rw [level_native_nonreturn_named_child_supported _ _ _ _ _ _ supported]
    exact level_refined_native_named_child_invalid parentSize mu chi parentReturn _ returnIn invalid
  · exact level_native_nonreturn_named_child_unsupported _ _ _ _ _ _ supported

theorem level_native_named_return_coordinate_invalid (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelNativeNamedReturnCoordinateCoefficient parentSize mu chi parentReturn hardReturn word returnIn = 0 :=
  level_native_nonreturn_named_invalid parentSize mu chi parentReturn word _ invalid

end ReducibleFlow.Formal

