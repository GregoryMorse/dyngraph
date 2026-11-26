module
public import LevelChildWordReturnCoordinates

@[expose] public section

/-! Original named NONRETURN child getters and FULL Q are counted by
the explicit executable lift into the certified FULL-key native table. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelNonReturnNamedChildInputSelection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (ret : Option V) (hardReturn : Bool)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (∀ child, (levelActualNonReturnDegree listing graph.val ret (indexing.forward child).val,
    levelActualReturnShot graph.val ret (indexing.forward child).val) = ((word child).1.val, (word child).2)) ∧
    (if hardReturn then levelActualHardReturnInDegree listing children graph.val ret
      else levelActualReturnInDegree listing graph.val ret) = returnIn

theorem level_nonreturn_named_child_input_lift_support (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (graph : LevelMarkedFlatGraph V h seeds ret)
    (selected : LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn graph) :
    LevelChildWordLiftReturnSupport word := by
  intro child
  have degree := congrArg (fun key : Nat × Bool => key.1) (selected.1 child)
  have shot := congrArg (fun key : Nat × Bool => key.2) (selected.1 child)
  have split := level_actual_out_degree_split listing graph.val ret (indexing.forward child).val
  have bound := level_loopless_full_degree_bound listing graph.val graph.property.loopless (indexing.forward child).val
  dsimp only at degree shot
  rw [degree, shot] at split
  omega

theorem level_nonreturn_named_child_full_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V}
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (supported : LevelChildWordLiftReturnSupport word) (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelNamedChildInputSelection listing indexing ret (levelChildWordWithReturn word supported) returnIn graph ↔
      LevelNonReturnNamedChildInputSelection listing indexing ret false word returnIn graph := by
  constructor
  · rintro ⟨keys, returned⟩
    refine ⟨?_, returned⟩
    intro child
    have degree := congrArg (fun key : Nat × Bool => key.1) (keys child)
    have shot := congrArg (fun key : Nat × Bool => key.2) (keys child)
    have split := level_actual_out_degree_split listing graph.val ret (indexing.forward child).val
    dsimp only [levelChildWordWithReturn] at degree shot
    rw [shot] at split
    apply Prod.ext
    · dsimp only
      omega
    · exact shot
  · rintro ⟨keys, returned⟩
    refine ⟨?_, returned⟩
    intro child
    have degree := congrArg (fun key : Nat × Bool => key.1) (keys child)
    have shot := congrArg (fun key : Nat × Bool => key.2) (keys child)
    have split := level_actual_out_degree_split listing graph.val ret (indexing.forward child).val
    dsimp only at degree shot
    rw [degree, shot] at split
    apply Prod.ext
    · exact split
    · exact shot

def levelNonReturnNamedInputGetterLabels (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (h : V) (seeds : V → Prop) (ret : Option V)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (supported : LevelChildWordLiftReturnSupport word) :
    LabelIso
      {graph : LevelMarkedFlatGraph V h seeds ret // LevelNonReturnNamedChildInputSelection listing indexing ret false word returnIn graph}
      {graph : LevelMarkedFlatGraph V h seeds ret //
        LevelNamedChildInputSelection listing indexing ret (levelChildWordWithReturn word supported) returnIn graph} where
  forward := fun graph => ⟨graph.val,
    (level_nonreturn_named_child_full_selection listing indexing word returnIn supported graph.val).mpr graph.property⟩
  backward := fun graph => ⟨graph.val,
    (level_nonreturn_named_child_full_selection listing indexing word returnIn supported graph.val).mp graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_nonreturn_named_input_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNonReturnNamedChildInputSelection listing indexing ret false word returnIn)⟩ =
        levelNativeNonReturnNamedChildCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome word returnIn := by
  by_cases supported : LevelChildWordLiftReturnSupport word
  · let labels := levelNonReturnNamedInputGetterLabels listing indexing h
      (fun vertex => marks vertex ∨ children vertex) ret word returnIn supported
    have counted := cardinality_bijection
      ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
        (LevelNonReturnNamedChildInputSelection listing indexing ret false word returnIn)⟩
      ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
        (LevelNamedChildInputSelection listing indexing ret (levelChildWordWithReturn word supported) returnIn)⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [level_native_nonreturn_named_child_supported _ _ _ _ _ _ supported]
    exact counted.trans (level_named_input_native_coefficient_count listing colors indexing
      (levelChildWordWithReturn word supported) returnIn)
  · rw [level_native_nonreturn_named_child_unsupported _ _ _ _ _ _ supported]
    apply cardinality_empty
    intro graph
    exact supported (level_nonreturn_named_child_input_lift_support listing indexing false word returnIn graph.val graph.property)

theorem level_nonreturn_named_child_return_shots_selected (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) (graph : LevelMarkedFlatGraph V h seeds ret)
    (selected : LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn word returnIn graph) :
    levelIndexedChildReturnShots listing indexing graph.val ret = levelChildDegreeWordShots word := by
  unfold levelIndexedChildReturnShots levelChildDegreeWordShots
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact congrArg bitValue (congrArg (fun key : Nat × Bool => key.2) (selected.1 child))

end ReducibleFlow.Formal

