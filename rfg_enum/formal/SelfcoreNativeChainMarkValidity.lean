module
public import SelfcoreLiteralNativeChainProducer

@[expose] public section

/-! Actual physical mark validity through counted native return steps.
The literal primitive child mark and genuine transported return graph give
both directions, with no assembled marked-validity hypothesis. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_native_one_child_return_ALL_mark_validity_iff
    {Q C : Type} (child : Q) (point : C) (targets : FiniteListing Q)
    (body : FiniteListing C) (returned : SelfcoreTowerReturnGraph C point) (m : C) :
    T1T2Collapse returned.graph.val (some m) ↔
      T1T2Collapse (selfcoreNativeOneChildReturnGraph child point body returned).graph.val
        (some ((selfcoreNativeOneChildCellLabels child).forward m)) := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  have roundtrip : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  let iso : GraphIso returned.graph.val (selfcoreNativeOneChildReturnGraph child point body returned).graph.val := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := roundtrip
    right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
    edge_iff := fun a b => by
      change returned.graph.val a b ↔ returned.graph.val (Option.map labels.backward (Option.map labels.forward a))
        (Option.map labels.backward (Option.map labels.forward b))
      rw [roundtrip,roundtrip] }
  exact finite_graph_iso_collapse_iff (optionListing body)
    (optionListing (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (fun a => selfcoreNativeOneChildLabel child a=child))) iso (some m) (returned.graph.property.1 (some m))

theorem selfcore_independent_counted_return_step_ALL_physical_mark_validity_iff
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (m : C) :
    T1T2Collapse returned.graph.val (some m) ↔
      T1T2Collapse (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
        (some ⟨Sum.inr m,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let childGraph := (selfcoreNativeOneChildReturnGraph child point body returned)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let outer := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let oldMark := (selfcoreNativeOneChildCellLabels child).forward m
  let newMark : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} :=
    ⟨Sum.inr m,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩
  have recovered : frame.returns child=childGraph := by
    simp [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  have childIff := selfcore_native_one_child_return_ALL_mark_validity_iff child point targets body returned m
  have localIff : T1T2Collapse returned.graph.val (some m) ↔ T1T2Collapse (frame.returns child).graph.val (some oldMark) := by
    exact childIff.trans (Iff.of_eq (congrArg (fun graph => T1T2Collapse graph.graph.val (some oldMark)) recovered).symm)
  have physicalIff := selfcore_tower_matrix_assembled_physical_mark_validity_iff vertices targets h primitive.val
    (singleton h (Ne.symm childDifferent)) (some r) frame matrices child childDifferent oldMark
  have strong := single_entry_inflation_strong data entryIn primitive.val.val.property.2.2 primitive.val.val.property.1
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) outer data
    (singleton r returnNotChild)
  have nativeIff := finite_graph_iso_collapse_iff vertices (optionListing (subtypeListing vertices (fun a => a≠selfcoreNativeOneChildEntry child point r)))
    iso oldMark.val (strong oldMark.val)
  have image : iso.forward oldMark.val=some newMark :=
    level_return_encode_survivor (selfcoreNativeOneChildEntry child point r) newMark
  rw [image] at nativeIff
  constructor
  · intro valid
    exact nativeIff.mp (physicalIff.mpr ⟨primitive.val.property,localIff.mp valid⟩)
  · intro valid
    exact localIff.mpr (physicalIff.mp (nativeIff.mpr valid)).2

theorem selfcore_literal_native_chain_advance_ALL_mark_validity_iff
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    T1T2Collapse state.returned.graph.val (some state.mark) ↔
      T1T2Collapse (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  exact selfcore_independent_counted_return_step_ALL_physical_mark_validity_iff h child r
    childDifferent returnDifferent returnNotChild (finListing (level.size+3)) state.vertices state.point
    level.graph state.returned (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    accepted choice.snd.val state.mark

theorem selfcore_literal_WHOLE_native_chain_ALL_mark_validity_iff
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    T1T2Collapse state.returned.graph.val (some state.mark) ↔
      T1T2Collapse (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val
        (some (selfcoreLiteralNativeChainProduce levels state code).mark) := by
  induction levels with
  | nil => exact Iff.rfl
  | cons level remaining ih =>
    exact (selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).trans
      (ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd)

theorem selfcore_literal_FS_seed_actual_mark_validity {C : Type} (parts : Nat)
    (vertices : FiniteListing C) (point : C) (graph : FlatStrongGraph C point)
    (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin parts) :
    T1T2Collapse (selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment).returned.graph.val
      (some (selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment).mark) :=
  (selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment).returned.graph.property.2.2

theorem selfcore_literal_Is_seed_actual_mark_validity {Q : Type} (parts : Nat)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin parts) :
    T1T2Collapse (selfcoreLiteralIsChainStart parts h child r childDifferent returnDifferent returnNotChild vertices primitive assignment).returned.graph.val
      (some (selfcoreLiteralIsChainStart parts h child r childDifferent returnDifferent returnNotChild vertices primitive assignment).mark) := by
  let native := selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive
  let iso := levelMarkedReturnGraphIso native
  let mark : LevelReturnSurvivor Q r := ⟨child,Ne.symm returnNotChild⟩
  have mapped := (finite_graph_iso_collapse_iff vertices
    (optionListing (subtypeListing vertices (fun a => a≠r))) iso child (native.property.strong child)).mp primitive.val.property
  have image : iso.forward child=some mark := level_return_encode_survivor r mark
  rw [image] at mapped
  exact mapped

theorem selfcore_independent_counted_A_ALL_physical_mark_validity_iff
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (m : C) :
    T1T2Collapse returned.graph.val (some m) ↔
      T1T2Collapse (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val (Sum.inr m) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let oldMark := (selfcoreNativeOneChildCellLabels child).forward m
  have recovered : frame.returns child=childGraph := by
    simp [frame,selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  have childIff := selfcore_native_one_child_return_ALL_mark_validity_iff child point targets body returned m
  have localIff : T1T2Collapse returned.graph.val (some m) ↔ T1T2Collapse (frame.returns child).graph.val (some oldMark) :=
    childIff.trans (Iff.of_eq (congrArg (fun graph => T1T2Collapse graph.graph.val (some oldMark)) recovered).symm)
  have physicalIff := selfcore_tower_matrix_assembled_physical_mark_validity_iff vertices targets h primitive.val
    (singleton h (Ne.symm different)) none frame matrices child different oldMark
  constructor
  · intro valid
    exact physicalIff.mpr ⟨primitive.property,localIff.mp valid⟩
  · intro valid
    exact localIff.mpr (physicalIff.mp valid).2

theorem selfcore_literal_WHOLE_native_chain_outer_actual_mark_validity
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    T1T2Collapse (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) := by
  have inner := (selfcore_literal_WHOLE_native_chain_ALL_mark_validity_iff levels state code).mp valid
  exact (selfcore_independent_counted_A_ALL_physical_mark_validity_iff ⟨0,by omega⟩ ⟨1,by omega⟩
    (finListing (size+2)) (selfcoreLiteralNativeChainProduce levels state code).vertices
    (selfcoreLiteralNativeChainProduce levels state code).point primitive
    (selfcoreLiteralNativeChainProduce levels state code).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (selfcoreLiteralNativeChainProduce levels state code).mark).mp inner

end ReducibleFlow.Formal

