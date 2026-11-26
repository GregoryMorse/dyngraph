module
public import SelfcoreLiteralNativeOwnerCoordinates

@[expose] public section

/-! Exact earliest-ancestor peeling in the actual native graph: original
child shooters survive iff their tag lies above the current shell. Settled
rows have a genuine current-shell exit; no minimum signature is assumed. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_counted_M_ALL_original_child_return_shooters_retained_iff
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (a : C) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some (⟨Sum.inr a,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ :
        {v : SelfcoreNativeOneChildCarrier Q child C // v≠selfcoreNativeOneChildEntry child point r})) none ↔
      ∃ source : {a : C // returned.graph.val (some a) none},source.val=a ∧ (assignment source).val<d := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  have recovered := selfcore_tower_FULL_physical_return_row_exact_above vertices entryIn r frame matrices
    primitive.val.val.property.2.2 (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild) (Sum.inr a)
  change selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices (Sum.inr a) (selfcoreNativeOneChildEntry child point r) ↔ _
  rw [recovered]
  simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreNativeOneChildLabel,ite_true]
  change selfcorePhysicalBranchAbove entryIn child (selfcoreNativeOneChildReturnGraph child point body returned)
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment (Sum.inr a) ↔ _
  change (∃ source : {a : C // returned.graph.val (some a) none},Sum.inr source.val=Sum.inr a ∧ (assignment source).val<d) ↔ _
  constructor
  · rintro ⟨source,same,retained⟩; exact ⟨source,Sum.inr.inj same,retained⟩
  · rintro ⟨source,same,retained⟩; exact ⟨source,congrArg Sum.inr same,retained⟩

theorem selfcore_counted_M_original_shooter_tag_retained_exact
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (a : {a : C // returned.graph.val (some a) none}) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (some ⟨Sum.inr a.val,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩) none ↔ (assignment a).val<d := by
  rw [selfcore_counted_M_ALL_original_child_return_shooters_retained_iff h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a.val]
  constructor
  · rintro ⟨source,same,retained⟩
    have equal : source=a := Subtype.ext same
    exact equal ▸ retained
  · intro retained; exact ⟨a,rfl,retained⟩

theorem selfcore_counted_M_settled_original_shooter_has_actual_current_shell_exit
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (a : {a : C // returned.graph.val (some a) none})
    (settled : (assignment a).val=d) :
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  ∃ b : {v : SelfcoreNativeOneChildCarrier Q child C // v≠selfcoreNativeOneChildEntry child point r},
    selfcoreNativeOneChildLabel child b.val≠child ∧
      next.graph.val (some ⟨Sum.inr a.val,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩) (some b) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  have childGraphExact : frame.returns child=childGraph := by
    simp [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  let shooter : SelfcoreTowerExitRow frame child := ⟨(rows.forward a).val,by
    rw [childGraphExact]
    exact (rows.forward a).property⟩
  have flags := selfcore_physical_branch_actual_guard_frame_ALL_source_flags_exact vertices entryIn (some r) child
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point) childGraph
    (subtypeListing body (fun a => returned.graph.val (some a) none)) rows d assignment previous
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted a
  have mandatory : ¬ frame.above child shooter.val := by
    intro retained
    have before : (assignment a).val<d := flags.mp retained
    rw [settled] at before
    exact Nat.lt_irrefl d before
  obtain ⟨target,filled⟩ := (matrices child).property.2 shooter mandatory
  have targetNeChild : target.val≠child := by
    intro same
    have arc := target.property.1
    rw [same] at arc
    exact primitive.val.val.property.2.2 child arc
  have targetNeReturn : target.val≠r := fun same => target.property.2 (congrArg some same.symm)
  let b : {v : SelfcoreNativeOneChildCarrier Q child C // v≠selfcoreNativeOneChildEntry child point r} :=
    ⟨selfcoreNativeOneChildEntry child point target.val,fun same => targetNeReturn
      ((entryIn target.val).symm.trans ((congrArg (selfcoreNativeOneChildLabel child) same).trans (entryIn r)))⟩
  refine ⟨b,fun same => targetNeChild ((entryIn target.val).symm.trans same),?_⟩
  change selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices (Sum.inr a.val)
    (selfcoreNativeOneChildEntry child point target.val)
  exact (selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices
    primitive.val.val.property.2.2 child shooter target).mpr filled

theorem selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  ∀ a : {a : state.carrier // state.returned.graph.val (some a) none},
    (next.returned.graph.val (some (embed a.val)) none ↔ (state.assignment a).val<remaining.length+1) ∧
    ((state.assignment a).val=remaining.length+1 ↔ ¬ next.returned.graph.val (some (embed a.val)) none) ∧
    ((state.assignment a).val=remaining.length+1 → ∃ b : next.carrier,
      selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) b.val≠⟨1,by omega⟩ ∧
        next.returned.graph.val (some (embed a.val)) (some b)) := by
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

  intro next embed a
  have retained := selfcore_counted_M_original_shooter_tag_retained_exact h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val a
  have settled := selfcore_counted_M_settled_original_shooter_has_actual_current_shell_exit h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val a
  have bound := (state.assignment a).isLt
  refine ⟨retained,?_,settled⟩
  constructor
  · intro equal shot
    have earlier := retained.mp shot
    omega
  · intro absent
    by_cases same : (state.assignment a).val=remaining.length+1
    · exact same
    · have earlier : (state.assignment a).val<remaining.length+1 := by omega
      exact False.elim (absent (retained.mpr earlier))

end ReducibleFlow.Formal

