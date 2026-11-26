module
public import SelfcorePhysicalReverseCodes

@[expose] public section

/-! The expanded FULL physical return row set is the disjoint union of
non-child native return shooters and retained child shooters. This is the
actual coordinate bridge for the source M key, not a q redefinition. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

theorem selfcore_tower_FULL_physical_return_row_exact_above
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (returned : Q)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn (some returned))
    (matrices : SelfcoreTowerExitMatrices frame) (loopless : Loopless outer)
    (singleton : ∀ a,label a=returned → a=entry returned) (a : V) :
    selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices a (entry returned) ↔
      frame.above (label a) ⟨a,rfl⟩ := by
  have actual := selfcore_independent_tower_ancestor_shots_physical_recovery vertices entryIn frame matrices loopless
    (label a) ⟨a,rfl⟩
  constructor
  · intro edge
    have different : label a≠returned := by
      intro same
      have equal := singleton a same
      have noLoop := single_entry_inflation_loopless
        (selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)) (entry returned)
      exact noLoop (equal ▸ edge)
    exact actual.mp ⟨returned,rfl,different,edge⟩
  · intro above
    obtain ⟨r,same,_,edge⟩ := actual.mpr above
    have equal := Option.some.inj same
    exact equal.symm ▸ edge

noncomputable def selfcoreNativeExpandedReturnRowLabels
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (returned child : Q)
    (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer (some returned) child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (matrices : SelfcoreTowerExitMatrices
      (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard)) :
    LabelIso (Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val})
      {a : V // selfcoreTowerMatrixAssembledRelation vertices entryIn
        (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard) matrices a (entry returned)} := by
  let frame := selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard
  let E := selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices
  have shot : ∀ a,E a (entry returned) ↔ frame.above (label a) ⟨a,rfl⟩ :=
    fun a => selfcore_tower_FULL_physical_return_row_exact_above vertices entryIn returned frame matrices loopless
      (singleton returned (Ne.symm different)) a
  have flags : ∀ a,frame.above (label a) ⟨a,rfl⟩ ↔
      (if label a=child then above a else outer (label a) returned) := by
    intro a
    by_cases member : label a=child
    · simp only [frame,selfcoreIndependentOneChildFrame,ite_eq_left member]
    · simp only [frame,selfcoreIndependentOneChildFrame,ite_eq_right member,Option.some.injEq]
      simp
  let forward : Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val} → {a : V // E a (entry returned)}
    | .inl q => ⟨entry q.val,(shot _).mpr ((flags _).mpr (by
        rw [entryIn q.val,ite_eq_right q.property.1]
        exact q.property.2))⟩
    | .inr a => ⟨a.val.val,(shot _).mpr ((flags _).mpr (by
        rw [ite_eq_left a.val.property]
        exact a.property))⟩
  let backward : {a : V // E a (entry returned)} → Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val} := fun a =>
    if member : label a.val=child then
      .inr ⟨⟨a.val,member⟩,by simpa only [ite_eq_left member] using (flags a.val).mp ((shot a.val).mp a.property)⟩
    else .inl ⟨label a.val,member,by simpa only [ite_eq_right member] using (flags a.val).mp ((shot a.val).mp a.property)⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro code
    cases code with
    | inl q =>
      have member : label (entry q.val)≠child := by simpa only [entryIn] using q.property.1
      simp only [forward,backward,dite_eq_right member]
      apply congrArg Sum.inl
      apply Subtype.ext
      exact entryIn q.val
    | inr a =>
      simp only [forward,backward,dite_eq_left a.val.property]
  · intro a
    by_cases member : label a.val=child
    · simp only [backward,dite_eq_left member,forward]
      apply Subtype.ext; rfl
    · simp only [backward,dite_eq_right member,forward]
      apply Subtype.ext
      exact (singleton (label a.val) member a.val rfl).symm

theorem selfcore_native_expanded_FULL_Q_exact_current_M_plus_retained_child
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q) (returned child : Q)
    (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer (some returned) child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (matrices : SelfcoreTowerExitMatrices
      (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard)) :
    graphInDegree vertices (selfcoreTowerMatrixAssembledRelation vertices entryIn
      (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard) matrices) (entry returned)=
      graphInDegree targets outer returned-bitValue (decide (outer child returned))+
        selectionSize (subtypeListing vertices (fun a => label a=child)).elements (fun a => above a.val) := by
  let frame := selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard
  let E := selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices
  let current := subtypeListing targets (fun q => q≠child ∧ outer q returned)
  let retained := subtypeListing (subtypeListing vertices (fun a => label a=child)) (fun a => above a.val)
  let physical := subtypeListing vertices (fun a => E a (entry returned))
  let labels := selfcoreNativeExpandedReturnRowLabels vertices entryIn returned child different loopless singleton childGraph above eligible guard matrices
  have joined := bijection_listing_length (sumListing current retained) physical
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have total : current.elements.length+retained.elements.length=physical.elements.length := by
    simpa only [sumListing,List.length_append,List.length_map] using joined
  have currentCount := selection_size_listing targets (fun q => q≠child ∧ outer q returned)
  have retainedCount := selection_size_listing (subtypeListing vertices (fun a => label a=child)) (fun a => above a.val)
  have physicalCount := selection_size_listing vertices (fun a => E a (entry returned))
  have partition := selection_size_test_partition targets.elements (fun q => outer q returned) (fun q => q=child)
  rw [selection_size_at_point] at partition
  change graphInDegree targets outer returned=selectionSize targets.elements (fun q => q≠child ∧ outer q returned)+
    bitValue (decide (outer child returned)) at partition
  change current.elements.length=selectionSize targets.elements (fun q => q≠child ∧ outer q returned) at currentCount
  change retained.elements.length=selectionSize (subtypeListing vertices (fun a => label a=child)).elements (fun a => above a.val) at retainedCount
  change physical.elements.length=graphInDegree vertices E (entry returned) at physicalCount
  change graphInDegree vertices E (entry returned)=_
  omega

end ReducibleFlow.Formal

