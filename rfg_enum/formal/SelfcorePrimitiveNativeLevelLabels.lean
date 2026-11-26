module
public import SelfcorePhysicalBranchNativeDecoder

@[expose] public section

/-! Actual primitive M/Is graph records construct literal native level specs
and complete source-key shooter/target labels. FULL native coordinates are
retained; reduced q and nonreturn t are lossless explicit source getters. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePrimitiveMNativeLevel {Q : Type} (h child returned : Q)
    (childDifferent : child≠h) (returnDifferent : h≠returned) (returnNotChild : returned≠child)
    (graph : FlatMarkedWholeIsGraph Q h child returned) :
    LevelMarkedFlatGraph Q h (fun q => q=child) (some returned) := by
  refine ⟨graph.val.val.val,?_,?_,graph.val.val.property.1,graph.val.val.property.2.1,
    graph.val.val.property.2.2,?_,?_⟩
  · intro q marked; exact marked ▸ childDifferent
  · intro r same
    have equal := Option.some.inj same
    subst r
    exact ⟨returnDifferent,returnNotChild⟩
  · intro q marked; exact marked.symm ▸ graph.val.property
  · intro r same
    have equal := Option.some.inj same
    subst r
    refine ⟨graph.property.2,?_⟩
    obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit (S := fun a => a=returned) (t := returned) (h := h)
      graph.val.val.property.1 rfl returnDifferent
    have direct : graph.val.val.val returned h := by
      have entryEdge : graph.val.val.val returned b := by simpa only [member] using edge
      have target : b = h := graph.property.1 b entryEdge
      exact (congrArg (graph.val.val.val returned) target).mp entryEdge
    intro b
    exact ⟨graph.property.1 b,fun same => same.symm ▸ direct⟩

theorem selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
    {Q : Type} (targets : FiniteListing Q) (outer : Q → Q → Prop) (child returned : Q) :
    flatMarkedPhysicalMSourceKey targets outer child returned=
      ((selfcoreMHistogramRows targets outer child returned).elements.length,
        bitValue (levelActualReturnShot outer (some returned) child),
        (selfcoreTowerExitTargetListing targets outer (some returned) child).elements.length) := by
  have shooters := selfcore_M_histogram_row_count_exact_source_q targets outer child returned
  have slotCount := selection_size_listing targets (fun r => outer child r ∧ some returned≠some r)
  have predicate : (fun r => outer child r ∧ some returned≠some r)=
      (fun r => some returned≠some r ∧ outer child r) := by
    funext r; exact propext and_comm
  have targetsCount : (selfcoreTowerExitTargetListing targets outer (some returned) child).elements.length=
      levelActualNonReturnDegree targets outer (some returned) child :=
    slotCount.trans (congrArg (selectionSize targets.elements) predicate)
  have shot : levelActualReturnShot outer (some returned) child=decide (outer child returned) := by
    simp [levelActualReturnShot]
  have split := level_actual_out_degree_split targets outer (some returned) child
  rw [shot] at split
  have key : flatMarkedPhysicalMSourceKey targets outer child returned=
      (graphInDegree targets outer returned-bitValue (decide (outer child returned)),bitValue (decide (outer child returned)),
        selectionSize targets.elements (fun r => outer child r)-bitValue (decide (outer child returned))) := rfl
  rw [key] at shooters ⊢
  apply Prod.ext
  · exact shooters.symm
  · apply Prod.ext
    · exact congrArg bitValue shot.symm
    · rw [targetsCount]
      change selectionSize targets.elements (fun r => outer child r)=
        levelActualNonReturnDegree targets outer (some returned) child+bitValue (decide (outer child returned)) at split
      change selectionSize targets.elements (fun r => outer child r)-bitValue (decide (outer child returned))=
        levelActualNonReturnDegree targets outer (some returned) child
      omega

noncomputable def selfcorePrimitiveMCurrentShooterLabels {Q : Type} (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (child returned : Q) :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1)
      {q : Q // q≠child ∧ outer q returned} :=
  equalSizeLabelIso (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).1)
    (selfcoreMHistogramRows targets outer child returned)
    ((fin_listing_length _).trans (selfcore_M_histogram_row_count_exact_source_q targets outer child returned).symm)

noncomputable def selfcorePrimitiveMOutgoingTargetLabels {Q : Type} (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (child returned : Q) :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).2.2)
      (SelfcoreTowerExitTarget outer (some returned) child) := by
  have key := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates targets outer child returned
  have size := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.2) key
  exact equalSizeLabelIso (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).2.2)
    (selfcoreTowerExitTargetListing targets outer (some returned) child) ((fin_listing_length _).trans size)

theorem selfcore_primitive_M_labels_ALL_actual_shooters_and_outgoing_targets
    {Q : Type} (targets : FiniteListing Q) (outer : Q → Q → Prop) (child returned : Q) :
    (∀ q,((selfcorePrimitiveMCurrentShooterLabels targets outer child returned).forward q).val≠child ∧
      outer ((selfcorePrimitiveMCurrentShooterLabels targets outer child returned).forward q).val returned) ∧
    (∀ target,outer child ((selfcorePrimitiveMOutgoingTargetLabels targets outer child returned).forward target).val ∧
      ((selfcorePrimitiveMOutgoingTargetLabels targets outer child returned).forward target).val≠returned) := by
  constructor
  · intro q; exact ((selfcorePrimitiveMCurrentShooterLabels targets outer child returned).forward q).property
  · intro target
    have actual := ((selfcorePrimitiveMOutgoingTargetLabels targets outer child returned).forward target).property
    exact ⟨actual.1,fun same => actual.2 (congrArg some same.symm)⟩

noncomputable def selfcorePrimitiveANativeLevel {Q : Type} (h child : Q)
    (childDifferent : child≠h) (graph : FlatMarkedWholeValidGraph Q h child) :
    LevelMarkedFlatGraph Q h (fun q => q=child) none := by
  refine ⟨graph.val.val,?_,?_,graph.val.property.1,graph.val.property.2.1,
    graph.val.property.2.2,?_,?_⟩
  · intro q marked; exact marked ▸ childDifferent
  · intro r impossible; cases impossible
  · intro q marked; exact marked.symm ▸ graph.property
  · intro r impossible; cases impossible

theorem selfcore_primitive_A_outgoing_target_count_exact_FULL_T
    {Q : Type} (targets : FiniteListing Q) (outer : Q → Q → Prop) (child : Q) :
    (selfcoreTowerExitTargetListing targets outer none child).elements.length=
      selectionSize targets.elements (fun r => outer child r) := by
  have counted := selection_size_listing targets (fun r => outer child r ∧ (none : Option Q)≠some r)
  have predicate : (fun r => outer child r ∧ (none : Option Q)≠some r)=(fun r => outer child r) := by
    funext r; simp
  exact counted.trans (congrArg (selectionSize targets.elements) predicate)

noncomputable def selfcorePrimitiveAOutgoingTargetLabels {Q : Type}
    (targets : FiniteListing Q) (outer : Q → Q → Prop) (child : Q) :
    LabelIso (Fin (selectionSize targets.elements (fun r => outer child r)))
      (SelfcoreTowerExitTarget outer none child) :=
  equalSizeLabelIso (finListing _) (selfcoreTowerExitTargetListing targets outer none child)
    ((fin_listing_length _).trans (selfcore_primitive_A_outgoing_target_count_exact_FULL_T targets outer child).symm)

noncomputable def selfcorePrimitiveIsFullShooterLabels {Q : Type}
    (targets : FiniteListing Q) (outer : Q → Q → Prop) (returned : Q) :
    LabelIso (Fin (graphInDegree targets outer returned)) {q : Q // outer q returned} :=
  equalSizeLabelIso (finListing _) (selfcoreIsHistogramRows targets outer returned)
    ((fin_listing_length _).trans (selfcore_Is_histogram_row_count_exact_FULL_Q targets outer returned).symm)

theorem selfcore_primitive_A_Is_labels_ALL_actual_targets_FULL_shooters
    {Q : Type} (targets : FiniteListing Q) (outer : Q → Q → Prop) (child returned : Q) :
    (∀ target,outer child ((selfcorePrimitiveAOutgoingTargetLabels targets outer child).forward target).val) ∧
    (∀ q,outer ((selfcorePrimitiveIsFullShooterLabels targets outer returned).forward q).val returned) := by
  exact ⟨fun target => ((selfcorePrimitiveAOutgoingTargetLabels targets outer child).forward target).property.1,
    fun q => ((selfcorePrimitiveIsFullShooterLabels targets outer returned).forward q).property⟩

end ReducibleFlow.Formal

