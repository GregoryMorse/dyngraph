module
public import FlatMarkedCanonicalReturnClass
public import RetainedForestSieve

@[expose] public section

/-! BOTH projection/recovery maps flatten the disjoint completed-core Strong
cohorts to the literal WHOLE return/remaining-Strong actual code class. -/
namespace ReducibleFlow.Formal
universe u

public abbrev fmmCohortCarrier {A : Type u} (_ : FiniteListing A) : Type u := A

public theorem fmmCohortSigmaExt {A B : Type u} {P : A → B → Prop} {Q : B → Prop}
    {one two : (a : A) × {b : {b // P a b} // Q b.val}}
    (first : one.1 = two.1) (second : one.2.val.val = two.2.val.val) : one = two := by
  cases one with
  | mk a b =>
    cases two with
    | mk x y =>
      dsimp only at first second
      cases first
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext second)))

noncomputable def flatMarkedLiteralCoreReturnListing
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u}
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (r : Other) :=
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation) (fun code =>
    (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (frame.physical (labels.forward (some r))) b → b = h) ∧
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))))

noncomputable def flatMarkedCoreReturnStrongCohortListing
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :=
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  subtypeListing population (fun code =>
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))))

public theorem fmmCohortZeroFootprint
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u}
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False) =
      (fun v => v = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical (labels.forward (some r))) := by
  funext v
  simp only [flatMarkedCanonicalReturnSelectedFootprint, and_false, exists_false, or_false]

noncomputable def flatMarkedCoreReturnCohortLabels
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) :
    LabelIso ((core : FlatMarkedReturnCoreCode Other r) ×
      fmmCohortCarrier (flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r core))
      (fmmCohortCarrier (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)) := by
  let cohort := flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r
  let literal := flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let ret := frame.physical (labels.forward (some r))
  let forward : ((core : FlatMarkedReturnCoreCode Other r) × fmmCohortCarrier (cohort core)) → fmmCohortCarrier literal := by
    intro value
    refine ⟨value.2.val.val, ?_, value.2.property⟩
    obtain ⟨bits, getter, rows⟩ := value.2.val.property
    have returnRows : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = ret)).avoids value.2.val.val :=
      Eq.mp (congrArg (fun forbidden => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids value.2.val.val)
        (fmmCohortZeroFootprint kg c vertices h allocation labels r value.1)) rows
    have returnClause := (flat_marked_canonical_WHOLE_literal_return_unique_full_core_fiber_iff kg c vertices h allocation
      interiors labels roots r value.2.val.val).mpr
      ⟨⟨value.1, bits.val⟩, getter, returnRows, fun other otherGetter =>
        flat_marked_actual_terminal_getter_full_core_cohorts_disjoint kg c vertices h allocation interiors labels roots r
          value.2.val.val other ⟨value.1, bits.val⟩ otherGetter getter⟩
    exact returnClause
  let backward : fmmCohortCarrier literal → ((core : FlatMarkedReturnCoreCode Other r) × fmmCohortCarrier (cohort core)) := by
    intro value
    have recovered := (flat_marked_canonical_WHOLE_literal_return_unique_full_core_fiber_iff kg c vertices h allocation
      interiors labels roots r value.val).mp value.property.1
    let core := Classical.choose recovered
    have clauses := Classical.choose_spec recovered
    have rows : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core.1 (fun _ => False))).avoids value.val :=
      Eq.mp (congrArg (fun forbidden => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids value.val)
        (fmmCohortZeroFootprint kg c vertices h allocation labels r core.1).symm) clauses.2.1
    exact ⟨core.1, ⟨⟨value.val, ⟨⟨core.2, fun _ impossible => False.elim impossible⟩, clauses.1, rows⟩⟩, value.property.2⟩⟩
  refine ⟨forward, backward, ?_, fun _ => rfl⟩
  intro value
  obtain ⟨firstBits, firstGetter, _⟩ := (backward (forward value)).2.val.property
  obtain ⟨secondBits, secondGetter, _⟩ := value.2.val.property
  have same := flat_marked_actual_terminal_getter_full_core_cohorts_disjoint kg c vertices h allocation interiors labels roots r
    value.2.val.val ⟨(backward (forward value)).1, firstBits.val⟩ ⟨value.1, secondBits.val⟩ firstGetter secondGetter
  have coreSame := congrArg Sigma.fst same
  apply fmmCohortSigmaExt
    (P := fun core code => ∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code)
    (Q := fun code => Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (fun v => v ≠ ret))) coreSame
  rfl

theorem flat_marked_core_return_cohort_projection_raw_code
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (value : (core : FlatMarkedReturnCoreCode Other r) ×
      fmmCohortCarrier (flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r core)) :
    ((flatMarkedCoreReturnCohortLabels kg c vertices h allocation interiors labels roots r).forward value).val = value.2.val.val := rfl

theorem flat_marked_core_return_WHOLE_literal_code_weighted_partition
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (weight : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code → Int) :
    ((flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r).elements.map (fun code => weight code.val)).sum =
      ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
        ((flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r core).elements.map
          (fun code => weight code.val.val)).sum)).sum := by
  let cores := flatMarkedReturnCoreCodeListing interiors r
  let cohort := flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r
  let literal := flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r
  let coordinates := flatMarkedCoreReturnCohortLabels kg c vertices h allocation interiors labels roots r
  have moved := weighted_sum_relabel_integer (sigmaListing cores cohort) literal coordinates
    (fun value => weight value.2.val.val) (fun value => weight value.val) (fun _ => rfl)
  exact moved.symm.trans (weighted_sigma_sum_integer cores cohort (fun value => weight value.2.val.val))

theorem standalone_valid_header_fmm_Is_core_rows_WHOLE_literal_return_Strong_code_models
    {CacheOther V Other : Type} (kg : List (Nat × Nat)) (nonempty : kg ≠ [])
    (c mult : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe + (mult : Int) *
        ((flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r).elements.map (fun code =>
          observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
            (frame.physical (labels.forward (some r)))))).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  have rows := standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_WHOLE_physical_cohorts kg nonempty c mult positive vertices h allocation
    interiors labels roots r cache cacheValid table state valid observe
  have all := flat_marked_core_return_WHOLE_literal_code_weighted_partition kg c vertices h allocation interiors labels roots r
    (fun code => observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (frame.physical (labels.forward (some r)))))
  exact ⟨rows.1.trans (congrArg (fun value => weightedTableObservation table observe + (mult : Int) * value) all.symm), rows.2⟩


end ReducibleFlow.Formal

