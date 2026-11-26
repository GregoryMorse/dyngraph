module
public import FlatMarkedCanonicalFullReturnKey
public import StandaloneValidHeaderFMMEntryBoundary
public import StandaloneLabeledCfgOperators

@[expose] public section

/-! Literal Is/M core-return completion loop: increasing j, first delta=-1-j
query, then the c=2 delta=-2-j subtraction query, both through actual caches.
Signed subtraction is in Int. No Is/M whole-table closure is inferred here. -/
namespace ReducibleFlow.Formal
universe u

public abbrev fmmCompletionListingCarrier {A : Type u} (_ : FiniteListing A) : Type u := A

def standaloneValidHeaderFMMReturnCompletionTerm (kg : List (Nat × Nat)) (c ro j : Nat)
    (skip : Bool) : Int :=
  AlternatingSign j * (Binomial ro j : Int) * (2 ^ (ro - j) : Nat) *
    ((standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) skip : Int) -
      if c = 2 then (standaloneValidHeaderFMMShellSource kg c (-2 - (j : Int)) skip : Int) else 0)

def standaloneValidHeaderFMMReturnCompletionTermQuery (kg : List (Nat × Nat)) (c ro j : Nat)
    (skip : Bool) (state : StandaloneValidHeaderFMMSSDState) : Int × StandaloneValidHeaderFMMSSDState :=
  let first := standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) skip state
  let correction := if c = 2 then
    let second := standaloneValidHeaderFMMShellQuery kg c (-2 - (j : Int)) skip first.2
    ((second.1 : Int), second.2)
    else ((0 : Int), first.2)
  (AlternatingSign j * (Binomial ro j : Int) * (2 ^ (ro - j) : Nat) *
    ((first.1 : Int) - correction.1), correction.2)

theorem standalone_valid_header_fmm_return_completion_term_query_models
    (kg : List (Nat × Nat)) (c ro j : Nat) (skip : Bool)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state).1 =
      standaloneValidHeaderFMMReturnCompletionTerm kg c ro j skip ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state).2 := by
  have first := standalone_valid_header_fmm_shell_query_models kg c (-1 - (j : Int)) skip state valid
  by_cases two : c = 2
  · have second := standalone_valid_header_fmm_shell_query_models kg c (-2 - (j : Int)) skip
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) skip state).2 first.2
    simp only [standaloneValidHeaderFMMReturnCompletionTermQuery, standaloneValidHeaderFMMReturnCompletionTerm,
      ite_eq_left two]
    rw [first.1, second.1]
    exact ⟨rfl, second.2⟩
  · simp only [standaloneValidHeaderFMMReturnCompletionTermQuery, standaloneValidHeaderFMMReturnCompletionTerm,
      ite_eq_right two]
    rw [first.1]
    exact ⟨rfl, first.2⟩

def standaloneValidHeaderFMMReturnCompletionLoop (kg : List (Nat × Nat)) (c ro : Nat)
    (skip : Bool) : List Nat → Int → StandaloneValidHeaderFMMSSDState → Int × StandaloneValidHeaderFMMSSDState
  | [], w, state => (w, state)
  | j :: rest, w, state =>
    let term := standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state
    standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip rest (w + term.1) term.2

theorem standalone_valid_header_fmm_return_completion_loop_models
    (kg : List (Nat × Nat)) (c ro : Nat) (skip : Bool) (js : List Nat)
    (w : Int) (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip js w state).1 =
      w + (js.map (fun j => standaloneValidHeaderFMMReturnCompletionTerm kg c ro j skip)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip js w state).2 := by
  induction js generalizing w state with
  | nil => exact ⟨(Int.add_zero w).symm, valid⟩
  | cons j rest ih =>
    have term := standalone_valid_header_fmm_return_completion_term_query_models kg c ro j skip state valid
    have tail := ih (w + (standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state).1)
      (standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state).2 term.2
    change _ = w + (standaloneValidHeaderFMMReturnCompletionTerm kg c ro j skip +
      (rest.map (fun j => standaloneValidHeaderFMMReturnCompletionTerm kg c ro j skip)).sum) ∧ _
    refine ⟨tail.1.trans ?_, tail.2⟩
    rw [term.1, Int.add_assoc]

def standaloneValidHeaderFMMReturnCompletionSource (kg : List (Nat × Nat)) (c ro : Nat)
    (skip : Bool) : Int :=
  IntPrefixSum (ro + 1) (fun j => standaloneValidHeaderFMMReturnCompletionTerm kg c ro j skip)

def standaloneValidHeaderFMMReturnCompletionQuery (kg : List (Nat × Nat)) (c ro : Nat)
    (skip : Bool) (state : StandaloneValidHeaderFMMSSDState) : Int × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip (List.range (ro + 1)) 0 state

theorem standalone_valid_header_fmm_return_completion_query_models
    (kg : List (Nat × Nat)) (c ro : Nat) (skip : Bool)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMReturnCompletionQuery kg c ro skip state).1 =
      standaloneValidHeaderFMMReturnCompletionSource kg c ro skip ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMReturnCompletionQuery kg c ro skip state).2 := by
  have queried := standalone_valid_header_fmm_return_completion_loop_models kg c ro skip
    (List.range (ro + 1)) 0 state valid
  rw [Int.zero_add, ← standalone_cfg_prefix_as_range] at queried
  exact queried

theorem standalone_valid_header_fmm_return_completion_source_WHOLE_remaining_Strong_count
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    standaloneValidHeaderFMMReturnCompletionSource kg c (graphMonopolyCount interiors core.1.val.val r) false =
      (finiteCardinality ⟨subtypeListing population (fun code =>
        Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
          (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int) := by
  let ro := graphMonopolyCount interiors core.1.val.val r
  have correction : ∀ j : Nat, (if c = 2 then (standaloneValidHeaderFMMShellSource kg c (-2 - (j : Int)) false : Int) else 0) = 0 := by
    intro j
    by_cases two : c = 2
    · rw [ite_eq_left two, two, standalone_valid_header_fmm_c2_entry_exclusion_zero kg nonempty j false]
      rfl
    · exact ite_eq_right two
  have terms : ∀ j, standaloneValidHeaderFMMReturnCompletionTerm kg c ro j false =
      (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false : Nat) : Int) := by
    intro j
    unfold standaloneValidHeaderFMMReturnCompletionTerm
    rw [correction j, Int.sub_zero, Int.natCast_mul, Int.mul_comm (AlternatingSign j) (Binomial ro j : Int)]
    simp only [Int.mul_assoc]
  have exactSource := congrArg (IntPrefixSum (ro + 1)) (funext terms)
  exact exactSource.trans (flat_marked_canonical_WHOLE_remaining_Strong_signed_binomial_source_count kg c positive vertices h allocation
    interiors labels roots r core).symm

theorem standalone_valid_header_fmm_return_completion_query_WHOLE_remaining_Strong_count
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    ((standaloneValidHeaderFMMReturnCompletionQuery kg c (graphMonopolyCount interiors core.1.val.val r) false state).1 =
      (finiteCardinality ⟨subtypeListing population (fun code =>
        Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
          (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int)) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMReturnCompletionQuery kg c (graphMonopolyCount interiors core.1.val.val r) false state).2 := by
  have queried := standalone_valid_header_fmm_return_completion_query_models kg c
    (graphMonopolyCount interiors core.1.val.val r) false state valid
  exact ⟨queried.1.trans (standalone_valid_header_fmm_return_completion_source_WHOLE_remaining_Strong_count kg nonempty c positive
    vertices h allocation interiors labels roots r core), queried.2⟩

theorem standalone_valid_header_fmm_return_completion_WHOLE_physical_FULL_q_observation
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (observe : Nat → Int) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let strong := subtypeListing population (fun code =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r)))))
    (strong.elements.map (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r)))))).sum =
      observe (flatMarkedReturnCoreCodeKey interiors r core).1 *
        standaloneValidHeaderFMMReturnCompletionSource kg c (flatMarkedReturnCoreCodeKey interiors r core).2 false := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let strong := subtypeListing population (fun code =>
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))))
  have keys : ∀ code : fmmCompletionListingCarrier strong, graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r))) = (flatMarkedReturnCoreCodeKey interiors r core).1 := by
    intro code
    obtain ⟨bits, getter, _⟩ := code.val.property
    exact flat_marked_canonical_WHOLE_return_FULL_q_FSP1_key kg c vertices h allocation interiors labels roots r core bits.val
      code.val.val getter
  have constant : (strong.elements.map (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r)))))) =
      strong.elements.map (fun _ => observe (flatMarkedReturnCoreCodeKey interiors r core).1) :=
    List.map_congr_left (fun code _ => congrArg observe (keys code))
  have summed := congrArg List.sum constant
  have count := standalone_valid_header_fmm_return_completion_source_WHOLE_remaining_Strong_count kg nonempty c positive
    vertices h allocation interiors labels roots r core
  exact summed.trans ((finite_listing_constant_integer strong _).trans
    (congrArg (fun value => observe (flatMarkedReturnCoreCodeKey interiors r core).1 * value) count.symm))

end ReducibleFlow.Formal


