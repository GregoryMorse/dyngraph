module
public import FlatMarkedFirstDegreeSelectedSource
public import StandaloneValidHeaderFMMReturnCompletion
public import StandaloneValidHeaderFMMConeDegree

@[expose] public section

/-! Physical return deletion and the literal skipcone0 completion, refined by first-mark degree. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public abbrev firstDegreeRemainingCarrier {A : Type u} (_ : FiniteListing A) := A

theorem flat_marked_canonical_FIRST_degree_WHOLE_remaining_Strong_signed_source_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let ro := graphMonopolyCount interiors core.1.val.val r
    (finiteCardinality ⟨subtypeListing population (fun code =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int) =
      IntPrefixSum (ro + 1) (fun j => (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1 - (j : Int)) true * (flatMarkedConePortalNative (1+k) t).toNat : Nat) : Int)) := by
  let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  have same : (fun code : firstDegreeRemainingCarrier population =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r))))) =
      (fun code => ¬ SomeHit (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements
        (flatMarkedCanonicalUnsavedEvent ((k,g)::rest) c vertices h allocation labels r core code.val)) := by
    funext code
    exact propext (flat_marked_canonical_WHOLE_remaining_Strong_ACTUAL_avoidance_iff ((k,g)::rest) c vertices h allocation
      interiors labels roots r core ⟨code.val, code.property.1⟩)
  have counts := congrArg (fun predicate : firstDegreeRemainingCarrier population → Prop =>
    finiteCardinality ⟨subtypeListing population predicate⟩) same
  exact (congrArg (fun count : Nat => (count : Int)) counts).trans
    (flat_marked_canonical_FIRST_degree_ACTUAL_unsaved_avoidance_signed_binomial_source_count k g rest c t positive vertices h allocation
      interiors labels roots r core)

theorem standalone_valid_header_fmm_skip_completion_FIRST_degree_WHOLE_remaining_Strong_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c (graphMonopolyCount interiors core.1.val.val r) true * (flatMarkedConePortalNative (1+k) t).toNat =
      (finiteCardinality ⟨subtypeListing population (fun code =>
        Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
          (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int) := by
  let ro := graphMonopolyCount interiors core.1.val.val r
  have correction : ∀ j : Nat, (if c = 2 then (standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-2 - (j : Int)) true : Int) else 0) = 0 := by
    intro j
    by_cases two : c = 2
    · rw [ite_eq_left two, two, standalone_valid_header_fmm_c2_entry_exclusion_zero ((k,g)::rest) (by simp) j true]
      rfl
    · exact ite_eq_right two
  have terms : ∀ j, standaloneValidHeaderFMMReturnCompletionTerm ((k,g)::rest) c ro j true * (flatMarkedConePortalNative (1+k) t).toNat =
      (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1 - (j : Int)) true * (flatMarkedConePortalNative (1+k) t).toNat : Nat) : Int) := by
    intro j
    unfold standaloneValidHeaderFMMReturnCompletionTerm
    rw [correction j, Int.sub_zero, Int.natCast_mul, Int.natCast_mul, Int.mul_comm (AlternatingSign j) (Binomial ro j : Int)]
    simp only [Int.mul_assoc]
  have exactSource := congrArg (IntPrefixSum (ro + 1)) (funext terms)
  unfold standaloneValidHeaderFMMReturnCompletionSource
  rw [← int_prefix_sum_mul_right]
  exact exactSource.trans (flat_marked_canonical_FIRST_degree_WHOLE_remaining_Strong_signed_source_count k g rest c t positive vertices h allocation
    interiors labels roots r core).symm


theorem standalone_valid_header_fmm_cone_THEN_skip_completion_FIRST_degree_WHOLE_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
    let completed := standaloneValidHeaderFMMReturnCompletionQuery ((k,g)::rest) c
      (graphMonopolyCount interiors core.1.val.val r) true coned.2
    (completed.1 * weightedTableLookup coned.1 t =
      (finiteCardinality ⟨subtypeListing population (fun code =>
        Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
          (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int)) ∧
      StandaloneValidHeaderFMMSSDCacheModels completed.2 := by
  have coned := standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)
  have completed := standalone_valid_header_fmm_return_completion_query_models ((k,g)::rest) c
    (graphMonopolyCount interiors core.1.val.val r) true
    (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2 coned.2.2
  refine ⟨?_, completed.2⟩
  rw [completed.1, standalone_valid_header_fmm_cone_degree_query_native_lookup (1+k) (by omega) state valid t]
  have coneCount := flat_marked_cone_portal_all_positive_native_count k t
  have nonnegative : 0 ≤ flatMarkedConePortalNative (1+k) t := by
    rw [Nat.add_comm] at coneCount
    rw [← coneCount]
    exact Int.natCast_nonneg _
  have cast : ((flatMarkedConePortalNative (1+k) t).toNat : Int) = flatMarkedConePortalNative (1+k) t :=
    Int.toNat_of_nonneg nonnegative
  rw [← cast]
  exact standalone_valid_header_fmm_skip_completion_FIRST_degree_WHOLE_remaining_Strong_count
    k g rest c t positive vertices h allocation interiors labels roots r core

end ReducibleFlow.Formal

