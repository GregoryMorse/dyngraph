module
public import FlatMarkedActualSingleMCount
public import FlatMarkedLastConeOriginalGraphCount

@[expose] public section

/-! Whole original singleton-profile refined M count, including the exact
fixed h/x/r physical label-allocation sum. No fixed-frame substitute is used. -/
namespace ReducibleFlow.Formal
open Classical

public theorem originalSingleMConstantSum {A : Type} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int)*value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_single_M_WHOLE_original_profile_native_count
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (k g c : Nat) (interior : 1 ≤ k) (shape : FlatMarkedLiteralShape vertices.elements.length [(k,g)] c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements.map (fun graph =>
      observe (flatMarkedSingleMGraphSourceKey vertices graph.val.val.val x r))).sum =
      ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups [] k g c)).getD 0 : Int) *
        ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2^c-(if g=0 then 1 else 0)) : Nat) *
          weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (1+k) cache).1 observe) := by
  let allocations := flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr [] k g c interior
  let codes := fun allocation : FlatMarkedLastConeFixedAllocation vertices h x r [] k g c =>
    subtypeListing (flatMarkedRecursiveCodeListing [(k,g)] c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).assemble code))
  let weight := fun value : (allocation : FlatMarkedLastConeFixedAllocation vertices h x r [] k g c) ×
      {code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).Code //
        FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).assemble code)} =>
    observe (flatMarkedSingleMGraphSourceKey vertices
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h value.1.val).assemble value.2.val).val x r)
  let coefficient := (FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2^c-(if g=0 then 1 else 0)) : Nat) *
    weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (1+k) cache).1 observe
  have graphs := weighted_sum_relabel_integer
    (flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c)
    (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr [] k g c interior)
    (flatMarkedOriginalLastConeProfileLabels vertices h x r hx hr xr [] k g c shape.2.1 interior)
    (fun graph => observe (flatMarkedSingleMGraphSourceKey vertices graph.val.val.val x r)) weight (fun graph => by
      have same := flat_marked_original_last_cone_profile_labels_graph_preserved vertices h x r hx hr xr
        [] k g c shape.2.1 interior graph
      exact congrArg (fun E : FlatStrongGraph V h => observe (flatMarkedSingleMGraphSourceKey vertices E.val x r)) same.symm)
  have sigmaSum := weighted_sigma_sum_integer allocations codes weight
  have each : ∀ allocation : FlatMarkedLastConeFixedAllocation vertices h x r [] k g c,
      ((codes allocation).elements.map (fun code => weight ⟨allocation,code⟩)).sum = coefficient := by
    intro allocation
    have tagged : allocation.val.tag r = some 1 := by simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using allocation.property.2
    let point : FlatMarkedAllocationCone allocation.val.tag := ⟨r,Or.inr tagged⟩
    have different : flatMarkedFramePortal allocation.val (flat_marked_single_frame_portal_tag allocation.val) ≠ point := by
      intro same
      have equal := congrArg (fun v => allocation.val.tag v.val) same
      have root := (flat_marked_single_frame_portal_tag allocation.val _).mpr rfl
      rw [root,tagged] at equal
      cases equal
    have marked : flatMarkedSingleFramePortal allocation.val = x :=
      (allocation.property.1 _).mp ((flat_marked_single_frame_portal_tag allocation.val _).mpr rfl)
    let actual := flatMarkedActualSingleSavedCodeListing vertices h k g c allocation.val point different
    let identity : LabelIso {code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).Code //
        FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).assemble code)}
        (FlatMarkedActualSingleSavedCode vertices h k g c allocation.val point) :=
      ⟨fun code => ⟨code.val,code.property⟩,fun code => ⟨code.val,code.property⟩,fun _ => rfl,fun _ => rfl⟩
    have moved := weighted_sum_relabel_integer (codes allocation) actual identity
      (fun code => weight ⟨allocation,code⟩)
      (fun code => observe (flatMarkedSingleMGraphSourceKey vertices
        ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation.val).assemble code.val).val
        (flatMarkedSingleFramePortal allocation.val) point.val)) (fun code => by rw [marked])
    have counted := standalone_valid_header_fmm_actual_single_M_WHOLE_native_count vertices h k g c
      shape.2.1 interior allocation.val point different cache valid observe
    exact moved.trans counted
  have uniform := congrArg List.sum (List.map_congr_left (l := allocations.elements) (fun allocation _ => each allocation))
  have labelCount := flat_marked_last_cone_original_fixed_allocation_native_count vertices h x r hx hr xr [] k g c interior shape
  have cardinality : allocations.elements.length =
      (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups [] k g c)).getD 0 := by
    rw [labelCount,Option.getD_some]
    exact (cardinality_from_listing ⟨allocations⟩ allocations).symm
  exact graphs.trans (sigmaSum.trans (by rw [uniform,originalSingleMConstantSum,cardinality]))

end ReducibleFlow.Formal

