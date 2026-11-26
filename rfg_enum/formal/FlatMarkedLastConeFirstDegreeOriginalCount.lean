module
public import StandaloneValidHeaderFMMMLastRows

@[expose] public section

/-! WHOLE original multi-shell last-return graph degree/native source count with exact physical labels. -/
namespace ReducibleFlow.Formal
open Classical

public theorem lastFirstDegreeConstantSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_M_last_FIRST_degree_WHOLE_original_profile_graph_native_count
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest) ++ [(k,g)]) c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
      (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=t then
        observe (graphInDegree vertices graph.val.val.val r) else 0)).sum =
    ((flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 : Int) *
      (((FlatStrongNumber c * standaloneValidHeaderFMMMLastSource ((a,b)::(rest++[(k,g)])) c *
        (flatMarkedConePortalNative (1+a) t).toNat : Nat) : Int) *
          weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1 observe) := by
  let front := (a,b)::rest
  let kg := front++[(k,g)]
  let allocations := flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr front k g c interior
  let codes := fun allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
  let graphWeight := fun E : FlatStrongGraph V h =>
    if selectionSize vertices.elements (fun v => E.val x v)=t then observe (graphInDegree vertices E.val r) else 0
  let weight := fun value : (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) ×
      {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).Code //
        FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code)} =>
    graphWeight ((flatMarkedRecursiveFrameInterpreter kg c vertices h value.1.val).assemble value.2.val)
  let coefficient := ((FlatStrongNumber c * standaloneValidHeaderFMMMLastSource kg c *
    (flatMarkedConePortalNative (1+a) t).toNat : Nat) : Int) *
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1 observe
  have graphs := weighted_sum_relabel_integer
    (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c)
    (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior)
    (flatMarkedOriginalLastConeProfileLabels vertices h x r hx hr xr front k g c shape.2.1 interior)
    (fun graph => graphWeight graph.val.val) weight (fun graph =>
      congrArg graphWeight (flat_marked_original_last_cone_profile_labels_graph_preserved vertices h x r hx hr xr
        front k g c shape.2.1 interior graph).symm)
  have sigmaSum := weighted_sigma_sum_integer allocations codes weight
  have each : ∀ allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c,
      ((codes allocation).elements.map (fun code => weight ⟨allocation,code⟩)).sum = coefficient := by
    intro allocation
    have selected := weighted_subtype_sum_integer (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
      (fun code => graphWeight ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
    have actual := standalone_valid_header_fmm_M_last_skip_BOTH_loop_WHOLE_recursive_graph_count
      a b rest k g c t shape.2.1 interior vertices h r allocation.val allocation.property.2 cache valid observe
    have mark : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark=x :=
      (allocation.property.1 _).mp ((flat_marked_recursive_frame_first_portal vertices h a b c (rest++[(k,g)]) allocation.val _).mpr rfl)
    let rawWeight := fun (markVertex : V) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).Code) =>
      if selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val markVertex v)=t then
        if FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code) then
          observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r)
        else 0
      else 0
    have markSum := congrArg (fun markVertex =>
      ((flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements.map (rawWeight markVertex)).sum) mark
    have masks := congrArg List.sum (List.map_congr_left
      (l := (flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements)
      (f := fun code => if FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code) then
          graphWeight ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code) else 0)
      (g := rawWeight x) (fun code _ => by
        change (if FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code) then
          (if selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val x v)=t then
            observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r) else 0) else 0)=_
        by_cases live : FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code)
        <;> by_cases degree : selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val x v)=t
        <;> simp [rawWeight,live,degree]))
    let expandedWeight := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).Code =>
      if selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
          (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark v)=t then
        if (∀ dest, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r dest → dest=h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val (fun v => v≠r)) then
            observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r)
        else 0
      else 0
    have expanded : rawWeight (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark=expandedWeight := by
      funext code
      by_cases degree : selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
          (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark v)=t
      <;> by_cases live : (∀ dest, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r dest → dest=h) ∧
        Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val (fun v => v≠r))
      <;> simp [rawWeight,expandedWeight,FlatMarkedPhysicalReturnClauses,degree,live]
    have original : ((flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements.map
        (rawWeight (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark)).sum=coefficient := by
      rw [expanded]
      exact actual.trans (by simp only [coefficient,kg,front,List.cons_append])
    exact selected.trans (masks.trans (markSum.symm.trans original))
  have uniform := congrArg List.sum (List.map_congr_left (l := allocations.elements) (fun allocation _ => each allocation))
  have labelCount := flat_marked_last_cone_original_fixed_allocation_native_count vertices h x r hx hr xr front k g c interior shape
  have cardinality : allocations.elements.length =
      (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 := by
    rw [labelCount,Option.getD_some]
    exact (cardinality_from_listing ⟨allocations⟩ allocations).symm
  exact graphs.trans (sigmaSum.trans (by
    rw [uniform,lastFirstDegreeConstantSum,cardinality]
    simp only [coefficient,kg,front,List.cons_append]))

theorem standalone_valid_header_fmm_M_last_rows_WHOLE_original_FIRST_degree_graph_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest) ++ [(k,g)]) c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) 
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state) :
    weightedTableObservation (standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k)
      ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 * FlatStrongNumber c) (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
      (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=t then
        observe (graphInDegree vertices graph.val.val.val r) else 0)).sum ∧ StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k)
        ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 * FlatStrongNumber c) (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  let cone := (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1
  let labels := (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0
  have rows := standalone_valid_header_fmm_M_last_rows_query_native_models ((a,b)::(rest++[(k,g)])) c (1+k)
    (labels*FlatStrongNumber c) (by omega) cone table cache valid (fun key => if key.2.2=t then observe key.1 else 0)
  have lookup := standalone_valid_header_fmm_cone_degree_query_native_lookup (1+a) (by omega) state stateValid t
  have each : (fun q => weightedTableObservation cone (fun j => if j=t then observe q else 0)) =
      (fun q => observe q * flatMarkedConePortalNative (1+a) t) := by
    funext q
    unfold weightedTableObservation
    have weights : (fun entry : Nat × Int => entry.2*(if entry.1=t then observe q else 0)) =
        (fun entry => observe q*(entry.2*(if entry.1=t then 1 else 0))) := by
      funext entry
      by_cases same : entry.1=t <;> simp [same,Int.mul_comm]
    rw [weights,sum_map_mul_left_integer]
    change observe q*weightedTableLookup cone t=_
    rw [lookup]
  have product : weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1
      (fun q => observe q*flatMarkedConePortalNative (1+a) t) =
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1 observe * flatMarkedConePortalNative (1+a) t := by
    unfold weightedTableObservation
    simp only [← Int.mul_assoc]
    exact sum_map_mul_right_integer _ _ _
  rw [each,product] at rows
  have coneCount := flat_marked_cone_portal_all_positive_native_count a t
  have nonnegative : 0≤flatMarkedConePortalNative (1+a) t := by
    rw [Nat.add_comm] at coneCount
    rw [← coneCount]
    exact Int.natCast_nonneg _
  have cast : ((flatMarkedConePortalNative (1+a) t).toNat:Int)=flatMarkedConePortalNative (1+a) t :=
    Int.toNat_of_nonneg nonnegative
  have count := standalone_valid_header_fmm_M_last_FIRST_degree_WHOLE_original_profile_graph_native_count
    vertices h x r hx hr xr a b rest k g c t interior shape cache valid observe
  rw [Int.natCast_mul,Int.natCast_mul,cast] at count
  refine ⟨rows.1.trans ?_,rows.2⟩
  rw [count]
  simp only [Int.natCast_mul,labels,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

end ReducibleFlow.Formal

