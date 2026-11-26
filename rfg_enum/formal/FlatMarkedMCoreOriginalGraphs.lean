module
public import FlatMarkedMCorePhysicalLabels
public import FlatMarkedActualReturnPartition

@[expose] public section

/-! Complete original core-return profile graph count at every first-mark degree. -/
namespace ReducibleFlow.Formal
open Classical
public abbrev mCoreGraphCarrier {A : Type} (_ : FiniteListing A) := A

theorem flat_marked_original_M_core_FIRST_degree_profile_graph_weighted_count
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (core : 2 ≤ c) (observe : Nat → Int) :
    ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
      (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum =
      ((flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) (by simp) c core).elements.map
        (fun allocation => flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)).sum := by
  let kg := (k,g)::rest
  let allocations := flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg (by simp [kg]) c core
  let codes := fun allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
  let graphs := flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c
  let labels := flatMarkedOriginalReturnProfileLabels vertices h x r hx hr xr k g rest c core
  let degree := fun (graph : FlatStrongGraph V h) => selectionSize vertices.elements (fun v => graph.val x v)
  let weight := fun value : (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) ×
      mCoreGraphCarrier (codes allocation) =>
        if degree ((flatMarkedRecursiveFrameInterpreter kg c vertices h value.1.val).assemble value.2.val)=t then
          observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h value.1.val).assemble value.2.val).val r)
        else 0
  have restricted := weighted_subtype_sum_integer graphs (fun graph => degree graph.val.val=t)
    (fun graph => observe (graphInDegree vertices graph.val.val.val r))
  have moved := weighted_sum_relabel_integer graphs (sigmaListing allocations codes) labels
    (fun graph => if degree graph.val.val=t then observe (graphInDegree vertices graph.val.val.val r) else 0)
    weight (fun graph => congrArg (fun E : FlatStrongGraph V h =>
      if degree E=t then observe (graphInDegree vertices E.val r) else 0)
        (flat_marked_original_return_profile_labels_graph_preserved vertices h x r hx hr xr k g rest c core graph).symm)
  have nested := weighted_sigma_sum_integer allocations codes weight
  have inner : (allocations.elements.map (fun allocation =>
      ((codes allocation).elements.map (fun code => weight ⟨allocation, code⟩)).sum)).sum =
      (allocations.elements.map (fun allocation => flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allocation _
    exact (weighted_subtype_sum_integer (codes allocation)
      (fun code => degree ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val)=t)
      (fun code => observe (graphInDegree vertices
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val).val r))).symm
  exact restricted.trans (moved.trans (nested.trans inner))

theorem standalone_valid_header_fmm_M_core_rows_WHOLE_original_profile_graph_models
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (core : 2 ≤ c)
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2).1 (fun key => if key.2.2=t then observe key.1 else 0) =
      weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) +
        ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
          (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)).elements.map
            (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1 (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2).2 := by
  have rows := standalone_valid_header_fmm_M_core_rows_actual_label_native_models
    k g rest c t core vertices h x r hx hr xr shape cache cacheValid table state valid observe
  have graphs := flat_marked_original_M_core_FIRST_degree_profile_graph_weighted_count
    vertices h x r hx hr xr k g rest c t core observe
  exact ⟨rows.1.trans (congrArg (fun total =>
    weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+total) graphs.symm),rows.2⟩

def standaloneValidHeaderFMMMCoreShapeQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSSDState :=
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  if 2≤c then standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
    ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2
  else (table,coned.2)

theorem standalone_valid_header_fmm_M_core_guarded_shape_WHOLE_original_models
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) 
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreShapeQuery vertices.elements.length k g rest c table cache state).1 (fun key => if key.2.2=t then observe key.1 else 0) =
      weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) +
        ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
          (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)).elements.map
            (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreShapeQuery vertices.elements.length k g rest c table cache state).2 := by
  by_cases core : 2≤c
  · simpa only [standaloneValidHeaderFMMMCoreShapeQuery,ite_eq_left core] using
      standalone_valid_header_fmm_M_core_rows_WHOLE_original_profile_graph_models
        k g rest c t core vertices h x r hx hr xr shape cache cacheValid table state valid observe
  · let population := subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
      (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)
    have empty : population.elements=[] := by
      cases eq : population.elements with
      | nil => rfl
      | cons graph tail =>
        exact False.elim (core (flat_marked_actual_terminal_return_tag_forces_core_guard ((k,g)::rest) c vertices h r
          (flatMarkedWholeGraphToCode vertices h x ((k,g)::rest) c graph.val.val).val.1 graph.val.property.1))
    have zero : (population.elements.map (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum=0 := by
      rw [empty]
      rfl
    change weightedTableObservation (standaloneValidHeaderFMMMCoreShapeQuery vertices.elements.length k g rest c table cache state).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          (population.elements.map (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum ∧ _
    rw [zero,Int.add_zero]
    simp only [standaloneValidHeaderFMMMCoreShapeQuery,ite_eq_right core]
    exact ⟨True.intro,(standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)).2.2⟩

end ReducibleFlow.Formal

