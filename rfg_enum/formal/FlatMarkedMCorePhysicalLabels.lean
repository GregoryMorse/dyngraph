module
public import StandaloneValidHeaderFMMMCoreGetters
public import FlatMarkedOriginalReturnProfileGraphs

@[expose] public section

/-! Actual M core observations on original physical label frames. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def flatMarkedOriginalMCoreDegreeObservation
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) {V : Type} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r ((k,g)::rest) c) (observe : Nat → Int) : Int :=
  let kg := (k,g)::rest
  let returned := subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
    (fun code => FlatMarkedPhysicalReturnClauses h r
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
  ((subtypeListing returned (fun code => selectionSize vertices.elements (fun v =>
    ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val).val x v)=t)).elements.map
      (fun code => observe (graphInDegree vertices
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val.val).val r))).sum

theorem standalone_valid_header_fmm_M_core_rows_original_fixed_physical_models
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c t mult : Nat) (positive : 0<c)
    (vertices : FiniteListing V) (h x r : V) (different : r≠h)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r ((k,g)::rest) c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
    let queried := standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c mult coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2
    weightedTableObservation queried.1 (fun key => if key.2.2=t then observe key.1 else 0) =
      weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) +
        (mult:Int)*flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe ∧
    StandaloneValidHeaderFMMSSDCacheModels queried.2 := by
  let kg := (k,g)::rest
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)
  let interiors := subtypeListing frame.vertices (fun p => p≠frame.entry)
  let labels := (splitRootLabels frame.entry).symm
  let ret := flatMarkedFixedPhysicalReturnInterior kg c vertices h x r different allocation
  have roots : labels.forward none=frame.entry := rfl
  have actualReturn : frame.physical (labels.forward (some ret))=r :=
    flat_marked_fixed_physical_return_point_exact kg c vertices h x r allocation
  have actualMark : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark=x :=
    (allocation.property.1 _).mp ((flat_marked_recursive_frame_first_portal vertices h k g c rest allocation.val _).mpr rfl)
  have rows := standalone_valid_header_fmm_M_core_rows_FIRST_degree_WHOLE_literal_models
    k g rest c t mult positive vertices h allocation.val interiors labels roots ret cache cacheValid observe table state valid
  let observed := fun (returnVertex markVertex : V) =>
    let returned := subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h returnVertex
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
    ((subtypeListing returned (fun code => selectionSize vertices.elements (fun v =>
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val).val markVertex v)=t)).elements.map
        (fun code => observe (graphInDegree vertices
          ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val.val).val returnVertex))).sum
  have pair : (frame.physical (labels.forward (some ret)), (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).mark) = (r,x) :=
    Prod.ext actualReturn actualMark
  have count := congrArg (fun pair : V × V => observed pair.1 pair.2) pair
  exact ⟨rows.1.trans (congrArg (fun total =>
    weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+(mult:Int)*total) count),rows.2⟩

theorem flat_marked_original_M_core_FIRST_degree_observation_uniform
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat))
    (c t : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h x r : V)
    (different : r ≠ h) (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r ((k,g)::rest) c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe =
      weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
        (fun key => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
          weightedTableObservation (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1 (fun j => if j=t then observe key.1 else 0)) := by
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  have validCone := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)).2.2
  have actual := standalone_valid_header_fmm_M_core_rows_original_fixed_physical_models
    k g rest c t 1 positive vertices h x r different allocation cache cacheValid [] state valid observe
  have source := standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c 1 coned.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 [] coned.2 validCone
    (fun key => if key.2.2=t then observe key.1 else 0)
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.natCast_one,Int.one_mul,Int.zero_add] at actual source
  exact actual.1.symm.trans source.1

public theorem mCoreLabelsConstantIntSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Int.natCast_zero, Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, ih, Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _


theorem standalone_valid_header_fmm_M_core_rows_WHOLE_original_label_models
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c t mult : Nat) (core : 2 ≤ c)
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (labelsNative : flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c) = some mult)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c mult (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2).1 (fun key => if key.2.2=t then observe key.1 else 0) =
      weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) +
        ((flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) shape.1 c core).elements.map
          (fun allocation => flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c mult (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1 (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2).2 := by
  let allocations := flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) shape.1 c core
  let coefficient := weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
    (fun key => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        weightedTableObservation (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1 (fun j => if j=t then observe key.1 else 0))
  have count := flat_marked_core_return_original_fixed_allocation_native_count vertices h x r hx hr xr ((k,g)::rest) c core shape
  rw [labelsNative] at count
  have cardinality : mult = allocations.elements.length :=
    (Option.some.inj count).trans (cardinality_from_listing ⟨allocations⟩ allocations)
  have sum : (allocations.elements.map (fun allocation =>
      flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)).sum = (mult : Int) * coefficient := by
    have same := List.map_congr_left (l := allocations.elements)
      (f := fun allocation => flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)
      (g := fun _ => coefficient) (fun allocation _ =>
        flat_marked_original_M_core_FIRST_degree_observation_uniform k g rest c t (by omega) vertices h x r (Ne.symm hr)
          allocation cache cacheValid state valid observe)
    rw [same, mCoreLabelsConstantIntSum, cardinality]
  have validCone := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)).2.2
  have rows := standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult
    (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2 validCone
    (fun key => if key.2.2=t then observe key.1 else 0)
  exact ⟨rows.1.trans (congrArg (fun total => weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) + total) sum.symm), rows.2⟩

theorem standalone_valid_header_fmm_M_core_rows_actual_label_native_models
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
        ((flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) shape.1 c core).elements.map
          (fun allocation => flatMarkedOriginalMCoreDegreeObservation k g rest c t vertices h x r allocation observe)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1 (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2).2 := by
  let allocations := flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) shape.1 c core
  have count := flat_marked_core_return_original_fixed_allocation_native_count vertices h x r hx hr xr ((k,g)::rest) c core shape
  have native : (flatMarkedLabelsNative (vertices.elements.length-3)
      (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0 = finiteCardinality ⟨allocations⟩ := by
    rw [count]
    rfl
  rw [native]
  exact standalone_valid_header_fmm_M_core_rows_WHOLE_original_label_models k g rest c t
    (finiteCardinality ⟨allocations⟩) core vertices h x r hx hr xr shape count cache cacheValid table state valid observe

end ReducibleFlow.Formal

