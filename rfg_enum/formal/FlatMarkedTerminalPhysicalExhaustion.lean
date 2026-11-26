module
public import FlatMarkedCoreReturnRootPopulations

@[expose] public section

/-! The actual retained terminal carrier exhausts exactly the original terminal
labels. This derives the reserved physical return coordinate from its tag. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem flat_marked_actual_terminal_core_physical_exhaustive
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) (v : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag v) :
    ∃ p : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier,
      (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical p = v := by
  induction kg generalizing V with
  | nil =>
    rw [flatMarkedActualTerminalCoreFrame.eq_def [] c vertices h allocation forbidden]
    exact ⟨v, rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    have inCore : allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3) := by
      rcases terminal with empty | last
      · exact Or.inl empty
      · exact Or.inr ⟨3 * rest.length, by simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
    let point : FlatMarkedAllocationCore allocation.tag := ⟨v, inCore⟩
    have childTerminal : FlatMarkedTerminalFrameLabel rest tailAllocation.tag point := by
      rcases terminal with empty | last
      · left
        change (allocation.tag v).map (fun n => n - 3) = none
        rw [empty]; rfl
      · right
        change (allocation.tag v).map (fun n => n - 3) = some (3 * rest.length)
        rw [last]
        simp only [Option.map_some, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    obtain ⟨p, same⟩ := ih cores entry tailAllocation (fun p => forbidden p.val) point childTerminal
    rw [flatMarkedActualTerminalCoreFrame.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
    exact ⟨p, congrArg Subtype.val same⟩

noncomputable def flatMarkedTerminalPhysicalLabelIso
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) :
    LabelIso (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier
      {v // FlatMarkedTerminalFrameLabel kg allocation.tag v} where
  forward p := ⟨(flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical p,
    flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation forbidden p⟩
  backward v := Classical.choose
    (flat_marked_actual_terminal_core_physical_exhaustive kg c vertices h allocation forbidden v.val v.property)
  left_inverse p := (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical_injective
    (Classical.choose_spec (flat_marked_actual_terminal_core_physical_exhaustive kg c vertices h allocation forbidden
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical p)
      (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation forbidden p)))
  right_inverse v := Subtype.ext (Classical.choose_spec
    (flat_marked_actual_terminal_core_physical_exhaustive kg c vertices h allocation forbidden v.val v.property))

noncomputable def flatMarkedFixedPhysicalReturnPoint
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    (flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)).Carrier :=
  (flatMarkedTerminalPhysicalLabelIso kg c vertices h allocation.val (fun _ => False)).backward
    ⟨r, Or.inr allocation.property.2⟩

theorem flat_marked_fixed_physical_return_point_exact
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    (flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)).physical
      (flatMarkedFixedPhysicalReturnPoint kg c vertices h x r allocation) = r :=
  congrArg Subtype.val ((flatMarkedTerminalPhysicalLabelIso kg c vertices h allocation.val (fun _ => False)).right_inverse
    ⟨r, Or.inr allocation.property.2⟩)

noncomputable def flatMarkedFixedPhysicalReturnInterior
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (different : r ≠ h) (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    RootComplement (flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)).entry := by
  refine ⟨flatMarkedFixedPhysicalReturnPoint kg c vertices h x r allocation, ?_⟩
  intro same
  have physical := congrArg (flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)).physical same
  rw [flat_marked_fixed_physical_return_point_exact,
    (flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)).physical_entry] at physical
  exact different physical

theorem standalone_valid_header_fmm_Is_core_rows_original_fixed_physical_return_models
    {CacheOther V : Type} (kg : List (Nat × Nat)) (nonempty : kg ≠ [])
    (c mult : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h x r : V)
    (different : r ≠ h) (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe + (mult : Int) *
        ((flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements.map (fun code =>
          if (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r b → b = h) ∧
            Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
              (fun v => v ≠ r)) then
            observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r)
          else 0)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation.val (fun _ => False)
  let interiors := subtypeListing frame.vertices (fun p => p ≠ frame.entry)
  let labels := (splitRootLabels frame.entry).symm
  let ret := flatMarkedFixedPhysicalReturnInterior kg c vertices h x r different allocation
  have roots : labels.forward none = frame.entry := rfl
  have actualReturn : frame.physical (labels.forward (some ret)) = r :=
    flat_marked_fixed_physical_return_point_exact kg c vertices h x r allocation
  have rows := standalone_valid_header_fmm_Is_core_rows_WHOLE_literal_return_Strong_code_models
    kg nonempty c mult positive vertices h allocation.val interiors labels roots ret cache cacheValid table state valid observe
  have masked := weighted_subtype_sum_integer (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
    (fun code => (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
        (frame.physical (labels.forward (some ret))) b → b = h) ∧
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
        (fun v => v ≠ frame.physical (labels.forward (some ret)))))
    (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
        (frame.physical (labels.forward (some ret)))))
  change ((flatMarkedLiteralCoreReturnListing kg c vertices h allocation.val labels ret).elements.map
    (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code.val).val
        (frame.physical (labels.forward (some ret)))))).sum = _ at masked
  dsimp only at rows
  rw [masked] at rows
  rw [actualReturn] at rows
  exact rows

noncomputable def flatMarkedOriginalCoreReturnObservation
    (kg : List (Nat × Nat)) (c : Nat) {V : Type} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) (observe : Nat → Int) : Int :=
  ((flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements.map (fun code =>
    if (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r b → b = h) ∧
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val
        (fun v => v ≠ r)) then
      observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r)
    else 0)).sum

theorem flat_marked_original_core_return_observation_uniform
    {CacheOther V : Type} (kg : List (Nat × Nat)) (nonempty : kg ≠ [])
    (c : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h x r : V)
    (different : r ≠ h) (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    flatMarkedOriginalCoreReturnObservation kg c vertices h x r allocation observe =
      weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
        (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1) := by
  have actual := standalone_valid_header_fmm_Is_core_rows_original_fixed_physical_return_models
    kg nonempty c 1 positive vertices h x r different allocation cache cacheValid [] state valid observe
  have source := standalone_valid_header_fmm_Is_core_rows_query_models kg c 1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 [] state valid observe
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.natCast_one, Int.one_mul, Int.zero_add] at actual source
  exact actual.1.symm.trans source.1

public theorem fmmTerminalConstantIntSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Int.natCast_zero, Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, ih, Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_Is_core_rows_WHOLE_original_allocations_models
    {CacheOther V : Type} (kg : List (Nat × Nat)) (c mult : Nat) (core : 2 ≤ c)
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length kg c)
    (labelsNative : flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedCoreReturnLabelGroups kg c) = some mult)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg shape.1 c core).elements.map
          (fun allocation => flatMarkedOriginalCoreReturnObservation kg c vertices h x r allocation observe)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  let allocations := flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg shape.1 c core
  let coefficient := weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
    (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1)
  have count := flat_marked_core_return_original_fixed_allocation_native_count vertices h x r hx hr xr kg c core shape
  rw [labelsNative] at count
  have cardinality : mult = allocations.elements.length :=
    (Option.some.inj count).trans (cardinality_from_listing ⟨allocations⟩ allocations)
  have sum : (allocations.elements.map (fun allocation =>
      flatMarkedOriginalCoreReturnObservation kg c vertices h x r allocation observe)).sum = (mult : Int) * coefficient := by
    have same := List.map_congr_left (l := allocations.elements)
      (f := fun allocation => flatMarkedOriginalCoreReturnObservation kg c vertices h x r allocation observe)
      (g := fun _ => coefficient) (fun allocation _ =>
        flat_marked_original_core_return_observation_uniform kg shape.1 c (by omega) vertices h x r (Ne.symm hr)
          allocation cache cacheValid state valid observe)
    rw [same, fmmTerminalConstantIntSum, cardinality]
  have rows := standalone_valid_header_fmm_Is_core_rows_query_models kg c mult
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state valid observe
  exact ⟨rows.1.trans (congrArg (fun total => weightedTableObservation table observe + total) sum.symm), rows.2⟩

end ReducibleFlow.Formal

