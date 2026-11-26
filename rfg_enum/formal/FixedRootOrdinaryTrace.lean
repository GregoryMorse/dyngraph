module
public import DegreeEndpointShiftedCorrection
public import EndpointOrdinaryTraceProducts

@[expose] public section

/-! Whole ordinary traces of the genuine singleton CI factor. All orders,
including unsupported profiles, then full CI convolution and two-root shift. -/
namespace ReducibleFlow.Formal

theorem fixed_root_partition_one_inventory (partition : CyclePartition 1) :
    (cyclePartitionNumericProfile 1 partition).multiplicity = unitPoolNumericProfile.multiplicity := by
  have one : partition.val 1 = 1 := by
    have mass := partition.property.2.2
    simpa [cyclePartitionWeight, finListing, List.finRange_succ, List.finRange_zero] using mass
  funext length
  change partition.val length = unitPoolNumericProfile.multiplicity length
  by_cases zero : length = 0
  · subst length
    exact partition.property.1
  by_cases unit : length = 1
  · subst length
    exact one
  have outside : partition.val length = 0 := partition.property.2.1 length (by omega)
  simpa [unitPoolNumericProfile, singletonOrbitInventory, Ne.symm unit] using outside

theorem fixed_root_singleton_ordinary_trace :
    endpointOrdinaryContentTrace fixedRootSingletonContent = rationalSeriesShift rationalSeriesOne := by
  classical
  funext n
  by_cases singleton : n = 1
  · subst n
    have terms : ∀ partition : CyclePartition 1,
        endpointClassProfileSeries fixedRootSingletonContent 1 partition = 1 := by
      intro partition
      have inventory := fixed_root_partition_one_inventory partition
      unfold endpointClassProfileSeries fixedRootSingletonContent
      rw [ite_eq_left inventory, log_ci_class_weight_inventory_invariant _ _ inventory,
        fixed_root_singleton_profile_class]
      rfl
    unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable
    simp only [List.map_map, Function.comp_def]
    rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition))]
    rfl
  · have terms : ∀ partition : CyclePartition n,
        endpointClassProfileSeries fixedRootSingletonContent n partition = 0 := by
      intro partition
      have different : (cyclePartitionNumericProfile n partition).multiplicity ≠ unitPoolNumericProfile.multiplicity := by
        intro inventory
        have mass := numeric_cycle_profile_weight_invariant _ _ inventory
        rw [cycle_partition_numeric_profile_weight, fixed_root_singleton_profile_weight] at mass
        exact singleton mass
      simp only [endpointClassProfileSeries, fixedRootSingletonContent, ite_eq_right different, Int.mul_zero]
    unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable
    simp only [List.map_map, Function.comp_def]
    rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)),
      sum_map_zero_integer, Rat.zero_mkRat]
    cases n with
    | zero => rfl
    | succ n => simp only [rationalSeriesShift, rationalSeriesOne, ite_eq_right (by omega : n ≠ 0)]

theorem fixed_root_sum_single_rational {A : Type} [DecidableEq A] {labels : List A}
    (nodup : labels.Nodup) (a : A) (member : a ∈ labels) (weight : Rat) :
    (labels.map (fun b => if b = a then weight else 0)).sum = weight := by
  induction labels with
  | nil => cases member
  | cons b labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    by_cases same : b = a
    · subst b
      have allZero : labels.map (fun b => if b = a then weight else 0) = labels.map (fun _ => 0) := by
        apply List.map_congr_left
        intro b hb
        have different : b ≠ a := fun same => fresh (same ▸ hb)
        rw [ite_eq_right different]
      simp only [List.map_cons, List.sum_cons, ite_true, allZero, sum_map_zero_rational, Rat.add_zero]
    · have remains : a ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simp only [List.map_cons, List.sum_cons, ite_eq_right same, Rat.zero_add]
      exact ih tail remains

theorem fixed_root_rational_product_singleton (value : RationalSeries) :
    rationalSeriesProduct (rationalSeriesShift rationalSeriesOne) value = rationalSeriesShift value := by
  funext n
  cases n with
  | zero => simp [rationalSeriesProduct, List.finRange_succ, List.finRange_zero, rationalSeriesShift, Rat.add_zero]
  | succ n =>
    let unit : Fin (n + 1 + 1) := ⟨1, by omega⟩
    have terms : ∀ i : Fin (n + 1 + 1),
        rationalSeriesShift rationalSeriesOne i.val * value (n + 1 - i.val) =
          if i = unit then value n else 0 := by
      intro i
      by_cases same : i = unit
      · subst i
        simp [unit, rationalSeriesShift, rationalSeriesOne]
      · have different : i.val ≠ 1 := fun eq => same (Fin.ext eq)
        rw [ite_eq_right same]
        cases h : i.val with
        | zero => simp [rationalSeriesShift]
        | succ k => simp [rationalSeriesShift, rationalSeriesOne, show k ≠ 0 by omega]
    unfold rationalSeriesProduct
    rw [congrArg List.sum (List.map_congr_left (fun i _ => terms i))]
    exact fixed_root_sum_single_rational (finListing _).nodup unit ((finListing _).complete unit) _

theorem fixed_root_whole_ordinary_trace_shift (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) :
    endpointOrdinaryContentTrace (fixedRootShiftedContent value) = rationalSeriesShift (endpointOrdinaryContentTrace value) := by
  have shifted : endpointCiProfileProduct fixedRootSingletonContent value = fixedRootShiftedContent value :=
    funext (fixed_root_singleton_ci_whole_shift value invariant)
  have product := endpoint_whole_ordinary_trace_ci_product fixedRootSingletonContent value
    fixed_root_singleton_content_inventory_invariant invariant
  rw [shifted, fixed_root_singleton_ordinary_trace, fixed_root_rational_product_singleton] at product
  exact product

theorem fixed_root_unit_whole_ordinary_trace :
    endpointOrdinaryContentTrace (fixedRootShiftedContent endpointProfileUnit) = rationalSeriesShift rationalSeriesOne := by
  rw [fixed_root_whole_ordinary_trace_shift _ endpoint_profile_unit_inventory_invariant, endpoint_ordinary_trace_unit]

theorem fixed_two_root_unit_whole_ordinary_trace :
    endpointOrdinaryContentTrace (fixedTwoRootShiftedContent endpointProfileUnit) =
      rationalSeriesShift (rationalSeriesShift rationalSeriesOne) := by
  have twice : fixedTwoRootShiftedContent endpointProfileUnit = fixedRootShiftedContent (fixedRootShiftedContent endpointProfileUnit) :=
    funext (fun p => (fixed_root_twice_shift_content endpointProfileUnit p).symm)
  rw [twice, fixed_root_whole_ordinary_trace_shift _
    (fixed_root_shifted_content_inventory_invariant _ endpoint_profile_unit_inventory_invariant),
    fixed_root_unit_whole_ordinary_trace]

end ReducibleFlow.Formal

