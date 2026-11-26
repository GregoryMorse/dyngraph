module
public import StrongOrdinaryBurnsideIntegral

@[expose] public section

/-! Actual integer Strong input, Euler, full written Cauchy cells, signed output,
public empty/coincident-singleton overwrites and lossless final _to_ints. -/
namespace ReducibleFlow.Formal

noncomputable def endpointOrdinaryPairedProduct (loops : Bool) : RationalSeries :=
  rationalSeriesProduct (endpointOrdinaryContentTrace (endpointPositiveSetContent loops))
    (endpointOrdinaryContentTrace (endpointPairedBigContent loops))

theorem endpoint_ordinary_trace_add (first second : NumericCycleProfile → Int) (n : Nat) :
    endpointOrdinaryContentTrace (fun p => first p + second p) n =
      endpointOrdinaryContentTrace first n + endpointOrdinaryContentTrace second n := by
  unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable endpointClassProfileSeries
  simp only [List.map_map, Function.comp_def, Int.mul_add, sum_map_add_integer]
  exact mk_rat_common_den_add _ _ _ (factorial_nonzero n)

theorem endpoint_ordinary_trace_subtract (first second : NumericCycleProfile → Int) (n : Nat) :
    endpointOrdinaryContentTrace (fun p => first p - second p) n =
      endpointOrdinaryContentTrace first n - endpointOrdinaryContentTrace second n := by
  unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable endpointClassProfileSeries
  simp only [List.map_map, Function.comp_def, Int.mul_sub]
  simp only [Int.sub_eq_add_neg, sum_map_add_integer, sum_map_neg_integer]
  rw [mk_rat_common_den_add _ _ _ (factorial_nonzero n), ← Rat.neg_mkRat, Rat.sub_eq_add_neg]

theorem endpoint_ordinary_literal_doubly_pointed_formula (loops : Bool) (n : Nat) :
    endpointOrdinaryContentTrace (endpointDoublyPointedProfileFormula loops) n =
      endpointOrdinaryContentTrace (endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int))) n -
      endpointOrdinaryContentTrace (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))) n + endpointOrdinaryPairedProduct loops n := by
  unfold endpointDoublyPointedProfileFormula
  rw [endpoint_ordinary_trace_add, endpoint_ordinary_trace_subtract]
  have bigInv := endpoint_ggf_profile_product_inventory_invariant _ _
    (endpoint_paired_PtE_inventory_invariant loops)
    (endpoint_ggf_profile_product_inventory_invariant _ _ (endpoint_paired_PtE_inventory_invariant loops)
      (endpoint_graph_content_inventory_invariant loops))
  have multiplied := congrFun (endpoint_whole_ordinary_trace_ci_product
    (endpointPositiveSetContent loops) (endpointPairedBigContent loops)
    (endpoint_positive_set_content_inventory_invariant loops) bigInv) n
  exact congrArg (fun value : Rat =>
    endpointOrdinaryContentTrace (endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int))) n -
      endpointOrdinaryContentTrace (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))) n + value) multiplied

def pythonDoublyPointedEulerSource (loops : Bool) (bound : Nat) : List Rat :=
  ordinaryEulerSource ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound))).map
    (fun value : Int => (value : Rat)))

def pythonDoublyPointedProductSource (loops : Bool) (bound : Nat) : List Rat :=
  List.ofFn (fun n : Fin (bound + 1) => ((List.range (n.val + 1)).map (fun i =>
    (pythonDoublyPointedEulerSource loops bound).getD i 0 *
      (unlabeledOgfSource (pythonDoublyPointedBigSource loops bound)).getD (n.val - i) 0)).sum)

def pythonDoublyPointedRawSource (loops : Bool) (bound : Nat) : List Rat :=
  List.ofFn (fun n : Fin (bound + 1) =>
    (unlabeledOgfSource (pythonDoublyPointedDPtSource loops bound)).getD n.val 0 -
    (unlabeledOgfSource (pythonDoublyPointedPtPtSource loops bound)).getD n.val 0 +
    (pythonDoublyPointedProductSource loops bound).getD n.val 0)

def pythonDoublyPointedFractionSource (loops : Bool) (bound : Nat) : List Rat :=
  let out := (pythonDoublyPointedRawSource loops bound).set 0 1
  if 1 ≤ bound then out.set 1 (if loops then 2 else 1) else out

def pythonDoublyPointedSource (loops : Bool) (bound : Nat) : List Int :=
  unlabeledOgfToIntsSource (pythonDoublyPointedFractionSource loops bound)

noncomputable def pairedEndpointPublicCount (loops : Bool) (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then (if loops then 2 else 1) else pairedEndpointOrbitCount (finListing n) loops

theorem python_doubly_pointed_Euler_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDoublyPointedEulerSource loops bound)
      (endpointOrdinaryContentTrace (endpointPositiveSetContent loops)) :=
  python_strong_integer_input_Euler_whole_models loops bound

theorem python_doubly_pointed_product_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDoublyPointedProductSource loops bound) (endpointOrdinaryPairedProduct loops) := by
  refine ⟨List.length_ofFn, ?_⟩
  intro n bounded
  change (pythonDoublyPointedProductSource loops bound).getD n 0 = endpointOrdinaryPairedProduct loops n
  unfold pythonDoublyPointedProductSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn, rational_range_fin_sum]
  unfold endpointOrdinaryPairedProduct rationalSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have before : i.val ≤ bound := by have h := i.isLt; omega
  have complement : n - i.val ≤ bound := by omega
  have first := (python_doubly_pointed_Euler_models loops bound).2 i.val before
  have second := (python_doubly_pointed_big_ordinary_models loops bound).2 (n - i.val) complement
  change (pythonDoublyPointedEulerSource loops bound).getD i.val 0 = _ at first
  change (unlabeledOgfSource (pythonDoublyPointedBigSource loops bound)).getD (n - i.val) 0 = _ at second
  rw [first, second]

theorem python_doubly_pointed_raw_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (pythonDoublyPointedRawSource loops bound)
      (endpointOrdinaryContentTrace (endpointDoublyPointedProfileFormula loops)) := by
  refine ⟨List.length_ofFn, ?_⟩
  intro n bounded
  change (pythonDoublyPointedRawSource loops bound).getD n 0 = _
  unfold pythonDoublyPointedRawSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  have dpt := (python_doubly_pointed_DPt_ordinary_models loops bound).2 n bounded
  have ptpt := (python_doubly_pointed_PtPt_ordinary_models loops bound).2 n bounded
  have product := (python_doubly_pointed_product_whole_models loops bound).2 n bounded
  change (unlabeledOgfSource (pythonDoublyPointedDPtSource loops bound)).getD n 0 = _ at dpt
  change (unlabeledOgfSource (pythonDoublyPointedPtPtSource loops bound)).getD n 0 = _ at ptpt
  change (pythonDoublyPointedProductSource loops bound).getD n 0 = _ at product
  rw [dpt, ptpt, product, endpoint_ordinary_literal_doubly_pointed_formula]

theorem python_doubly_pointed_raw_whole_orbit_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDoublyPointedRawSource loops bound).getD n 0 = (pairedEndpointOrbitCount (finListing n) loops : Int) := by
  change rationalPolynomialRead (pythonDoublyPointedRawSource loops bound) n = _
  rw [(python_doubly_pointed_raw_whole_models loops bound).2 n bounded]
  have counted := paired_endpoint_entire_literal_formula_fraction_count (finListing n) loops
  rw [fin_listing_length] at counted
  exact counted

theorem python_doubly_pointed_fraction_length (loops : Bool) (bound : Nat) :
    (pythonDoublyPointedFractionSource loops bound).length = bound + 1 := by
  unfold pythonDoublyPointedFractionSource
  split <;> simp only [List.length_set, pythonDoublyPointedRawSource, List.length_ofFn]

theorem python_doubly_pointed_fraction_whole_public_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDoublyPointedFractionSource loops bound).getD n 0 = (pairedEndpointPublicCount loops n : Int) := by
  unfold pythonDoublyPointedFractionSource pairedEndpointPublicCount
  have rawSize := (python_doubly_pointed_raw_whole_models loops bound).1
  by_cases empty : n = 0
  · subst n
    rw [ite_eq_left rfl]
    by_cases positive : 1 ≤ bound
    · rw [ite_eq_left positive]
      change (((pythonDoublyPointedRawSource loops bound).set 0 1).set 1 _)[0]?.getD 0 = _
      rw [List.getElem?_set_ne (by omega : 1 ≠ 0), List.getElem?_set_self (by rw [rawSize]; omega)]
      rfl
    · rw [ite_eq_right positive]
      change ((pythonDoublyPointedRawSource loops bound).set 0 1)[0]?.getD 0 = _
      rw [List.getElem?_set_self (by rw [rawSize]; omega)]
      rfl
  · rw [ite_eq_right empty]
    by_cases singleton : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left bounded]
      change (((pythonDoublyPointedRawSource loops bound).set 0 1).set 1 _)[1]?.getD 0 = _
      rw [List.getElem?_set_self (by rw [List.length_set, rawSize]; omega)]
      cases loops <;> rfl
    · rw [ite_eq_right singleton]
      by_cases positive : 1 ≤ bound
      · rw [ite_eq_left positive]
        change (((pythonDoublyPointedRawSource loops bound).set 0 1).set 1 _)[n]?.getD 0 = _
        rw [List.getElem?_set_ne (by omega : 1 ≠ n), List.getElem?_set_ne (by omega : 0 ≠ n)]
        exact python_doubly_pointed_raw_whole_orbit_getter loops bound n bounded
      · omega

theorem python_doubly_pointed_fraction_every_member_integral (loops : Bool) (bound : Nat)
    (value : Rat) (member : value ∈ pythonDoublyPointedFractionSource loops bound) : value.den = 1 := by
  obtain ⟨row, valid, same⟩ := List.mem_iff_getElem.mp member
  have bounded : row ≤ bound := by rw [python_doubly_pointed_fraction_length] at valid; omega
  have exactValue : value = (pythonDoublyPointedFractionSource loops bound).getD row 0 :=
    same.symm.trans (List.getElem_eq_getD 0 (h := valid))
  rw [exactValue, python_doubly_pointed_fraction_whole_public_getter loops bound row bounded, Rat.den_intCast]

theorem python_doubly_pointed_source_length (loops : Bool) (bound : Nat) :
    (pythonDoublyPointedSource loops bound).length = bound + 1 := by
  rw [pythonDoublyPointedSource, unlabeledOgfToIntsSource, List.length_map, python_doubly_pointed_fraction_length]

theorem python_doubly_pointed_whole_public_native_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDoublyPointedSource loops bound).getD n 0 = (pairedEndpointPublicCount loops n : Int) := by
  unfold pythonDoublyPointedSource unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, python_doubly_pointed_fraction_length]; omega),
    List.getElem_map, List.getElem_eq_getD,
    python_doubly_pointed_fraction_whole_public_getter loops bound n bounded, Rat.num_intCast]

theorem python_doubly_pointed_whole_distinct_orbit_native_getter (loops : Bool) (bound n : Nat)
    (size : 2 ≤ n) (bounded : n ≤ bound) :
    (pythonDoublyPointedSource loops bound).getD n 0 = (pairedEndpointOrbitCount (finListing n) loops : Int) := by
  rw [python_doubly_pointed_whole_public_native_getter loops bound n bounded, pairedEndpointPublicCount,
    ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1)]

theorem python_doubly_pointed_complete_native_table (loops : Bool) (bound : Nat) :
    pythonDoublyPointedSource loops bound =
      List.ofFn (fun n : Fin (bound + 1) => (pairedEndpointPublicCount loops n.val : Int)) := by
  apply List.ext_getElem
  · rw [python_doubly_pointed_source_length, List.length_ofFn]
  · intro n before within
    have bounded : n ≤ bound := by rw [python_doubly_pointed_source_length] at before; omega
    rw [List.getElem_eq_getD, python_doubly_pointed_whole_public_native_getter loops bound n bounded,
      List.getElem_ofFn]

theorem python_doubly_pointed_empty_native_getter (loops : Bool) (bound : Nat) :
    (pythonDoublyPointedSource loops bound).getD 0 0 = 1 := by
  rw [python_doubly_pointed_whole_public_native_getter loops bound 0 (Nat.zero_le _),
    pairedEndpointPublicCount, ite_eq_left rfl]
  rfl

theorem python_doubly_pointed_singleton_native_getter (loops : Bool) (bound : Nat) (positive : 1 ≤ bound) :
    (pythonDoublyPointedSource loops bound).getD 1 0 = (if loops then 2 else 1) := by
  rw [python_doubly_pointed_whole_public_native_getter loops bound 1 positive,
    pairedEndpointPublicCount, ite_eq_right (by omega : (1 : Nat) ≠ 0), ite_eq_left rfl]
  cases loops <;> rfl

end ReducibleFlow.Formal

