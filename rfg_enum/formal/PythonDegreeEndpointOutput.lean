module
public import DegreeSourceSinkProfileBurnside

@[expose] public section

/-! Actual complete _init_finally_v output: whole literal unpointed graph
orbit count at EVERY positive order, separate empty bootstrap, lossless
integer extraction and bound-independent full native tables. -/
namespace ReducibleFlow.Formal

noncomputable def degreeSourceSinkPublicCount (loops : Bool) (n : Nat) : Nat :=
  if n = 0 then 1 else degreeSourceSinkOrbitCount (finListing n) loops

def pythonDegreeEndpointSource (loops : Bool) (bound : Nat) : List Int :=
  unlabeledOgfToIntsSource (pythonDegreeEndpointFractionSource loops bound)

theorem python_degree_endpoint_fraction_length (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointFractionSource loops bound).length = bound + 1 :=
  (python_degree_endpoint_fraction_whole_models loops bound).1

theorem python_degree_endpoint_fraction_whole_public_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDegreeEndpointFractionSource loops bound).getD n 0 = (degreeSourceSinkPublicCount loops n : Int) := by
  change rationalPolynomialRead (pythonDegreeEndpointFractionSource loops bound) n = _
  rw [(python_degree_endpoint_fraction_whole_models loops bound).2 n bounded]
  unfold degreeEndpointPublicOrdinaryTrace degreeSourceSinkPublicCount
  by_cases empty : n = 0
  · rw [ite_eq_left empty, ite_eq_left empty]; rfl
  · rw [ite_eq_right empty, ite_eq_right empty]
    have count := degree_source_sink_entire_literal_formula_fraction_count (finListing n) loops
    rw [fin_listing_length] at count
    exact count

theorem python_degree_endpoint_fraction_every_member_integral (loops : Bool) (bound : Nat)
    (value : Rat) (member : value ∈ pythonDegreeEndpointFractionSource loops bound) : value.den = 1 := by
  obtain ⟨row, valid, same⟩ := List.mem_iff_getElem.mp member
  have bounded : row ≤ bound := by rw [python_degree_endpoint_fraction_length] at valid; omega
  have exactValue : value = (pythonDegreeEndpointFractionSource loops bound).getD row 0 :=
    same.symm.trans (List.getElem_eq_getD 0 (h := valid))
  rw [exactValue, python_degree_endpoint_fraction_whole_public_getter loops bound row bounded, Rat.den_intCast]

theorem python_degree_endpoint_to_ints_lossless (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointSource loops bound).map (fun value : Int => (value : Rat)) =
      pythonDegreeEndpointFractionSource loops bound := by
  unfold pythonDegreeEndpointSource unlabeledOgfToIntsSource
  rw [List.map_map]
  have maps : (pythonDegreeEndpointFractionSource loops bound).map (fun value => (value.num : Rat)) =
      (pythonDegreeEndpointFractionSource loops bound).map (fun value => value) := by
    apply List.map_congr_left
    intro value member
    have integral := python_degree_endpoint_fraction_every_member_integral loops bound value member
    have exactValue := Rat.mkRat_self value
    rw [integral, mk_rat_integer] at exactValue
    exact exactValue
  exact maps.trans (List.map_id _)

theorem python_degree_endpoint_source_length (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointSource loops bound).length = bound + 1 := by
  rw [pythonDegreeEndpointSource, unlabeledOgfToIntsSource, List.length_map, python_degree_endpoint_fraction_length]

theorem python_degree_endpoint_whole_public_native_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDegreeEndpointSource loops bound).getD n 0 = (degreeSourceSinkPublicCount loops n : Int) := by
  unfold pythonDegreeEndpointSource unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, python_degree_endpoint_fraction_length]; omega),
    List.getElem_map, List.getElem_eq_getD,
    python_degree_endpoint_fraction_whole_public_getter loops bound n bounded, Rat.num_intCast]

theorem python_degree_endpoint_whole_positive_orbit_native_getter (loops : Bool) (bound n : Nat)
    (positive : 0 < n) (bounded : n ≤ bound) :
    (pythonDegreeEndpointSource loops bound).getD n 0 = (degreeSourceSinkOrbitCount (finListing n) loops : Int) := by
  rw [python_degree_endpoint_whole_public_native_getter loops bound n bounded, degreeSourceSinkPublicCount,
    ite_eq_right (by omega : n ≠ 0)]

theorem python_degree_endpoint_complete_native_table (loops : Bool) (bound : Nat) :
    pythonDegreeEndpointSource loops bound =
      List.ofFn (fun n : Fin (bound + 1) => (degreeSourceSinkPublicCount loops n.val : Int)) := by
  apply List.ext_getElem
  · rw [python_degree_endpoint_source_length, List.length_ofFn]
  · intro n before within
    have bounded : n ≤ bound := by rw [python_degree_endpoint_source_length] at before; omega
    rw [List.getElem_eq_getD, python_degree_endpoint_whole_public_native_getter loops bound n bounded, List.getElem_ofFn]

theorem python_degree_endpoint_whole_cache_bound_independence (loops : Bool) (first second n : Nat)
    (inFirst : n ≤ first) (inSecond : n ≤ second) :
    (pythonDegreeEndpointSource loops first).getD n 0 = (pythonDegreeEndpointSource loops second).getD n 0 := by
  rw [python_degree_endpoint_whole_public_native_getter loops first n inFirst,
    python_degree_endpoint_whole_public_native_getter loops second n inSecond]

theorem python_degree_endpoint_empty_native_getter (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointSource loops bound).getD 0 0 = 1 := by
  rw [python_degree_endpoint_whole_public_native_getter loops bound 0 (Nat.zero_le _), degreeSourceSinkPublicCount, ite_eq_left rfl]
  rfl

end ReducibleFlow.Formal

