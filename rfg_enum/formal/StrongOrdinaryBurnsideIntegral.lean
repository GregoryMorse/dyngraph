module
public import PythonDoublyPointedOperands
public import PairedEndpointProfileBurnside

@[expose] public section

/-! The actual unpointed Strong ordinary input is integral by full finite-group
Burnside. Its empty CONTENT is zero; the empty graph orbit is kept separate. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def strongGraphRelabelingAction (V : Type) (loops : Bool) : FiniteGroupAction (LabelIso V V) (StrongSetAtom V loops) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act := fun labels graph => strongSetTransportAtom labels graph
  one_act := strong_set_transport_identity
  multiply_act := fun _ _ _ => Subtype.ext rfl

def strongGraphActionFixedLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso {graph : StrongSetAtom V loops // (strongGraphRelabelingAction V loops).act permutation graph = graph}
      (StrongSetInvariantAtom permutation loops) where
  forward graph := ⟨graph.val, (strong_set_atom_fixed_iff permutation graph.val).mp graph.property⟩
  backward graph := ⟨graph.val, (strong_set_atom_fixed_iff permutation graph.val).mpr graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def strongGraphOrbitCount (vertices : FiniteListing V) (loops : Bool) : Nat :=
  (groupActionOrbitListing (strongGraphRelabelingAction V loops) (strongSetAtomListing vertices loops)).elements.length

noncomputable def strongGraphBurnsideNumerator (vertices : FiniteListing V) (loops : Bool) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩)).sum

theorem strong_graph_whole_action_fixed_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (groupActionFixedPointListing (strongGraphRelabelingAction V loops) (strongSetAtomListing vertices loops) permutation).elements.length =
      finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ := by
  rw [cardinality_from_listing _ (strongSetInvariantAtomListing vertices permutation loops)]
  exact bijection_listing_length _ _ (strongGraphActionFixedLabels permutation loops).forward
    (strongGraphActionFixedLabels permutation loops).backward (strongGraphActionFixedLabels permutation loops).left_inverse
    (strongGraphActionFixedLabels permutation loops).right_inverse

theorem strong_graph_whole_burnside_numerator_exact (vertices : FiniteListing V) (loops : Bool) :
    strongGraphBurnsideNumerator vertices loops = strongGraphOrbitCount vertices loops * Factorial vertices.elements.length := by
  have actual := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => strong_graph_whole_action_fixed_count vertices permutation loops))
  have counted := finite_group_burnside_sum (strongGraphRelabelingAction V loops) (labelIsoListing vertices)
    (strongSetAtomListing vertices loops)
  rw [label_iso_listing_factorial] at counted
  exact actual.symm.trans counted

theorem strong_graph_whole_permutation_class_sum (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        (finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ : Int) 0)).sum =
      actualStrongClassCoefficient loops (cyclePartitionNumericProfile vertices.elements.length output) := by
  classical
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => (finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => congrArg (fun n : Nat => (n : Int)) (actual_strong_profile_count_model vertices permutation.val loops profile permutation.property)))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile
    (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  unfold actualStrongClassCoefficient
  rw [Int.natCast_mul, Int.mul_comm]

theorem strong_graph_complete_profile_burnside_sum (vertices : FiniteListing V) (loops : Bool) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => actualStrongClassCoefficient loops (cyclePartitionNumericProfile vertices.elements.length partition))).sum =
      (strongGraphBurnsideNumerator vertices loops : Int) := by
  classical
  let weight := fun permutation : LabelIso V V =>
    (finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows : ∀ partition : CyclePartition vertices.elements.length,
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      actualStrongClassCoefficient loops (cyclePartitionNumericProfile vertices.elements.length partition) := by
    intro partition
    have converted : ((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum =
        ((labelIsoListing vertices).elements.map (fun permutation =>
        if PermutationOrbitInventory vertices permutation = partition.val then weight permutation else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro permutation _
      have guard : actualCyclePartition vertices permutation = partition ↔ PermutationOrbitInventory vertices permutation = partition.val :=
        ⟨congrArg Subtype.val, fun same => Subtype.ext same⟩
      by_cases same : PermutationOrbitInventory vertices permutation = partition.val
      · rw [ite_eq_left same, ite_eq_left (guard.mpr same)]
      · rw [ite_eq_right same, ite_eq_right (fun hit => same (guard.mp hit))]
    exact converted.trans (strong_graph_whole_permutation_class_sum vertices loops partition)
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

theorem strong_ordinary_positive_whole_orbit_count (vertices : FiniteListing V) (loops : Bool)
    (positive : 0 < vertices.elements.length) :
    strongOrdinaryContentTrace loops vertices.elements.length = (strongGraphOrbitCount vertices loops : Int) := by
  unfold strongOrdinaryContentTrace ciSourceRowTotal ggfProfileTable
  simp only [List.map_map, Function.comp_def, actualStrongCiProfileSeries, ite_eq_right (by omega : vertices.elements.length ≠ 0)]
  rw [strong_graph_complete_profile_burnside_sum vertices loops, strong_graph_whole_burnside_numerator_exact, Int.natCast_mul]
  simpa only [Nat.one_mul] using (Rat.mkRat_mul_right (n := (strongGraphOrbitCount vertices loops : Int)) (d := 1)
    (factorial_nonzero vertices.elements.length)).trans (mk_rat_integer _)

theorem strong_ordinary_whole_content_integral (loops : Bool) (n : Nat) : (strongOrdinaryContentTrace loops n).den = 1 := by
  cases n with
  | zero => rw [strong_ordinary_content_empty_zero]; rfl
  | succ n =>
    have counted := strong_ordinary_positive_whole_orbit_count (finListing (n + 1)) loops
      (by rw [fin_listing_length]; omega)
    rw [fin_listing_length] at counted
    rw [counted, Rat.den_intCast]

theorem python_strong_ordinary_every_member_integral (loops : Bool) (bound : Nat)
    (value : Rat) (member : value ∈ unlabeledOgfSource (pythonDigraphStrongSource loops bound)) : value.den = 1 := by
  obtain ⟨row, valid, same⟩ := List.mem_iff_getElem.mp member
  have bounded : row ≤ bound := by
    rw [unlabeled_ogf_source_length, python_digraph_strong_source_length] at valid
    omega
  have exactValue : value = (unlabeledOgfSource (pythonDigraphStrongSource loops bound)).getD row 0 :=
    same.symm.trans (List.getElem_eq_getD 0 (h := valid))
  rw [exactValue]
  change (rationalPolynomialRead (unlabeledOgfSource (pythonDigraphStrongSource loops bound)) row).den = 1
  rw [(python_digraph_strong_ordinary_trace_models loops bound).2 row bounded]
  exact strong_ordinary_whole_content_integral loops row

theorem python_strong_ordinary_to_ints_lossless (loops : Bool) (bound : Nat) :
    (unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound))).map
      (fun value : Int => (value : Rat)) = unlabeledOgfSource (pythonDigraphStrongSource loops bound) := by
  unfold unlabeledOgfToIntsSource
  rw [List.map_map]
  have maps : (unlabeledOgfSource (pythonDigraphStrongSource loops bound)).map (fun value => (value.num : Rat)) =
      (unlabeledOgfSource (pythonDigraphStrongSource loops bound)).map (fun value => value) := by
    apply List.map_congr_left
    intro value member
    have integral := python_strong_ordinary_every_member_integral loops bound value member
    have exactValue := Rat.mkRat_self value
    rw [integral, mk_rat_integer] at exactValue
    exact exactValue
  exact maps.trans (List.map_id _)

theorem python_strong_integer_input_Euler_whole_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound
      (ordinaryEulerSource ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource loops bound))).map
        (fun value : Int => (value : Rat)))) (endpointOrdinaryContentTrace (endpointPositiveSetContent loops)) := by
  rw [python_strong_ordinary_to_ints_lossless]
  exact python_positive_strong_set_Euler_whole_native_models loops bound

end ReducibleFlow.Formal

