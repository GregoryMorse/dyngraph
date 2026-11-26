module
public import StrongOrdinaryBurnsideIntegral
public import OeisDegreeSourceSinkExports
public import GeneralRootReachableCounts
public import CoreCfgSourceCacheJoin

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
variable {V : Type}

/-- Plain graph isomorphism, with no distinguished vertex or root. -/
def optionalPlainGraphActionOrbitLabels (family : (V → V → Prop) → Prop)
    (action : FiniteGroupAction (LabelIso V V) {E // family E})
    (moves : ∀ labels graph, (action.act labels graph).val = transportedRelation labels graph.val) :
    LabelIso (GroupActionOrbit action) (Quotient (graphFamilyPlainSetoid family)) := by
  have related : ∀ first second : {E // family E},
      (∃ labels, action.act labels first = second) ↔ Nonempty (GraphIso first.val second.val) := by
    intro first second
    constructor
    · rintro ⟨labels, same⟩
      have edges : transportedRelation labels first.val = second.val :=
        (moves labels first).symm.trans (congrArg Subtype.val same)
      exact ⟨{
        forward := labels.forward
        backward := labels.backward
        left_inverse := labels.left_inverse
        right_inverse := labels.right_inverse
        edge_iff := by
          intro a b
          rw [← edges]
          exact (transportedRelationIso labels first.val).edge_iff a b }⟩
    · rintro ⟨iso⟩
      let labels : LabelIso V V := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
      refine ⟨labels, Subtype.ext ?_⟩
      rw [moves]
      funext a b
      exact propext (iso.symm.edge_iff a b).symm
  exact {
    forward := Quotient.lift (fun graph => Quotient.mk _ graph) (by
      intro first second relation
      exact Quotient.sound ((related first second).mp relation))
    backward := Quotient.lift (fun graph => groupActionOrbitClass action graph) (by
      intro first second relation
      exact Quotient.sound ((related first second).mpr relation))
    left_inverse := by
      intro orbit
      induction orbit using Quotient.inductionOn with
      | h graph => rfl
    right_inverse := by
      intro orbit
      induction orbit using Quotient.inductionOn with
      | h graph => rfl }

noncomputable def A053763EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨generalLooplessGraphListing (finListing n)⟩

def A053763Native (n : Nat) : Nat := 2 ^ (n * (n - 1))

theorem a053763_ENTIRE_literal_labeled_loopless_graph_count_and_native (n : Nat) :
    A053763Native n = A053763EntryNumber n := by
  unfold A053763Native A053763EntryNumber
  rw [general_loopless_graph_cardinality, fin_listing_length]

def optionalLooplessGraphAction (V : Type) :
    FiniteGroupAction (LabelIso V V) {E : V → V → Prop // Loopless E} where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act labels graph := ⟨transportedRelation labels graph.val,
    fun vertex => graph.property (labels.backward vertex)⟩
  one_act := fun _ => Subtype.ext rfl
  multiply_act := fun _ _ _ => Subtype.ext rfl

noncomputable def optionalLooplessGraphOrbitCount (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (optionalLooplessGraphAction V)
    (rootedGraphFamilyListing vertices Loopless)).elements.length

noncomputable def optionalLooplessGraphBurnsideNumerator (vertices : FiniteListing V) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    (rootedGraphInvariantListing vertices Loopless permutation).elements.length)).sum

theorem optional_loopless_action_fixed_iff (permutation : LabelIso V V)
    (graph : {E : V → V → Prop // Loopless E}) :
    (optionalLooplessGraphAction V).act permutation graph = graph ↔ PermutationInvariant permutation graph.val := by
  constructor
  · intro same
    have edges := congrArg Subtype.val same
    intro a b
    have forward := congrFun (congrFun edges (permutation.forward a)) (permutation.forward b)
    change graph.val (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b)) =
      graph.val (permutation.forward a) (permutation.forward b) at forward
    rw [permutation.left_inverse, permutation.left_inverse] at forward
    exact Iff.of_eq forward
  · intro invariant
    apply Subtype.ext
    funext a b
    apply propext
    have backwards := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse, permutation.right_inverse] at backwards
    exact backwards

theorem optional_loopless_graph_ENTIRE_Burnside_numerator (vertices : FiniteListing V) :
    optionalLooplessGraphBurnsideNumerator vertices =
      optionalLooplessGraphOrbitCount vertices * Factorial vertices.elements.length := by
  have fixed : ∀ permutation : LabelIso V V,
      (groupActionFixedPointListing (optionalLooplessGraphAction V)
        (rootedGraphFamilyListing vertices Loopless) permutation).elements.length =
      (rootedGraphInvariantListing vertices Loopless permutation).elements.length := by
    intro permutation
    exact bijection_listing_length _ _
      (fun graph => ⟨graph.val, (optional_loopless_action_fixed_iff permutation graph.val).mp graph.property⟩)
      (fun graph => ⟨graph.val, (optional_loopless_action_fixed_iff permutation graph.val).mpr graph.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  have values := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => fixed permutation))
  have counted := finite_group_burnside_sum (optionalLooplessGraphAction V) (labelIsoListing vertices)
    (rootedGraphFamilyListing vertices Loopless)
  rw [label_iso_listing_factorial] at counted
  exact values.symm.trans counted

theorem optional_loopless_graph_fixed_at_COMPLETE_inventory (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (rootedGraphInvariantListing vertices Loopless permutation).elements.length =
      2 ^ unrestrictedGraphSourceExponent false (unrestrictedCycleProfileWord profile) := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  have compatible : PermutationOrbitInventory vertices permutation = PermutationOrbitInventory target canonical :=
    inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let atlas : PermutationCycleAtlas permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) := {
    labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
    commutes := actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible }
  have fixed := unrestricted_graph_fixed_native_exponent vertices false permutation
    (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) atlas
  rw [← unrestricted_graph_source_exponent_model] at fixed
  exact fixed

theorem optional_loopless_graph_ENTIRE_permutation_CLASS_sum (vertices : FiniteListing V)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        ((rootedGraphInvariantListing vertices Loopless permutation).elements.length : Int) 0)).sum =
      (unrestrictedGraphCICell false (cyclePartitionNumericProfile vertices.elements.length output) : Int) := by
  classical
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => ((rootedGraphInvariantListing vertices Loopless permutation).elements.length : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => congrArg (fun n : Nat => (n : Int))
      (optional_loopless_graph_fixed_at_COMPLETE_inventory vertices permutation.val profile permutation.property)))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile
    (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  unfold unrestrictedGraphCICell
  rw [Int.natCast_mul, Int.mul_comm]

theorem optional_loopless_graph_ENTIRE_profile_source_sum_IS_Burnside_numerator
    (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => (unrestrictedGraphCICell false
        (cyclePartitionNumericProfile vertices.elements.length partition) : Int))).sum =
      (optionalLooplessGraphBurnsideNumerator vertices : Int) := by
  classical
  let weight := fun permutation : LabelIso V V =>
    ((rootedGraphInvariantListing vertices Loopless permutation).elements.length : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows : ∀ partition : CyclePartition vertices.elements.length,
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      (unrestrictedGraphCICell false (cyclePartitionNumericProfile vertices.elements.length partition) : Int) := by
    intro partition
    have guards : ((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)) =
        ((labelIsoListing vertices).elements.map (fun permutation =>
        if PermutationOrbitInventory vertices permutation = partition.val then weight permutation else 0)) := by
      apply List.map_congr_left
      intro permutation _
      have same : actualCyclePartition vertices permutation = partition ↔
          PermutationOrbitInventory vertices permutation = partition.val :=
        ⟨congrArg Subtype.val, fun equal => Subtype.ext equal⟩
      simp only [same]
    rw [guards]
    exact optional_loopless_graph_ENTIRE_permutation_CLASS_sum vertices partition
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

abbrev A000273Family (n : Nat) := Quotient (graphFamilyPlainSetoid (@Loopless (Fin n)))

noncomputable def a000273FamilyListing (n : Nat) : FiniteListing (A000273Family n) :=
  graphFamilyPlainOrbitListing (finListing n) Loopless

noncomputable def A000273EntryNumber (n : Nat) : Nat := finiteCardinality ⟨a000273FamilyListing n⟩

def A000273Native (n : Nat) : Nat :=
  ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonGraphCiSource false n))).getD n 0).toNat

theorem a000273_ENTIRE_plain_unrooted_family_IS_whole_graph_action_orbits (n : Nat) :
    A000273EntryNumber n = optionalLooplessGraphOrbitCount (finListing n) := by
  rw [A000273EntryNumber, cardinality_from_listing _ (a000273FamilyListing n)]
  let labels := optionalPlainGraphActionOrbitLabels (@Loopless (Fin n)) (optionalLooplessGraphAction (Fin n))
    (fun _ _ => rfl)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem a000273_ENTIRE_actual_SOURCE_Fraction_IS_literal_unrooted_count
    (bound row : Nat) (within : row ≤ bound) :
    (unlabeledOgfSource (pythonGraphCiSource false bound)).getD row 0 = (A000273EntryNumber row : Int) := by
  rw [unlabeled_ogf_source_whole_getter _ row (by rw [python_graph_ci_source_length]; omega),
    python_graph_ci_source_row false bound row (by omega)]
  have observed := python_graph_ci_source_level_whole_observation false row (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  change mkRat (ciSourceRowTotal (pythonGraphCiSourceLevel false row)) (Factorial row) = _
  rw [observed]
  have all := optional_loopless_graph_ENTIRE_profile_source_sum_IS_Burnside_numerator (finListing row)
  rw [fin_listing_length] at all
  change ((oeisArithmeticCyclePartitionListing row).elements.map
    (fun partition => (unrestrictedGraphCICell false (cyclePartitionNumericProfile row partition) : Int))).sum = _ at all
  unfold ciSourceRowTotal ggfProfileTable ggfUnrestrictedProfileSeries
  simp only [List.map_map, Function.comp_def]
  change mkRat (((oeisArithmeticCyclePartitionListing row).elements.map
    (fun partition => (unrestrictedGraphCICell false (cyclePartitionNumericProfile row partition) : Int))).sum) (Factorial row) = _
  rw [all, optional_loopless_graph_ENTIRE_Burnside_numerator, fin_listing_length,
    Int.natCast_mul, a000273_ENTIRE_plain_unrooted_family_IS_whole_graph_action_orbits]
  simpa only [Nat.one_mul] using
    (Rat.mkRat_mul_right (n := (optionalLooplessGraphOrbitCount (finListing row) : Int)) (d := 1)
      (factorial_nonzero row)).trans (mk_rat_integer _)

theorem a000273_ENTIRE_actual_SOURCE_integer_assert (bound : Nat) (x : Rat)
    (member : x ∈ unlabeledOgfSource (pythonGraphCiSource false bound)) : x.den = 1 := by
  obtain ⟨row, within, same⟩ := List.mem_iff_getElem.mp member
  have bounded : row ≤ bound := by
    rw [unlabeled_ogf_source_length, python_graph_ci_source_length] at within
    omega
  rw [← same, List.getElem_eq_getD, a000273_ENTIRE_actual_SOURCE_Fraction_IS_literal_unrooted_count bound row bounded,
    Rat.den_intCast]

theorem a000273_ENTIRE_native_export (n : Nat) : A000273Native n = A000273EntryNumber n := by
  unfold A000273Native unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, unlabeled_ogf_source_length, python_graph_ci_source_length]; omega),
    List.getElem_map, List.getElem_eq_getD,
    a000273_ENTIRE_actual_SOURCE_Fraction_IS_literal_unrooted_count n n (Nat.le_refl n),
    Rat.num_intCast, Int.toNat_natCast]

abbrev A035512Family (n : Nat) :=
  Quotient (graphFamilyPlainSetoid (fun E : Fin n → Fin n → Prop => Strong E ∧ Loopless E))

noncomputable def a035512FamilyListing (n : Nat) : FiniteListing (A035512Family n) :=
  graphFamilyPlainOrbitListing (finListing n) (fun E => Strong E ∧ Loopless E)

noncomputable def A035512EntryNumber (n : Nat) : Nat :=
  if n = 0 then 1 else finiteCardinality ⟨a035512FamilyListing n⟩

def A035512Native (n : Nat) : Nat := if n = 0 then 1 else
  ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource false n))).getD n 0).toNat

theorem a035512_POSITIVE_literal_PLAIN_strong_family_IS_whole_action_orbits (n : Nat) (positive : 0 < n) :
    A035512EntryNumber n = strongGraphOrbitCount (finListing n) false := by
  rw [A035512EntryNumber, ite_eq_right (by omega : n ≠ 0), cardinality_from_listing _ (a035512FamilyListing n)]
  let labels := optionalPlainGraphActionOrbitLabels (fun E : Fin n → Fin n → Prop => Strong E ∧ Loopless E)
    (strongGraphRelabelingAction (Fin n) false) (fun _ _ => rfl)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem a035512_ENTIRE_native_export_with_explicit_published_EMPTY_bootstrap (n : Nat) :
    A035512Native n = A035512EntryNumber n := by
  unfold A035512Native
  by_cases empty : n = 0
  · subst n; rfl
  · rw [ite_eq_right empty]
    have strong := (python_digraph_strong_ordinary_trace_models false n).2 n (Nat.le_refl n)
    change (unlabeledOgfSource (pythonDigraphStrongSource false n)).getD n 0 = strongOrdinaryContentTrace false n at strong
    have counted := strong_ordinary_positive_whole_orbit_count (finListing n) false (by rw [fin_listing_length]; omega)
    rw [fin_listing_length] at counted
    unfold unlabeledOgfToIntsSource
    rw [← List.getElem_eq_getD (h := by rw [List.length_map, unlabeled_ogf_source_length, python_digraph_strong_source_length]; omega),
      List.getElem_map, List.getElem_eq_getD, strong, counted, Rat.num_intCast, Int.toNat_natCast,
      a035512_POSITIVE_literal_PLAIN_strong_family_IS_whole_action_orbits n (by omega)]

theorem a035512_published_EMPTY_is_ONE_while_INTERNAL_Strong_content_is_ZERO :
    A035512Native 0 = 1 ∧ A035512EntryNumber 0 = 1 ∧ strongOrdinaryContentTrace false 0 = 0 :=
  ⟨rfl, rfl, strong_ordinary_content_empty_zero false⟩

theorem a053763_ENTIRE_published_exponent_and_shift_formula (n : Nat) :
    A053763Native n = 2 ^ (n * n - n) ∧ A053763Native n = (1 : Nat) <<< (n * (n - 1)) := by
  unfold A053763Native
  constructor
  · rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · rw [Nat.shiftLeft_eq, Nat.one_mul]

def A053763NativeTable (bound : Nat) : List Nat :=
  List.ofFn (fun n : Fin (bound + 1) => A053763Native n.val)

def A000273NativeTable (bound : Nat) : List Nat :=
  (unlabeledOgfToIntsSource (unlabeledOgfSource (pythonGraphCiSource false bound))).map Int.toNat

def A035512NativeTable (bound : Nat) : List Nat :=
  ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource false bound))).map Int.toNat).set 0 1

theorem a053763_ENTIRE_native_table_getter (bound row : Nat) (within : row ≤ bound) :
    (A053763NativeTable bound).getD row 0 = A053763EntryNumber row := by
  unfold A053763NativeTable
  rw [← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn,
    a053763_ENTIRE_literal_labeled_loopless_graph_count_and_native]

theorem a000273_ENTIRE_native_table_getter (bound row : Nat) (within : row ≤ bound) :
    (A000273NativeTable bound).getD row 0 = A000273EntryNumber row := by
  unfold A000273NativeTable unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, List.length_map,
    unlabeled_ogf_source_length, python_graph_ci_source_length]; omega),
    List.getElem_map, List.getElem_map, List.getElem_eq_getD,
    a000273_ENTIRE_actual_SOURCE_Fraction_IS_literal_unrooted_count bound row within,
    Rat.num_intCast, Int.toNat_natCast]

theorem a035512_ENTIRE_native_table_getter (bound row : Nat) (within : row ≤ bound) :
    (A035512NativeTable bound).getD row 0 = A035512EntryNumber row := by
  unfold A035512NativeTable
  have length : ((unlabeledOgfToIntsSource (unlabeledOgfSource (pythonDigraphStrongSource false bound))).map Int.toNat).length = bound + 1 := by
    rw [List.length_map, unlabeledOgfToIntsSource, List.length_map,
      unlabeled_ogf_source_length, python_digraph_strong_source_length]
  rw [← List.getElem_eq_getD (h := by rw [List.length_set, length]; omega), List.getElem_set]
  by_cases empty : row = 0
  · subst row
    rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (Ne.symm empty), List.getElem_eq_getD 0]
    have strong := (python_digraph_strong_ordinary_trace_models false bound).2 row within
    change (unlabeledOgfSource (pythonDigraphStrongSource false bound)).getD row 0 = strongOrdinaryContentTrace false row at strong
    have counted := strong_ordinary_positive_whole_orbit_count (finListing row) false (by rw [fin_listing_length]; omega)
    rw [fin_listing_length] at counted
    unfold unlabeledOgfToIntsSource
    rw [← List.getElem_eq_getD (h := by rw [List.length_map, List.length_map,
      unlabeled_ogf_source_length, python_digraph_strong_source_length]; omega),
      List.getElem_map, List.getElem_map, List.getElem_eq_getD, strong, counted,
      Rat.num_intCast, Int.toNat_natCast,
      a035512_POSITIVE_literal_PLAIN_strong_family_IS_whole_action_orbits row (by omega)]

theorem optional_three_unrestricted_native_TABLE_lengths (bound : Nat) :
    (A053763NativeTable bound).length = bound + 1 ∧
    (A000273NativeTable bound).length = bound + 1 ∧
    (A035512NativeTable bound).length = bound + 1 := by
  simp only [A053763NativeTable, A000273NativeTable, A035512NativeTable, List.length_ofFn,
    List.length_map, unlabeledOgfToIntsSource, List.length_set, unlabeled_ogf_source_length,
    python_graph_ci_source_length, python_digraph_strong_source_length, and_self]

def optionalDigraphAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A053763" then some (A053763NativeTable bound)
  else if entry = "A000273" then some (A000273NativeTable bound)
  else if entry = "A035512" then some (A035512NativeTable bound) else none

theorem optional_three_unrestricted_LITERAL_ID_and_offset_ZERO_exports (bound : Nat) :
    optionalDigraphAdapterSequence "A053763" bound = some (A053763NativeTable bound) ∧
    optionalDigraphAdapterSequence "A000273" bound = some (A000273NativeTable bound) ∧
    optionalDigraphAdapterSequence "A035512" bound = some (A035512NativeTable bound) := by
  simp only [optionalDigraphAdapterSequence, ite_true, String.reduceEq, ite_false, and_self]

theorem optional_three_unrestricted_UNASSIGNED_ID_is_rejected (entry : String)
    (labeled : entry ≠ "A053763") (unlabeled : entry ≠ "A000273") (strong : entry ≠ "A035512") (bound : Nat) :
    optionalDigraphAdapterSequence entry bound = none := by
  rw [optionalDigraphAdapterSequence, ite_eq_right labeled, ite_eq_right unlabeled, ite_eq_right strong]

theorem a000273_actual_PARTS_GRAPH_cached_SOURCE_after_EVERY_cold_mixed_history
    (requests : List CoreProducerRequest) (n : Nat) :
    ((unlabeledOgfToIntsSource (unlabeledOgfSource
      (coreProducerGraphQuery (coreProducerHistory requests).helpers n false).fst)).getD n 0).toNat =
      A000273EntryNumber n := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  rw [(core_producer_GRAPH_actual_all_natural_levels_IS_same_WHOLE_source_table _ history.1 n false).1]
  exact a000273_ENTIRE_native_export n

theorem a035512_actual_D_E_S_cached_SOURCE_after_EVERY_cold_mixed_history
    (requests : List CoreProducerRequest) (n : Nat) :
    (if n = 0 then 1 else ((unlabeledOgfToIntsSource (unlabeledOgfSource
      (coreProducerAlgebraQuery (coreProducerHistory requests).helpers n false).fst.snd.snd)).getD n 0).toNat) =
      A035512EntryNumber n := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  rw [(core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects _ history.1 n false).1]
  exact a035512_ENTIRE_native_export_with_explicit_published_EMPTY_bootstrap n

abbrev A350794Family (n : Nat) := OeisDegreeSourceSinkFamily false n

noncomputable def A350794EntryNumber (n : Nat) : Nat := OeisDegreeSourceSinkEntryNumber false n

def A350794Native (n : Nat) : Nat := oeisDegreeSourceSinkCoreQuery n false

def A350794CachedQuery (requests : List (Nat × Bool)) (n : Nat) : Nat :=
  oeisDegreeSourceSinkCachedQuery requests n false

def A350794PositiveNativeTable (bound : Nat) : List Nat := oeisDegreeSourceSinkPositiveTable false bound

theorem a350794_literal_UNPOINTED_LOOPLESS_degree_zero_global_source_sink
    (E : V → V → Prop) :
    oeisDegreeSourceSinkEntryPredicate false E ↔
      Loopless E ∧ ∃ source sink,
        Source E source ∧ Sink E sink ∧ Flow E source ∧ ∀ vertex, Reach E vertex sink := Iff.rfl

theorem a350794_ENTIRE_literal_plain_graph_count (n : Nat) (positive : 0 < n) :
    A350794EntryNumber n = finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing false n⟩ := by
  unfold A350794EntryNumber OeisDegreeSourceSinkEntryNumber
  rw [ite_eq_right (by omega : n ≠ 0)]

theorem a350794_ENTIRE_native_export (n : Nat) : A350794Native n = A350794EntryNumber n :=
  oeis_degree_source_sink_whole_core_native_export false n

theorem a350794_ENTIRE_cached_export_after_EVERY_mixed_loop_flag_history
    (requests : List (Nat × Bool)) (n : Nat) : A350794CachedQuery requests n = A350794EntryNumber n :=
  oeis_degree_source_sink_whole_cached_native_export requests false n

theorem a350794_offset_ONE_ENTIRE_positive_table (bound : Nat) :
    (A350794PositiveNativeTable bound).length = bound ∧
    ∀ n, 0 < n → n ≤ bound → (A350794PositiveNativeTable bound).getD (n - 1) 0 = A350794EntryNumber n :=
  ⟨oeis_degree_source_sink_positive_table_length false bound,
    fun n positive within => oeis_degree_source_sink_complete_positive_table_getter false bound n positive within⟩

theorem a350794_singleton_TWO_corrections_and_outside_offset_EMPTY_bootstrap :
    A350794EntryNumber 1 = 1 ∧ A350794EntryNumber 2 = 1 ∧ A350794Native 0 = 1 ∧
      finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing false 0⟩ = 0 :=
  ⟨oeis_degree_source_sink_literal_singleton_count false, oeis_degree_source_sink_literal_two_count false,
    rfl, oeis_degree_source_sink_empty_literal_family false⟩

def optionalFirstFourDigraphAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A350794" then some (A350794PositiveNativeTable bound)
  else optionalDigraphAdapterSequence entry bound

theorem optional_first_FOUR_literal_ID_and_exact_OFFSET_exports (bound : Nat) :
    optionalFirstFourDigraphAdapterSequence "A053763" bound = some (A053763NativeTable bound) ∧
    optionalFirstFourDigraphAdapterSequence "A000273" bound = some (A000273NativeTable bound) ∧
    optionalFirstFourDigraphAdapterSequence "A035512" bound = some (A035512NativeTable bound) ∧
    optionalFirstFourDigraphAdapterSequence "A350794" bound = some (A350794PositiveNativeTable bound) := by
  simp only [optionalFirstFourDigraphAdapterSequence, optionalDigraphAdapterSequence,
    String.reduceEq, ite_true, ite_false, and_self]

theorem optional_first_FOUR_unknown_ID_fails_closed (entry : String)
    (labeled : entry ≠ "A053763") (unlabeled : entry ≠ "A000273")
    (strong : entry ≠ "A035512") (endpoints : entry ≠ "A350794") (bound : Nat) :
    optionalFirstFourDigraphAdapterSequence entry bound = none := by
  rw [optionalFirstFourDigraphAdapterSequence, ite_eq_right endpoints]
  exact optional_three_unrestricted_UNASSIGNED_ID_is_rejected entry labeled unlabeled strong bound

theorem a350794_literal_SOURCE_flag_selector_preserves_LOOPLESS_PLAIN_count
    (dagQuery sourceQuery : Nat → Bool → Nat) (n : Nat) :
    oeisNonisomorphicSingleSourceSelect dagQuery sourceQuery oeisDegreeSourceSinkCoreQuery n true false false =
      some (A350794Native n) :=
  oeis_degree_source_sink_literal_core_flag_selector dagQuery sourceQuery n false


abbrev OptionalRootedStrongGraph (V : Type) := StrongSetAtom V false × V

noncomputable def optionalRootedStrongGraphListing (vertices : FiniteListing V) :
    FiniteListing (OptionalRootedStrongGraph V) := productListing (strongSetAtomListing vertices false) vertices

/-- A physical root is part of the graph, and is carried by the isomorphism. -/
def optionalRootedStrongSetoid (V : Type) : Setoid (OptionalRootedStrongGraph V) where
  r first second := ∃ iso : GraphIso first.fst.val second.fst.val, iso.forward first.snd = second.snd
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.fst.val, rfl⟩,
    fun ⟨iso, root⟩ => ⟨iso.symm, by rw [← root]; exact iso.left_inverse _⟩,
    fun ⟨first, root1⟩ ⟨second, root2⟩ => ⟨first.trans second, by
      change second.forward (first.forward _) = _
      rw [root1, root2]⟩⟩

def optionalRootedStrongAction (V : Type) : FiniteGroupAction (LabelIso V V) (OptionalRootedStrongGraph V) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act labels graph := (strongSetTransportAtom labels graph.fst, labels.forward graph.snd)
  one_act graph := Prod.ext (strong_set_transport_identity graph.fst) rfl
  multiply_act _ _ _ := Prod.ext (Subtype.ext rfl) rfl

theorem optional_rooted_strong_action_ORBIT_is_exact_root_preserving_graph_ISOMORPHISM
    (first second : OptionalRootedStrongGraph V) :
    (∃ labels, (optionalRootedStrongAction V).act labels first = second) ↔
      (optionalRootedStrongSetoid V).r first second := by
  constructor
  · rintro ⟨labels, same⟩
    have edges := congrArg (fun graph : OptionalRootedStrongGraph V => graph.fst.val) same
    refine ⟨{
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := by
        intro a b
        rw [← edges]
        exact (transportedRelationIso labels first.fst.val).edge_iff a b }, congrArg Prod.snd same⟩
  · rintro ⟨iso, roots⟩
    let labels : LabelIso V V := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
    refine ⟨labels, Prod.ext (Subtype.ext ?_) roots⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

def optionalRootedStrongActionOrbitLabels (V : Type) :
    LabelIso (GroupActionOrbit (optionalRootedStrongAction V)) (Quotient (optionalRootedStrongSetoid V)) where
  forward := Quotient.lift (fun graph => Quotient.mk _ graph) (by
    intro first second related
    exact Quotient.sound ((optional_rooted_strong_action_ORBIT_is_exact_root_preserving_graph_ISOMORPHISM first second).mp related))
  backward := Quotient.lift (fun graph => groupActionOrbitClass (optionalRootedStrongAction V) graph) (by
    intro first second related
    exact Quotient.sound ((optional_rooted_strong_action_ORBIT_is_exact_root_preserving_graph_ISOMORPHISM first second).mpr related))
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

def optionalRootedStrongFixedLabels (permutation : LabelIso V V) :
    LabelIso {graph : OptionalRootedStrongGraph V // (optionalRootedStrongAction V).act permutation graph = graph}
      (PointedStrongFixedGraph permutation false) where
  forward graph := (⟨graph.val.fst, (strong_set_atom_fixed_iff permutation graph.val.fst).mp (congrArg Prod.fst graph.property)⟩,
    ⟨graph.val.snd, congrArg Prod.snd graph.property⟩)
  backward graph := ⟨(graph.fst.val, graph.snd.val),
    Prod.ext ((strong_set_atom_fixed_iff permutation graph.fst.val).mpr graph.fst.property) graph.snd.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem optional_rooted_strong_ALL_actual_action_fixed_points_ARE_pointed_Strong_cells
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (groupActionFixedPointListing (optionalRootedStrongAction V) (optionalRootedStrongGraphListing vertices) permutation).elements.length =
      finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation false⟩ := by
  rw [cardinality_from_listing _ (pointedStrongFixedGraphListing vertices permutation false)]
  exact bijection_listing_length _ _ (optionalRootedStrongFixedLabels permutation).forward
    (optionalRootedStrongFixedLabels permutation).backward (optionalRootedStrongFixedLabels permutation).left_inverse
    (optionalRootedStrongFixedLabels permutation).right_inverse

noncomputable def optionalRootedStrongOrbitCount (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (optionalRootedStrongAction V) (optionalRootedStrongGraphListing vertices)).elements.length

noncomputable def optionalRootedStrongBurnsideNumerator (vertices : FiniteListing V) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation false⟩)).sum

theorem optional_rooted_strong_ENTIRE_actual_Burnside_numerator (vertices : FiniteListing V) :
    optionalRootedStrongBurnsideNumerator vertices =
      optionalRootedStrongOrbitCount vertices * Factorial vertices.elements.length := by
  have values := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => optional_rooted_strong_ALL_actual_action_fixed_points_ARE_pointed_Strong_cells vertices permutation))
  have counted := finite_group_burnside_sum (optionalRootedStrongAction V) (labelIsoListing vertices)
    (optionalRootedStrongGraphListing vertices)
  rw [label_iso_listing_factorial] at counted
  exact values.symm.trans counted

theorem optional_rooted_strong_ENTIRE_permutation_CLASS_sum (vertices : FiniteListing V)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        (finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation false⟩ : Int) 0)).sum =
      endpointClassProfileSeries (endpointPointContent (fun profile => (actualStrongProfileCount false profile : Int)))
        vertices.elements.length output := by
  classical
  have weighted := strong_graph_whole_permutation_class_sum vertices false output
  have rows : ((labelIsoListing vertices).elements.map (fun permutation =>
      if PermutationOrbitInventory vertices permutation = output.val then
        (finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation false⟩ : Int) else 0)) =
      ((labelIsoListing vertices).elements.map (fun permutation =>
        (if PermutationOrbitInventory vertices permutation = output.val then
          (finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation false⟩ : Int) else 0) * (output.val 1 : Int))) := by
    apply List.map_congr_left
    intro permutation _
    by_cases same : PermutationOrbitInventory vertices permutation = output.val
    · rw [ite_eq_left same, ite_eq_left same, pointed_strong_fixed_graph_whole_count, same, Int.natCast_mul]
    · rw [ite_eq_right same, ite_eq_right same, Int.zero_mul]
  rw [rows, sum_map_mul_right_integer, weighted]
  unfold endpointClassProfileSeries endpointPointContent actualStrongClassCoefficient
  rw [Int.natCast_mul, Int.mul_assoc]
  rfl

theorem optional_rooted_strong_ENTIRE_profile_source_sum_IS_actual_Burnside_numerator
    (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => endpointClassProfileSeries
        (endpointPointContent (fun profile => (actualStrongProfileCount false profile : Int)))
          vertices.elements.length partition)).sum = (optionalRootedStrongBurnsideNumerator vertices : Int) := by
  classical
  let weight := fun permutation : LabelIso V V =>
    (finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation false⟩ : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows : ∀ partition : CyclePartition vertices.elements.length,
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      endpointClassProfileSeries (endpointPointContent (fun profile => (actualStrongProfileCount false profile : Int)))
        vertices.elements.length partition := by
    intro partition
    have guards : ((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)) =
        ((labelIsoListing vertices).elements.map (fun permutation =>
        if PermutationOrbitInventory vertices permutation = partition.val then weight permutation else 0)) := by
      apply List.map_congr_left
      intro permutation _
      have same : actualCyclePartition vertices permutation = partition ↔ PermutationOrbitInventory vertices permutation = partition.val :=
        ⟨congrArg Subtype.val, fun equal => Subtype.ext equal⟩
      simp only [same]
    rw [guards]
    exact optional_rooted_strong_ENTIRE_permutation_CLASS_sum vertices partition
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

abbrev A049387Family (n : Nat) := Quotient (optionalRootedStrongSetoid (Fin n))

noncomputable def a049387FamilyListing (n : Nat) : FiniteListing (A049387Family n) :=
  quotientListing (optionalRootedStrongGraphListing (finListing n)) (optionalRootedStrongSetoid (Fin n))

noncomputable def A049387EntryNumber (n : Nat) : Nat := finiteCardinality ⟨a049387FamilyListing n⟩

def A049387FractionSource (bound : Nat) : List Rat :=
  unlabeledOgfSource (pointCiSource (pythonDigraphStrongSource false bound))

def A049387Native (n : Nat) : Nat := ((unlabeledOgfToIntsSource (A049387FractionSource n)).getD n 0).toNat

def A049387PositiveNativeTable (bound : Nat) : List Nat :=
  let values := unlabeledOgfToIntsSource (A049387FractionSource bound)
  List.ofFn (fun index : Fin bound => (values.getD (index.val + 1) 0).toNat)

theorem a049387_ENTIRE_literal_root_preserving_quotient_IS_whole_action_orbits (n : Nat) :
    A049387EntryNumber n = optionalRootedStrongOrbitCount (finListing n) := by
  rw [A049387EntryNumber, cardinality_from_listing _ (a049387FamilyListing n)]
  let labels := optionalRootedStrongActionOrbitLabels (Fin n)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem a049387_ENTIRE_actual_POINTED_Strong_source_Fraction_IS_literal_rooted_count
    (bound row : Nat) (within : row ≤ bound) :
    (A049387FractionSource bound).getD row 0 = (A049387EntryNumber row : Int) := by
  have source := (endpoint_native_whole_ordinary_models bound _ _
    (python_doubly_pointed_Pt_whole_models false bound)).2 row within
  change (A049387FractionSource bound).getD row 0 = _ at source
  rw [source]
  unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable
  simp only [List.map_map, Function.comp_def]
  have all := optional_rooted_strong_ENTIRE_profile_source_sum_IS_actual_Burnside_numerator (finListing row)
  rw [fin_listing_length] at all
  rw [all, optional_rooted_strong_ENTIRE_actual_Burnside_numerator, fin_listing_length,
    Int.natCast_mul, a049387_ENTIRE_literal_root_preserving_quotient_IS_whole_action_orbits]
  simpa only [Nat.one_mul] using
    (Rat.mkRat_mul_right (n := (optionalRootedStrongOrbitCount (finListing row) : Int)) (d := 1)
      (factorial_nonzero row)).trans (mk_rat_integer _)

theorem a049387_ENTIRE_actual_POINTED_Strong_source_integer_assert (bound : Nat)
    (x : Rat) (member : x ∈ A049387FractionSource bound) : x.den = 1 := by
  obtain ⟨row, within, same⟩ := List.mem_iff_getElem.mp member
  have bounded : row ≤ bound := by
    rw [A049387FractionSource, unlabeled_ogf_source_length, pointCiSource, ci_source_mark_length,
      python_digraph_strong_source_length] at within
    omega
  rw [← same, List.getElem_eq_getD,
    a049387_ENTIRE_actual_POINTED_Strong_source_Fraction_IS_literal_rooted_count bound row bounded, Rat.den_intCast]

theorem a049387_ENTIRE_native_export (n : Nat) : A049387Native n = A049387EntryNumber n := by
  unfold A049387Native unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, A049387FractionSource, unlabeled_ogf_source_length,
    pointCiSource, ci_source_mark_length, python_digraph_strong_source_length]; omega),
    List.getElem_map, List.getElem_eq_getD,
    a049387_ENTIRE_actual_POINTED_Strong_source_Fraction_IS_literal_rooted_count n n (Nat.le_refl n),
    Rat.num_intCast, Int.toNat_natCast]

theorem a049387_offset_ONE_ENTIRE_positive_table (bound : Nat) :
    (A049387PositiveNativeTable bound).length = bound ∧
      ∀ n, 0 < n → n ≤ bound → (A049387PositiveNativeTable bound).getD (n - 1) 0 = A049387EntryNumber n := by
  refine ⟨List.length_ofFn, ?_⟩
  intro n positive within
  rw [← List.getElem_eq_getD (h := by rw [A049387PositiveNativeTable, List.length_ofFn]; omega)]
  unfold A049387PositiveNativeTable
  rw [List.getElem_ofFn, show n - 1 + 1 = n from by omega]
  unfold unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, A049387FractionSource, unlabeled_ogf_source_length,
    pointCiSource, ci_source_mark_length, python_digraph_strong_source_length]; omega),
    List.getElem_map, List.getElem_eq_getD,
    a049387_ENTIRE_actual_POINTED_Strong_source_Fraction_IS_literal_rooted_count bound n within,
    Rat.num_intCast, Int.toNat_natCast]

theorem a049387_actual_D_E_S_cached_POINTED_Strong_SOURCE_after_EVERY_cold_mixed_history
    (requests : List CoreProducerRequest) (n : Nat) :
    ((unlabeledOgfToIntsSource (unlabeledOgfSource (pointCiSource
      (coreProducerAlgebraQuery (coreProducerHistory requests).helpers n false).fst.snd.snd))).getD n 0).toNat =
      A049387EntryNumber n := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  rw [(core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects _ history.1 n false).1]
  exact a049387_ENTIRE_native_export n

def optionalFirstFiveDigraphAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A049387" then some (A049387PositiveNativeTable bound)
  else optionalFirstFourDigraphAdapterSequence entry bound

theorem a049387_literal_ID_offset_ONE_selector (bound : Nat) :
    optionalFirstFiveDigraphAdapterSequence "A049387" bound = some (A049387PositiveNativeTable bound) := by
  rw [optionalFirstFiveDigraphAdapterSequence, ite_eq_left rfl]

theorem optional_first_FIVE_unknown_ID_fails_closed (entry : String)
    (labeled : entry ≠ "A053763") (unlabeled : entry ≠ "A000273")
    (strong : entry ≠ "A035512") (endpoints : entry ≠ "A350794") (rooted : entry ≠ "A049387") (bound : Nat) :
    optionalFirstFiveDigraphAdapterSequence entry bound = none := by
  rw [optionalFirstFiveDigraphAdapterSequence, ite_eq_right rooted]
  exact optional_first_FOUR_unknown_ID_fails_closed entry labeled unlabeled strong endpoints bound

end ReducibleFlow.Formal

