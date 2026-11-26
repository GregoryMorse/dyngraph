module
public import OeisOptionalDigraphAdapters
public import OeisOptionalDAGMarginals
public import EquivariantHeaderSourceRecurrence
public import NumericCycleVectorEnumeration
public import NumericCycleVectorGrouping
public import InvariantSubsetOrbitCounting
public import NumericQuotientCycleProfiles

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {V W : Type}

theorem unrestricted_DAG_identity_header_condensation (E : V → V → Prop) :
    headerCondensation (fun v : V => v) E = E := by
  funext a b
  apply propext
  exact ⟨fun ⟨tail, same, edge⟩ => same ▸ edge, fun edge => ⟨a, rfl, edge⟩⟩

abbrev UnrestrictedFixedDAG (permutation : LabelIso V V) :=
  {graph : DAGraph V // PermutationInvariant permutation graph.val}

noncomputable def unrestrictedFixedDAGListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (UnrestrictedFixedDAG permutation) :=
  subtypeListing (acyclicGraphListing vertices) _

noncomputable def UnrestrictedFixedDAGNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨unrestrictedFixedDAGListing vertices permutation⟩

def unrestrictedDAGIdentityHeaderLabels (permutation : LabelIso V V) :
    LabelIso (UnrestrictedFixedDAG permutation)
      (EquivariantAcyclicHeaderGraph (fun v : V => v) permutation permutation) where
  forward graph := ⟨⟨graph.val.val,
    (fun a b edge same => graph.val.property a b edge (same ▸ Reach.refl)),
    by rw [unrestricted_DAG_identity_header_condensation]; exact graph.val.property⟩, graph.property⟩
  backward graph := ⟨⟨graph.val.val, by
    have acyclic := graph.val.property.2
    rw [unrestricted_DAG_identity_header_condensation] at acyclic
    exact acyclic⟩, graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem unrestricted_DAG_identity_header_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing vertices vertices (fun v : V => v) permutation permutation⟩ =
      UnrestrictedFixedDAGNumber vertices permutation := by
  let labels := unrestrictedDAGIdentityHeaderLabels permutation
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

/-- Actual fixed DAGs are in bijection with the original source-layer/core/cross data. -/
theorem unrestricted_DAG_ENTIRE_selected_SOURCE_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) selected =
      UnrestrictedFixedDAGNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) *
      2 ^ OrbitInventoryEdgeKernel
        (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) := by
  let left := subtypeListing vertices selected.val
  let right := subtypeListing vertices (fun v => ¬ selected.val v)
  let first := invariantSubsetPermutation permutation selected
  let second := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  change finiteCardinality ⟨equivariantAcyclicHeaderGraphListing right right (fun v => v) second second⟩ *
    finiteCardinality ⟨invariantPredicateListing (productListing left right) (first.product second)⟩ = _
  erw [unrestricted_DAG_identity_header_count right second,
    finite_invariant_cross_edge_inventory_kernel left right first second left.elements.length right.elements.length
      (finite_permutation_orbit_length_bounded left first) (finite_permutation_orbit_length_bounded right second)]

/-- A genuine unrestricted fixed-family recurrence, retaining every physical
source orbit; no prescribed condensation/grammar or finite-prefix premise. -/
theorem unrestricted_DAG_ALL_original_fixed_graphs_SOURCE_orbit_recurrence
    (vertices : FiniteListing V) (permutation : LabelIso V V) (nonempty : Nonempty V) :
    (UnrestrictedFixedDAGNumber vertices permutation : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        nonemptySourceSign (selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements
          ((invariantPredicateOrbitLabels permutation).forward selected)) *
        (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) selected : Int))).sum := by
  have recurrence := equivariant_header_source_recurrence vertices vertices (fun v : V => v)
    permutation permutation (fun _ => rfl) nonempty
  rw [unrestricted_DAG_identity_header_count] at recurrence
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let labels := invariantPredicateOrbitLabels permutation
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  have moved := weighted_sum_relabel_integer (predicateListing orbits.elements orbits.complete)
    (invariantPredicateListing vertices permutation) labels.symm
    (fun selected => nonemptySourceSign (selectionSize orbits.elements selected) *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl)
        (labels.backward selected) : Int))
    (fun selected => nonemptySourceSign (selectionSize orbits.elements (labels.forward selected)) *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) selected : Int))
    (by intro selected; change _ = nonemptySourceSign (selectionSize orbits.elements (labels.forward (labels.backward selected))) * _
        erw [labels.right_inverse]; rfl)
  rw [elements] at moved
  exact recurrence.trans moved

def unrestrictedDAGFixedTransportLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (UnrestrictedFixedDAG first) (UnrestrictedFixedDAG second) where
  forward graph := ⟨transportDAG labels graph.val,
    transported_permutation_invariant labels first second commutes graph.property⟩
  backward graph := ⟨transportDAG labels.symm graph.val,
    transported_permutation_invariant labels.symm second first
      (conjugate_backward_commutes labels first second commutes) graph.property⟩
  left_inverse graph := Subtype.ext (transported_dag_roundtrip labels graph.val)
  right_inverse graph := Subtype.ext (transported_dag_roundtrip labels.symm graph.val)

theorem unrestricted_DAG_FIXED_count_conjugacy (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    UnrestrictedFixedDAGNumber source first = UnrestrictedFixedDAGNumber target second := by
  let iso := unrestrictedDAGFixedTransportLabels labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

noncomputable def unrestrictedDAGProfileNumber (profile : NumericCycleProfile) : Nat :=
  UnrestrictedFixedDAGNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem unrestricted_DAG_ENTIRE_FIXED_count_AT_complete_numeric_inventory
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    UnrestrictedFixedDAGNumber vertices permutation = unrestrictedDAGProfileNumber profile := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile inventory
  exact unrestricted_DAG_FIXED_count_conjugacy vertices _ labels permutation _
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile inventory)


theorem unrestricted_DAG_profile_number_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    unrestrictedDAGProfileNumber first = unrestrictedDAGProfileNumber second :=
  unrestricted_DAG_ENTIRE_FIXED_count_AT_complete_numeric_inventory _ _ second
    ((numeric_cycle_profile_permutation_inventory first).trans same)

noncomputable def unrestrictedDAGSourceTerm (selected remainder : NumericCycleProfile) : Int :=
  nonemptySourceSign (numericCycleProfileCycleCount selected) *
    (unrestrictedDAGProfileNumber remainder : Int) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity remainder.multiplicity : Nat)

theorem unrestricted_DAG_SOURCE_term_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) :
    unrestrictedDAGSourceTerm firstSelected firstRemainder = unrestrictedDAGSourceTerm secondSelected secondRemainder := by
  unfold unrestrictedDAGSourceTerm
  rw [numeric_cycle_profile_cycle_count_invariant firstSelected secondSelected sameSelected,
    unrestricted_DAG_profile_number_inventory_invariant firstRemainder secondRemainder sameRemainder,
    numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder, sameSelected, sameRemainder]

theorem unrestricted_DAG_actual_physical_SOURCE_term_IS_complete_numeric_term
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    nonemptySourceSign (selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward selected)) *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) selected : Int) =
    unrestrictedDAGSourceTerm (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected) := by
  have orbitCount := invariant_subset_orbit_count vertices permutation selected
  erw [cardinality_from_listing _ (permutationOrbitListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected))] at orbitCount
  have cycles := actual_numeric_cycle_profile_cycle_count (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)
  rw [orbitCount] at cycles
  rw [unrestricted_DAG_ENTIRE_selected_SOURCE_factor]
  unfold unrestrictedDAGSourceTerm actualMarkedNumericProfile actualUnmarkedNumericProfile
  erw [cycles, actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_weight,
    actual_permutation_numeric_profile_inventory, actual_permutation_numeric_profile_inventory,
    ← unrestricted_DAG_ENTIRE_FIXED_count_AT_complete_numeric_inventory
      (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) rfl,
    Int.natCast_mul, Int.mul_assoc]

noncomputable def unrestrictedDAGCycleSelectionTerm (profile : NumericCycleProfile)
    (chosen : NumericCycleProfileIndex profile → Prop) : Int :=
  let marked := (cycleAtlasInvariantSelectionLabels (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile)).backward chosen
  unrestrictedDAGSourceTerm
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) marked)
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) marked)

theorem unrestricted_DAG_cycle_selection_term_depends_on_ENTIRE_histogram
    (profile : NumericCycleProfile) (first second : NumericCycleProfileIndex profile → Prop)
    (same : fiberSelectionVector (numericCycleProfileIndexListing profile) (fun i => i.fst) first =
      fiberSelectionVector (numericCycleProfileIndexListing profile) (fun i => i.fst) second) :
    unrestrictedDAGCycleSelectionTerm profile first = unrestrictedDAGCycleSelectionTerm profile second := by
  let permutation := numericCycleProfilePermutation profile
  let sizes := numericCycleProfileIndexLength profile
  let positive := numeric_cycle_profile_index_positive profile
  let atlas := numericCycleProfileAtlas profile
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  let markedFirst := labels.backward first
  let markedSecond := labels.backward second
  have histogram : cycleSelectionHistogram (numericCycleProfileIndexListing profile) permutation sizes positive atlas
      (fun i => i.fst) markedFirst = cycleSelectionHistogram (numericCycleProfileIndexListing profile)
      permutation sizes positive atlas (fun i => i.fst) markedSecond := by
    unfold cycleSelectionHistogram
    rw [show labels.forward markedFirst = first from labels.right_inverse first,
      show labels.forward markedSecond = second from labels.right_inverse second]
    exact same
  let exchange := cycleHistogramSelectionConjugacy (numericCycleProfileIndexListing profile) permutation sizes positive atlas
    (fun i => i.fst) (fun _ _ eq => congrArg Fin.val eq) markedFirst markedSecond histogram
  have commutes := cycle_histogram_selection_conjugacy_commutes (numericCycleProfileIndexListing profile)
    permutation sizes positive atlas (fun i => i.fst) (fun _ _ eq => congrArg Fin.val eq) markedFirst markedSecond histogram
  have compatible := fun v => (cycle_histogram_selection_conjugacy_selected (numericCycleProfileIndexListing profile)
    permutation sizes positive atlas (fun i => i.fst) (fun _ _ eq => congrArg Fin.val eq) markedFirst markedSecond histogram v).symm
  exact unrestricted_DAG_SOURCE_term_inventory_invariant _ _ _ _
    (actual_marked_numeric_profile_relabel _ _ exchange permutation permutation commutes markedFirst markedSecond compatible)
    (actual_unmarked_numeric_profile_relabel _ _ exchange permutation permutation commutes markedFirst markedSecond compatible)

noncomputable def unrestrictedDAGHistogramValue (profile : NumericCycleProfile) :
    FiberSelectionVector (numericCycleProfileIndexListing profile) (fun i => i.fst) → Int :=
  fiberConstantIntegerValue (fiberSelectionVector (numericCycleProfileIndexListing profile) (fun i => i.fst))
    (unrestrictedDAGCycleSelectionTerm profile)

theorem unrestricted_DAG_histogram_value_at_ALL_actual_cycle_subsets (profile : NumericCycleProfile)
    (chosen : NumericCycleProfileIndex profile → Prop) :
    unrestrictedDAGHistogramValue profile
      (fiberSelectionVector (numericCycleProfileIndexListing profile) (fun i => i.fst) chosen) =
      unrestrictedDAGCycleSelectionTerm profile chosen :=
  fiber_constant_integer_value_at _ _ (unrestricted_DAG_cycle_selection_term_depends_on_ENTIRE_histogram profile) chosen

theorem unrestricted_DAG_histogram_value_at_canonical_numeric_selection (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    unrestrictedDAGHistogramValue profile ((numericCycleSelectionVectorLabels profile).forward selected) =
      unrestrictedDAGSourceTerm (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected) := by
  rw [← numeric_cycle_prefix_selection_vector profile selected,
    unrestricted_DAG_histogram_value_at_ALL_actual_cycle_subsets]
  exact unrestricted_DAG_SOURCE_term_inventory_invariant _ _ _ _
    (numeric_cycle_selection_actual_marked_profile profile selected)
    (numeric_cycle_selection_actual_unmarked_profile profile selected)


/-- Exact multiplicity-vector source recurrence for every unrestricted cycle profile. -/
theorem unrestricted_DAG_ENTIRE_numeric_cycle_VECTOR_source_recurrence (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) :
    (unrestrictedDAGProfileNumber profile : Int) =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          unrestrictedDAGSourceTerm (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  let cycles := numericCycleProfileIndexListing profile
  let labels := cycleAtlasInvariantSelectionLabels permutation (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
  have physical := unrestricted_DAG_ALL_original_fixed_graphs_SOURCE_orbit_recurrence vertices permutation
    (numeric_cycle_profile_vertices_nonempty profile positive)
  have terms := congrArg List.sum (List.map_congr_left (l := (invariantPredicateListing vertices permutation).elements)
    (fun selected _ => unrestricted_DAG_actual_physical_SOURCE_term_IS_complete_numeric_term vertices permutation selected))
  have moved := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => unrestrictedDAGSourceTerm (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected))
    (unrestrictedDAGCycleSelectionTerm profile) (by
      intro selected
      change _ = unrestrictedDAGSourceTerm
        (actualMarkedNumericProfile vertices permutation (labels.backward (labels.forward selected)))
        (actualUnmarkedNumericProfile vertices permutation (labels.backward (labels.forward selected)))
      rw [labels.left_inverse])
  have values := congrArg List.sum (List.map_congr_left (l := (predicateListing cycles.elements cycles.complete).elements)
    (fun chosen _ => (unrestricted_DAG_histogram_value_at_ALL_actual_cycle_subsets profile chosen).symm))
  have grouped := subset_fiber_binomial_grouping cycles (finListing (profile.bound + 1)) (fun i => i.fst)
    (unrestrictedDAGHistogramValue profile)
  have numeric := numeric_cycle_vector_histogram_sum profile (unrestrictedDAGHistogramValue profile)
    (fun selected => unrestrictedDAGSourceTerm (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))
    (unrestricted_DAG_histogram_value_at_canonical_numeric_selection profile)
  exact physical.trans (terms.trans (moved.trans (values.trans (grouped.trans numeric))))

theorem unrestricted_DAG_zero_weight_cycle_count (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile = 0) :
    numericCycleProfileCycleCount profile = 0 := by
  rw [numericCycleProfileCycleCount, empty]
  change profile.multiplicity 0 + 0 = 0
  rw [profile.zero]

theorem unrestricted_DAG_empty_profile_graph_count (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile = 0) :
    unrestrictedDAGProfileNumber profile = 1 := by
  let vertices := numericCycleProfileVertexListing profile
  have length : vertices.elements.length = 0 := (numeric_cycle_profile_vertex_weight profile).trans empty
  have noVertices (vertex : NumericCycleProfileVertex profile) : False := by
    have member := vertices.complete vertex
    rw [List.eq_nil_of_length_eq_zero length] at member
    cases member
  let point : UnrestrictedFixedDAG (numericCycleProfilePermutation profile) :=
    ⟨⟨fun _ _ => False, fun _ _ edge _ => edge⟩, fun _ _ => Iff.rfl⟩
  have unique (other : UnrestrictedFixedDAG (numericCycleProfilePermutation profile)) : other = point := by
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    exact False.elim (noVertices a)
  exact finite_listing_unique_cardinality (unrestrictedFixedDAGListing vertices (numericCycleProfilePermutation profile)) point unique

/-- Unfuelled strict-size arithmetic evaluation of the full original fixed-DAG family. -/
def unrestrictedDAGFixedNative (profile : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight profile = 0 then 1 else
    ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
      if positive : 0 < numericCycleProfileWeight (numericCycleSelectedProfile profile selected) then
        numericCycleSelectionBinomial profile selected *
          nonemptySourceSign (numericCycleProfileCycleCount (numericCycleSelectedProfile profile selected)) *
          unrestrictedDAGFixedNative (numericCycleRemainderProfile profile selected) *
          (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight (numericCycleSelectedProfile profile selected))
            (numericCycleProfileWeight (numericCycleRemainderProfile profile selected))
            (numericCycleSelectedProfile profile selected).multiplicity
            (numericCycleRemainderProfile profile selected).multiplicity : Nat)
      else 0)).sum
termination_by numericCycleProfileWeight profile
decreasing_by exact numeric_remainder_profile_weight_lt _ _ positive

theorem unrestricted_DAG_ENTIRE_unfuelled_native_IS_original_FIXED_graph_count (profile : NumericCycleProfile) :
    unrestrictedDAGFixedNative profile = (unrestrictedDAGProfileNumber profile : Int) := by
  have main : ∀ n, ∀ profile, numericCycleProfileWeight profile = n →
      unrestrictedDAGFixedNative profile = (unrestrictedDAGProfileNumber profile : Int) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro profile size
      rw [unrestrictedDAGFixedNative]
      by_cases empty : numericCycleProfileWeight profile = 0
      · rw [if_pos empty, unrestricted_DAG_empty_profile_graph_count profile empty]
        rfl
      · rw [if_neg empty, unrestricted_DAG_ENTIRE_numeric_cycle_VECTOR_source_recurrence profile (by omega),
          numeric_cycle_vector_arithmetic_integer_sum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro selected _
        by_cases positive : 0 < numericCycleProfileWeight (numericCycleSelectedProfile profile selected)
        · rw [dif_pos positive, ih _ (by have smaller := numeric_remainder_profile_weight_lt profile selected positive; omega) _ rfl]
          unfold unrestrictedDAGSourceTerm
          simp only [Int.mul_assoc]
        · rw [dif_neg positive]
          have zero : numericCycleProfileWeight (numericCycleSelectedProfile profile selected) = 0 := by omega
          simp only [unrestrictedDAGSourceTerm, unrestricted_DAG_zero_weight_cycle_count _ zero,
            nonemptySourceSign, ite_true, Int.zero_mul, Int.mul_zero]
  exact main _ profile rfl


def unrestrictedDAGAction (V : Type) : FiniteGroupAction (LabelIso V V) (DAGraph V) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act := transportDAG
  one_act _ := Subtype.ext rfl
  multiply_act _ _ _ := Subtype.ext rfl

theorem unrestricted_DAG_action_FIXED_iff (permutation : LabelIso V V) (graph : DAGraph V) :
    (unrestrictedDAGAction V).act permutation graph = graph ↔ PermutationInvariant permutation graph.val := by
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

noncomputable def unrestrictedDAGBurnsideNumerator (vertices : FiniteListing V) : Nat :=
  ((labelIsoListing vertices).elements.map (UnrestrictedFixedDAGNumber vertices)).sum

noncomputable def unrestrictedDAGOrbitCount (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (unrestrictedDAGAction V) (acyclicGraphListing vertices)).elements.length

theorem unrestricted_DAG_ENTIRE_Burnside_numerator (vertices : FiniteListing V) :
    unrestrictedDAGBurnsideNumerator vertices = unrestrictedDAGOrbitCount vertices * Factorial vertices.elements.length := by
  have fixed (permutation : LabelIso V V) :
      (groupActionFixedPointListing (unrestrictedDAGAction V) (acyclicGraphListing vertices) permutation).elements.length =
        UnrestrictedFixedDAGNumber vertices permutation := by
    rw [UnrestrictedFixedDAGNumber, cardinality_from_listing _ (unrestrictedFixedDAGListing vertices permutation)]
    exact bijection_listing_length _ _
      (fun graph => ⟨graph.val, (unrestricted_DAG_action_FIXED_iff permutation graph.val).mp graph.property⟩)
      (fun graph => ⟨graph.val, (unrestricted_DAG_action_FIXED_iff permutation graph.val).mpr graph.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  have counted := finite_group_burnside_sum (unrestrictedDAGAction V) (labelIsoListing vertices) (acyclicGraphListing vertices)
  rw [label_iso_listing_factorial] at counted
  exact (congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => fixed permutation))).symm.trans counted

def unrestrictedDAGCINativeCell (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * unrestrictedDAGFixedNative profile

theorem unrestricted_DAG_ENTIRE_permutation_CLASS_sum (vertices : FiniteListing V)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      if PermutationOrbitInventory vertices permutation = output.val then
        (UnrestrictedFixedDAGNumber vertices permutation : Int) else 0)).sum =
      unrestrictedDAGCINativeCell (cyclePartitionNumericProfile vertices.elements.length output) := by
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => (UnrestrictedFixedDAGNumber vertices permutation : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => congrArg (fun n : Nat => (n : Int))
      (unrestricted_DAG_ENTIRE_FIXED_count_AT_complete_numeric_inventory vertices permutation.val profile permutation.property)))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count, unrestrictedDAGCINativeCell, unrestricted_DAG_ENTIRE_unfuelled_native_IS_original_FIXED_graph_count, Int.mul_comm]

theorem unrestricted_DAG_ENTIRE_native_class_sum_IS_Burnside_numerator (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => unrestrictedDAGCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition))).sum =
      (unrestrictedDAGBurnsideNumerator vertices : Int) := by
  let weight := fun permutation : LabelIso V V => (UnrestrictedFixedDAGNumber vertices permutation : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows (partition : CyclePartition vertices.elements.length) :
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      unrestrictedDAGCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition) := by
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
    exact unrestricted_DAG_ENTIRE_permutation_CLASS_sum vertices partition
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

abbrev A003087Family (n : Nat) := Quotient (graphFamilyPlainSetoid (@Acyclic (Fin n)))

noncomputable def a003087FamilyListing (n : Nat) : FiniteListing (A003087Family n) :=
  graphFamilyPlainOrbitListing (finListing n) Acyclic

noncomputable def A003087EntryNumber (n : Nat) : Nat := finiteCardinality ⟨a003087FamilyListing n⟩

def A003087RawNative (n : Nat) : Int :=
  ((oeisArithmeticCyclePartitionListing n).elements.map
    (fun partition => unrestrictedDAGCINativeCell (cyclePartitionNumericProfile n partition))).sum

def A003087Native (n : Nat) : Nat := (A003087RawNative n).toNat / Factorial n

theorem a003087_ENTIRE_plain_DAG_family_IS_actual_graph_action_orbits (n : Nat) :
    A003087EntryNumber n = unrestrictedDAGOrbitCount (finListing n) := by
  rw [A003087EntryNumber, cardinality_from_listing _ (a003087FamilyListing n)]
  let labels := optionalPlainGraphActionOrbitLabels (@Acyclic (Fin n)) (unrestrictedDAGAction (Fin n)) (fun _ _ => rfl)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem a003087_ENTIRE_RAW_native_IS_exact_class_weighted_original_graph_count_before_DIVISION (n : Nat) :
    A003087RawNative n = (A003087EntryNumber n * Factorial n : Nat) := by
  have counted := unrestricted_DAG_ENTIRE_native_class_sum_IS_Burnside_numerator (finListing n)
  rw [fin_listing_length] at counted
  change A003087RawNative n = _ at counted
  rw [unrestricted_DAG_ENTIRE_Burnside_numerator, fin_listing_length,
    ← a003087_ENTIRE_plain_DAG_family_IS_actual_graph_action_orbits] at counted
  exact counted

theorem a003087_ENTIRE_native_exact_plain_unrooted_unlabeled_DAG_quotient (n : Nat) :
    A003087Native n = A003087EntryNumber n := by
  unfold A003087Native
  rw [a003087_ENTIRE_RAW_native_IS_exact_class_weighted_original_graph_count_before_DIVISION, Int.toNat_natCast,
    Nat.mul_div_cancel _ (factorial_positive n)]

theorem a003087_ENTIRE_RAW_native_IS_NONNEGATIVE_and_DIVISIBLE_without_clamping (n : Nat) :
    0 ≤ A003087RawNative n ∧ Factorial n ∣ (A003087RawNative n).toNat := by
  rw [a003087_ENTIRE_RAW_native_IS_exact_class_weighted_original_graph_count_before_DIVISION, Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _, ⟨A003087EntryNumber n, Nat.mul_comm _ _⟩⟩


abbrev UnrestrictedDAGNativeCache := List (Nat × Nat)

noncomputable def UnrestrictedDAGNativeCacheModels (cache : UnrestrictedDAGNativeCache) : Prop :=
  ∀ n value, cache.lookup n = some value → value = A003087EntryNumber n

/-- A memo for this new arithmetic exporter, not a CPython or frozen _dag_ci port. -/
def unrestrictedDAGNativeQuery (n : Nat) (cache : UnrestrictedDAGNativeCache) : Nat × UnrestrictedDAGNativeCache :=
  match cache.lookup n with
  | some value => (value, cache)
  | none => let value := A003087Native n; (value, (n, value) :: cache)

theorem unrestricted_DAG_native_query_ENTIRE_count_and_cache_models
    (n : Nat) (cache : UnrestrictedDAGNativeCache) (models : UnrestrictedDAGNativeCacheModels cache) :
    (unrestrictedDAGNativeQuery n cache).fst = A003087EntryNumber n ∧
      UnrestrictedDAGNativeCacheModels (unrestrictedDAGNativeQuery n cache).snd := by
  unfold unrestrictedDAGNativeQuery
  cases found : cache.lookup n with
  | some value => exact ⟨models n value found, models⟩
  | none =>
    refine ⟨a003087_ENTIRE_native_exact_plain_unrooted_unlabeled_DAG_quotient n, ?_⟩
    intro query value hit
    by_cases same : query = n
    · subst query
      simp only [List.lookup_cons_self] at hit
      cases hit
      exact a003087_ENTIRE_native_exact_plain_unrooted_unlabeled_DAG_quotient n
    · have different : (query == n) = false := by simp [same]
      have previous : cache.lookup query = some value := by simpa only [List.lookup_cons, different] using hit
      exact models query value previous

def unrestrictedDAGNativeHistory (requests : List Nat) : UnrestrictedDAGNativeCache :=
  requests.foldl (fun cache n => (unrestrictedDAGNativeQuery n cache).snd) []

theorem unrestricted_DAG_EVERY_cold_native_history_DERIVES_exact_cache_models (requests : List Nat) :
    UnrestrictedDAGNativeCacheModels (unrestrictedDAGNativeHistory requests) := by
  have all : ∀ items : List Nat, ∀ cache, UnrestrictedDAGNativeCacheModels cache →
      UnrestrictedDAGNativeCacheModels (items.foldl (fun cache n => (unrestrictedDAGNativeQuery n cache).snd) cache) := by
    intro items
    induction items with
    | nil => intro cache models; exact models
    | cons n rest ih =>
      intro cache models
      exact ih _ (unrestricted_DAG_native_query_ENTIRE_count_and_cache_models n cache models).2
  exact all requests [] (by intro n value impossible; simp at impossible)

theorem a003087_ENTIRE_native_after_EVERY_cold_cached_history (requests : List Nat) (n : Nat) :
    (unrestrictedDAGNativeQuery n (unrestrictedDAGNativeHistory requests)).fst = A003087EntryNumber n ∧
      UnrestrictedDAGNativeCacheModels (unrestrictedDAGNativeQuery n (unrestrictedDAGNativeHistory requests)).snd :=
  unrestricted_DAG_native_query_ENTIRE_count_and_cache_models n _
    (unrestricted_DAG_EVERY_cold_native_history_DERIVES_exact_cache_models requests)

theorem unrestricted_DAG_actual_memo_HIT_skips_entire_native_recomputation
    (n value : Nat) (cache : UnrestrictedDAGNativeCache) (hit : cache.lookup n = some value) :
    unrestrictedDAGNativeQuery n cache = (value, cache) := by
  simp [unrestrictedDAGNativeQuery, hit]

def A003087NativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A003087Native 0 bound

theorem a003087_ENTIRE_published_offset_ZERO_whole_native_table (bound : Nat) :
    (A003087NativeTable bound).length = bound + 1 ∧
    ∀ n, n ≤ bound → (A003087NativeTable bound).getD n 0 = A003087EntryNumber n := by
  have table := optional_DAG_ENTIRE_offset_native_table_length_and_getter A003087Native 0 bound
  refine ⟨by simpa [A003087NativeTable] using table.1, ?_⟩
  intro n within
  simpa only [A003087NativeTable, Nat.sub_zero,
    a003087_ENTIRE_native_exact_plain_unrooted_unlabeled_DAG_quotient n] using table.2 n (by omega) within

def optionalUnlabeledDAGAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A003087" then some (A003087NativeTable bound) else none

theorem a003087_LITERAL_ID_native_selector (bound : Nat) :
    optionalUnlabeledDAGAdapterSequence "A003087" bound = some (A003087NativeTable bound) := by
  simp [optionalUnlabeledDAGAdapterSequence]

theorem a003087_unknown_ID_fails_closed (entry : String) (bound : Nat) (unknown : entry ≠ "A003087") :
    optionalUnlabeledDAGAdapterSequence entry bound = none := by
  simp [optionalUnlabeledDAGAdapterSequence, unknown]


variable {I : Type}

noncomputable def cycleSourceSubsetMobius (labels : List I) (selected : I → Prop) (weight : (I → Prop) → Int) : Int :=
  ((predicateCandidates labels).map (fun chosen =>
    if SelectionHit labels selected chosen then
      AlternatingSign (selectionSize labels selected + selectionSize labels chosen) * weight chosen else 0)).sum

theorem cycle_source_subset_hit_FOUR_head_flags (labels : List I) (c : I) (fresh : c ∉ labels)
    (first second : I → Prop) :
    (SelectionHit (c :: labels) (fun v => v = c ∨ first v) (fun v => v = c ∨ second v) ↔ SelectionHit labels first second) ∧
    (SelectionHit (c :: labels) (fun v => v = c ∨ first v) (fun v => v ≠ c ∧ second v) ↔ SelectionHit labels first second) ∧
    (¬ SelectionHit (c :: labels) (fun v => v ≠ c ∧ first v) (fun v => v = c ∨ second v)) ∧
    (SelectionHit (c :: labels) (fun v => v ≠ c ∧ first v) (fun v => v ≠ c ∧ second v) ↔ SelectionHit labels first second) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro all v member chosen
      have different : v ≠ c := fun same => fresh (same ▸ member)
      exact (all v (List.mem_cons.mpr (Or.inr member)) (Or.inr chosen)).resolve_left different
    · intro tail v member chosen
      rcases List.mem_cons.mp member with same | member
      · exact Or.inl same
      · have different : v ≠ c := fun same => fresh (same ▸ member)
        exact Or.inr (tail v member (chosen.resolve_left different))
  · constructor
    · intro all v member chosen
      have different : v ≠ c := fun same => fresh (same ▸ member)
      exact (all v (List.mem_cons.mpr (Or.inr member)) ⟨different, chosen⟩).resolve_left different
    · intro tail v member chosen
      rcases List.mem_cons.mp member with same | member
      · exact False.elim (chosen.1 same)
      · exact Or.inr (tail v member chosen.2)
  · intro all
    exact (all c List.mem_cons_self (Or.inl rfl)).1 rfl
  · constructor
    · intro all v member chosen
      have different : v ≠ c := fun same => fresh (same ▸ member)
      exact (all v (List.mem_cons.mpr (Or.inr member)) ⟨different, chosen⟩).2
    · intro tail v member chosen
      rcases List.mem_cons.mp member with same | member
      · exact False.elim (chosen.1 same)
      · exact ⟨chosen.1, tail v member chosen.2⟩

theorem cycle_source_subset_MOBIUS_insert_erase (labels : List I) (c : I) (fresh : c ∉ labels)
    (selected : I → Prop) (weight : (I → Prop) → Int) :
    cycleSourceSubsetMobius (c :: labels) (fun v => v = c ∨ selected v) weight =
      cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v = c ∨ chosen v)) -
        cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) ∧
    cycleSourceSubsetMobius (c :: labels) (fun v => v ≠ c ∧ selected v) weight =
      cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) := by
  have all : ∀ chosen : I → Prop,
      (if SelectionHit (c :: labels) (fun v => v = c ∨ selected v) (fun v => v = c ∨ chosen v) then
        AlternatingSign (selectionSize (c :: labels) (fun v => v = c ∨ selected v) +
          selectionSize (c :: labels) (fun v => v = c ∨ chosen v)) * weight (fun v => v = c ∨ chosen v) else 0) =
      (if SelectionHit labels selected chosen then
        AlternatingSign (selectionSize labels selected + selectionSize labels chosen) * weight (fun v => v = c ∨ chosen v) else 0) := by
    intro chosen
    rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh selected chosen).1,
      selection_size_insert fresh, selection_size_insert fresh,
      show selectionSize labels selected + 1 + (selectionSize labels chosen + 1) =
        (selectionSize labels selected + selectionSize labels chosen + 1) + 1 from by omega,
      alternating_sign_succ, alternating_sign_succ]
    simp
  have erasedWeight (chosen : I → Prop) :
      (if SelectionHit (c :: labels) (fun v => v = c ∨ selected v) (fun v => v ≠ c ∧ chosen v) then
        AlternatingSign (selectionSize (c :: labels) (fun v => v = c ∨ selected v) +
          selectionSize (c :: labels) (fun v => v ≠ c ∧ chosen v)) * weight (fun v => v ≠ c ∧ chosen v) else 0) =
      -(if SelectionHit labels selected chosen then
        AlternatingSign (selectionSize labels selected + selectionSize labels chosen) * weight (fun v => v ≠ c ∧ chosen v) else 0) := by
    rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh selected chosen).2.1,
      selection_size_insert fresh, selection_size_erase fresh,
      show selectionSize labels selected + 1 + selectionSize labels chosen =
        (selectionSize labels selected + selectionSize labels chosen) + 1 from by omega,
      alternating_sign_succ]
    by_cases hit : SelectionHit labels selected chosen <;> simp [hit, Int.neg_mul]
  have absent (chosen : I → Prop) :
      ¬ SelectionHit (c :: labels) (fun v => v ≠ c ∧ selected v) (fun v => v = c ∨ chosen v) :=
    (cycle_source_subset_hit_FOUR_head_flags labels c fresh selected chosen).2.2.1
  have remaining (chosen : I → Prop) :
      (if SelectionHit (c :: labels) (fun v => v ≠ c ∧ selected v) (fun v => v ≠ c ∧ chosen v) then
        AlternatingSign (selectionSize (c :: labels) (fun v => v ≠ c ∧ selected v) +
          selectionSize (c :: labels) (fun v => v ≠ c ∧ chosen v)) * weight (fun v => v ≠ c ∧ chosen v) else 0) =
      (if SelectionHit labels selected chosen then
        AlternatingSign (selectionSize labels selected + selectionSize labels chosen) * weight (fun v => v ≠ c ∧ chosen v) else 0) := by
    rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh selected chosen).2.2.2,
      selection_size_erase fresh, selection_size_erase fresh]
  constructor
  · unfold cycleSourceSubsetMobius
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    rw [show (fun chosen => _) = (fun chosen => _) from funext all,
      show (fun chosen => _) = (fun chosen => _) from funext erasedWeight, sum_map_neg_integer, Int.sub_eq_add_neg]
  · unfold cycleSourceSubsetMobius
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    simp only [if_neg (absent _), sum_map_zero_integer, Int.zero_add]
    exact congrArg List.sum (List.map_congr_left (fun chosen _ => remaining chosen))

/-- Boolean-lattice inversion for every weight, before any DAG specialization. -/
theorem cycle_source_subset_ENTIRE_signed_inverse (labels : List I) (nodup : labels.Nodup)
    (actual : I → Prop) (represented : actual ∈ predicateCandidates labels) (weight : (I → Prop) → Int) :
    ((predicateCandidates labels).map (fun selected => if SelectionHit labels actual selected then
      cycleSourceSubsetMobius labels selected weight else 0)).sum = weight actual := by
  induction labels generalizing actual weight with
  | nil =>
    have same : actual = (fun _ => False) := by simpa only [predicateCandidates, List.mem_singleton] using represented
    subst actual
    simp [predicateCandidates, cycleSourceSubsetMobius, SelectionHit, selectionSize, alternating_sign_zero]
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rcases List.mem_append.mp represented with inserted | erased
    · obtain ⟨actual, member, same⟩ := List.mem_map.mp inserted
      subst same
      rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
      dsimp only [Function.comp_def]
      have first (selected : I → Prop) :
          (if SelectionHit (c :: labels) (fun v => v = c ∨ actual v) (fun v => v = c ∨ selected v) then
            cycleSourceSubsetMobius (c :: labels) (fun v => v = c ∨ selected v) weight else 0) =
        (if SelectionHit labels actual selected then
          cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v = c ∨ chosen v)) -
          cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) else 0) := by
        rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh actual selected).1,
          (cycle_source_subset_MOBIUS_insert_erase labels c fresh selected weight).1]
      have second (selected : I → Prop) :
          (if SelectionHit (c :: labels) (fun v => v = c ∨ actual v) (fun v => v ≠ c ∧ selected v) then
            cycleSourceSubsetMobius (c :: labels) (fun v => v ≠ c ∧ selected v) weight else 0) =
        (if SelectionHit labels actual selected then
          cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) else 0) := by
        rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh actual selected).2.1,
          (cycle_source_subset_MOBIUS_insert_erase labels c fresh selected weight).2]
      rw [show (fun selected => _) = (fun selected => _) from funext first,
        show (fun selected => _) = (fun selected => _) from funext second, ← sum_map_add_integer]
      have terms (selected : I → Prop) :
          (if SelectionHit labels actual selected then
            cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v = c ∨ chosen v)) -
            cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) else 0) +
          (if SelectionHit labels actual selected then
            cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) else 0) =
        (if SelectionHit labels actual selected then
          cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v = c ∨ chosen v)) else 0) := by
        by_cases hit : SelectionHit labels actual selected <;> simp [hit]
      exact (congrArg List.sum (List.map_congr_left (fun selected _ => terms selected))).trans
        (ih tail actual member (fun chosen => weight (fun v => v = c ∨ chosen v)))
    · obtain ⟨actual, member, same⟩ := List.mem_map.mp erased
      subst same
      rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
      dsimp only [Function.comp_def]
      have absent (selected : I → Prop) := (cycle_source_subset_hit_FOUR_head_flags labels c fresh actual selected).2.2.1
      simp only [if_neg (absent _), sum_map_zero_integer, Int.zero_add]
      have terms (selected : I → Prop) :
          (if SelectionHit (c :: labels) (fun v => v ≠ c ∧ actual v) (fun v => v ≠ c ∧ selected v) then
            cycleSourceSubsetMobius (c :: labels) (fun v => v ≠ c ∧ selected v) weight else 0) =
        (if SelectionHit labels actual selected then
          cycleSourceSubsetMobius labels selected (fun chosen => weight (fun v => v ≠ c ∧ chosen v)) else 0) := by
        rw [propext (cycle_source_subset_hit_FOUR_head_flags labels c fresh actual selected).2.2.2,
          (cycle_source_subset_MOBIUS_insert_erase labels c fresh selected weight).2]
      exact (congrArg List.sum (List.map_congr_left (fun selected _ => terms selected))).trans
        (ih tail actual member (fun chosen => weight (fun v => v ≠ c ∧ chosen v)))


/-- Exact intersection formula for any statistic of the COMPLETE event support. -/
theorem cycle_source_population_ENTIRE_support_inversion {G : Type}
    (population : FiniteListing G) (events : FiniteListing I) (hit : G → I → Prop)
    (weight : (I → Prop) → Int) :
    (population.elements.map (fun graph => weight (hit graph))).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        cycleSourceSubsetMobius events.elements selected weight *
          (finiteCardinality ⟨selectedEventListing population events hit selected⟩ : Int))).sum := by
  have each (graph : G) := cycle_source_subset_ENTIRE_signed_inverse events.elements events.nodup (hit graph)
    (predicateCandidates_complete events.elements (hit graph) (fun event _ => events.complete event)) weight
  refine (congrArg List.sum (List.map_congr_left (fun graph _ => (each graph).symm))).trans ?_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have terms : (fun graph : G => if SelectionHit events.elements (hit graph) selected then
      cycleSourceSubsetMobius events.elements selected weight else 0) =
    (fun graph => cycleSourceSubsetMobius events.elements selected weight *
      (if SelectionHit events.elements (hit graph) selected then 1 else 0)) := by
    funext graph
    by_cases allowed : SelectionHit events.elements (hit graph) selected <;> simp [allowed]
  rw [terms, sum_map_mul_left_integer, finite_listing_indicator_count_integer]


abbrev UnrestrictedFixedDAGSourceFamily (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) :=
  {graph : UnrestrictedFixedDAG permutation // selectionSize vertices.elements (Source graph.val.val) = sources}

noncomputable def unrestrictedFixedDAGSourceListing (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) :
    FiniteListing (UnrestrictedFixedDAGSourceFamily vertices permutation sources) :=
  subtypeListing (unrestrictedFixedDAGListing vertices permutation) _

noncomputable def UnrestrictedFixedDAGSourceNumber (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) : Nat :=
  finiteCardinality ⟨unrestrictedFixedDAGSourceListing vertices permutation sources⟩

noncomputable def cycleSourcePhysicalSize (vertices : FiniteListing V) (permutation : LabelIso V V)
    (chosen : PermutationOrbit permutation → Prop) : Nat :=
  selectionSize vertices.elements (fun v => chosen (permutationOrbitOf permutation v))

/-- The source count is physical vertex count, not the number of source cycles. -/
theorem cycle_source_actual_ORBIT_support_IS_physical_SOURCE_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    cycleSourcePhysicalSize vertices permutation (Source (PermutationOrbitRelation E permutation)) =
      selectionSize vertices.elements (Source E) := by
  unfold cycleSourcePhysicalSize
  apply congrArg (selectionSize vertices.elements)
  funext v
  exact propext (permutation_orbit_source_iff invariant v)

/-- Full exact-source fixed-DAG count from actual all-source intersections.
Both empty and nonempty vertex sets are included; no acyclic grammar is assumed. -/
theorem unrestricted_DAG_ENTIRE_original_exact_PHYSICAL_source_count_inversion
    (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) :
    (UnrestrictedFixedDAGSourceNumber vertices permutation sources : Int) =
      ((predicateCandidates (quotientListing vertices (permutationOrbitSetoid permutation)).elements).map (fun selected =>
        cycleSourceSubsetMobius (quotientListing vertices (permutationOrbitSetoid permutation)).elements selected
          (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0) *
        (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl)
          (sourceOrbitSelectionPredicate permutation selected) : Int))).sum := by
  have indicator := finite_listing_indicator_count_integer (unrestrictedFixedDAGListing vertices permutation)
    (fun graph => selectionSize vertices.elements (Source graph.val.val) = sources)
  have moved := weighted_sum_relabel_integer (unrestrictedFixedDAGListing vertices permutation)
    (equivariantAcyclicHeaderGraphListing vertices vertices (fun v : V => v) permutation permutation)
    (unrestrictedDAGIdentityHeaderLabels permutation)
    (fun graph => if selectionSize vertices.elements (Source graph.val.val) = sources then 1 else 0)
    (fun graph => if cycleSourcePhysicalSize vertices permutation
      (Source (PermutationOrbitRelation graph.val.val permutation)) = sources then 1 else 0)
    (by
      intro graph
      change (if selectionSize vertices.elements (Source graph.val.val) = sources then 1 else 0) =
        (if cycleSourcePhysicalSize vertices permutation (Source (PermutationOrbitRelation graph.val.val permutation)) = sources then 1 else 0)
      rw [cycle_source_actual_ORBIT_support_IS_physical_SOURCE_count vertices permutation graph.val.val graph.property])
  refine indicator.symm.trans (moved.trans ?_)
  refine (cycle_source_population_ENTIRE_support_inversion
    (equivariantAcyclicHeaderGraphListing vertices vertices (fun v : V => v) permutation permutation)
    (quotientListing vertices (permutationOrbitSetoid permutation))
    (fun graph => Source (PermutationOrbitRelation graph.val.val permutation))
    (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun count : Nat => cycleSourceSubsetMobius
    (quotientListing vertices (permutationOrbitSetoid permutation)).elements selected
      (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0) * (count : Int))
  have counted := equivariant_source_orbit_factor_count vertices vertices (fun v : V => v)
    permutation permutation (fun _ => rfl) selected
  have hits :
      (fun graph : EquivariantAcyclicHeaderGraph (fun v : V => v) permutation permutation =>
        Source (PermutationOrbitRelation (headerCondensation (fun v : V => v) graph.val.val) permutation)) =
      (fun graph => Source (PermutationOrbitRelation graph.val.val permutation)) := by
    funext graph
    rw [unrestricted_DAG_identity_header_condensation]
  have equality := congrArg (fun hit => finiteCardinality ⟨selectedEventListing
    (equivariantAcyclicHeaderGraphListing vertices vertices (fun v : V => v) permutation permutation)
    (quotientListing vertices (permutationOrbitSetoid permutation)) hit selected⟩) hits
  exact equality.symm.trans counted


def cycleSourceInvariantIntervalLabels (permutation : LabelIso V V) (outer : InvariantPredicate permutation) :
    LabelIso {inner : InvariantPredicate permutation // ∀ v, inner.val v → outer.val v}
      (InvariantPredicate (invariantSubsetPermutation permutation outer)) where
  forward inner := ⟨fun v => inner.val.val v.val, fun v => inner.val.property v.val⟩
  backward inner := ⟨⟨fun v => ∃ h : outer.val v, inner.val ⟨v, h⟩, by
    intro v
    constructor
    · rintro ⟨h, chosen⟩
      exact ⟨(outer.property v).mp h, (inner.property ⟨v, h⟩).mp chosen⟩
    · rintro ⟨h, chosen⟩
      have before := (outer.property v).mpr h
      exact ⟨before, (inner.property ⟨v, before⟩).mpr chosen⟩⟩,
    fun _ ⟨h, _⟩ => h⟩
  left_inverse inner := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    apply propext
    exact ⟨fun ⟨_, chosen⟩ => chosen, fun chosen => ⟨inner.property v chosen, chosen⟩⟩
  right_inverse inner := by
    apply Subtype.ext
    funext v
    apply propext
    exact ⟨fun ⟨_, chosen⟩ => chosen, fun chosen => ⟨v.property, chosen⟩⟩

theorem cycle_source_interval_MARKED_numeric_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (outer inner : InvariantPredicate permutation) (contained : ∀ v, inner.val v → outer.val v) :
    (actualMarkedNumericProfile vertices permutation inner).multiplicity =
      (actualMarkedNumericProfile (subtypeListing vertices outer.val) (invariantSubsetPermutation permutation outer)
        ((cycleSourceInvariantIntervalLabels permutation outer).forward ⟨inner, contained⟩)).multiplicity := by
  let labels : LabelIso {v : V // inner.val v} {v : {v : V // outer.val v} // inner.val v.val} := {
    forward := fun v => ⟨⟨v.val, contained v.val v.property⟩, v.property⟩
    backward := fun v => ⟨v.val.val, v.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact permutation_orbit_inventory_relabel _ _ labels _ _ (fun _ => rfl)

theorem cycle_source_selected_PHYSICAL_size_profile (vertices : FiniteListing V) (permutation : LabelIso V V)
    (chosen : InvariantPredicate permutation) :
    numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation chosen) =
      selectionSize vertices.elements chosen.val := by
  rw [actualMarkedNumericProfile, actual_permutation_numeric_profile_weight, selection_size_listing]

theorem cycle_source_selected_ORBIT_size_profile (vertices : FiniteListing V) (permutation : LabelIso V V)
    (chosen : InvariantPredicate permutation) :
    selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward chosen) =
      numericCycleProfileCycleCount (actualMarkedNumericProfile vertices permutation chosen) := by
  have count := invariant_subset_orbit_count vertices permutation chosen
  erw [cardinality_from_listing _ (permutationOrbitListing (subtypeListing vertices chosen.val)
    (invariantSubsetPermutation permutation chosen))] at count
  exact count.symm.trans (actual_numeric_cycle_profile_cycle_count (subtypeListing vertices chosen.val)
    (invariantSubsetPermutation permutation chosen)).symm

theorem cycle_source_ORBIT_containment_iff_VERTEX_containment (vertices : FiniteListing V)
    (permutation : LabelIso V V) (outer : InvariantPredicate permutation) (chosen : PermutationOrbit permutation → Prop) :
    SelectionHit (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward outer) chosen ↔
      ∀ v, chosen (permutationOrbitOf permutation v) → outer.val v := by
  constructor
  · intro all v hit
    exact all _ ((quotientListing vertices (permutationOrbitSetoid permutation)).complete _) hit
  · intro all orbit _ hit
    induction orbit using Quotient.inductionOn with
    | h v => exact all v hit

noncomputable def cycleSourceOrbitIntervalLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (outer : InvariantPredicate permutation) :
    LabelIso {chosen : PermutationOrbit permutation → Prop //
      SelectionHit (quotientListing vertices (permutationOrbitSetoid permutation)).elements
        ((invariantPredicateOrbitLabels permutation).forward outer) chosen}
      (InvariantPredicate (invariantSubsetPermutation permutation outer)) :=
  (markedSubtypeLabels (invariantPredicateOrbitLabels permutation).symm
    (fun chosen => SelectionHit (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward outer) chosen)
    (fun chosen => ∀ v, chosen.val v → outer.val v)
    (fun chosen => (cycle_source_ORBIT_containment_iff_VERTEX_containment vertices permutation outer chosen).symm)).trans
      (cycleSourceInvariantIntervalLabels permutation outer)

def cycleDAGSourceMobiusNative (profile : NumericCycleProfile) (wanted : Nat) : Int :=
  ((numericCycleVectorArithmeticListing profile).elements.map (fun chosen =>
    numericCycleSelectionBinomial profile chosen *
      (AlternatingSign (numericCycleProfileCycleCount profile +
        numericCycleProfileCycleCount (numericCycleSelectedProfile profile chosen)) *
        (if numericCycleProfileWeight (numericCycleSelectedProfile profile chosen) = wanted then 1 else 0)))).sum

theorem cycle_source_MOBIUS_native_INNER_full_numeric_model
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (wanted : Nat) :
    ((invariantPredicateListing vertices permutation).elements.map (fun chosen =>
      AlternatingSign (numericCycleProfileCycleCount profile +
        numericCycleProfileCycleCount (actualMarkedNumericProfile vertices permutation chosen)) *
        (if numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation chosen) = wanted then 1 else 0))).sum =
      cycleDAGSourceMobiusNative profile wanted := by
  let value := fun selected _remainder : NumericCycleProfile =>
    AlternatingSign (numericCycleProfileCycleCount profile + numericCycleProfileCycleCount selected) *
      (if numericCycleProfileWeight selected = wanted then 1 else 0)
  have invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity → firstRemainder.multiplicity = secondRemainder.multiplicity →
      value firstSelected firstRemainder = value secondSelected secondRemainder := by
    intro firstSelected secondSelected _ _ same _
    dsimp only [value]
    rw [numeric_cycle_profile_cycle_count_invariant firstSelected secondSelected same,
      numeric_cycle_profile_weight_invariant firstSelected secondSelected same]
  let target := numericCycleProfileVertexListing profile
  let phi := numericCycleProfilePermutation profile
  let labels := numericCycleProfileSourceLabels vertices permutation profile inventory
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile inventory
  let marks := invariantPredicateRelabelLabels labels permutation phi commutes
  have moved := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (invariantPredicateListing target phi) marks
    (fun chosen => value (actualMarkedNumericProfile vertices permutation chosen) (actualUnmarkedNumericProfile vertices permutation chosen))
    (fun chosen => value (actualMarkedNumericProfile target phi chosen) (actualUnmarkedNumericProfile target phi chosen))
    (by
      intro chosen
      have compatible : ∀ v, chosen.val v ↔ (marks.forward chosen).val (labels.forward v) := by
        intro v
        change chosen.val v ↔ chosen.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel vertices target labels permutation phi commutes chosen (marks.forward chosen) compatible)
        (actual_unmarked_numeric_profile_relabel vertices target labels permutation phi commutes chosen (marks.forward chosen) compatible))
  exact moved.trans (numeric_invariant_profile_vector_sum profile value invariant)


theorem cycle_source_MOBIUS_native_profile_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (wanted : Nat) :
    cycleDAGSourceMobiusNative first wanted = cycleDAGSourceMobiusNative second wanted := by
  have firstModel := cycle_source_MOBIUS_native_INNER_full_numeric_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) first (numeric_cycle_profile_permutation_inventory first) wanted
  have secondModel := cycle_source_MOBIUS_native_INNER_full_numeric_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same) wanted
  rw [numeric_cycle_profile_cycle_count_invariant first second same] at firstModel
  exact firstModel.symm.trans secondModel

/-- Restricting a signed source interval to its actual whole cycles loses
neither a physical vertex nor a subset; its full arithmetic kernel follows. -/
theorem cycle_source_ENTIRE_physical_ORBIT_mobius_IS_native_selected_profile
    (vertices : FiniteListing V) (permutation : LabelIso V V) (outer : InvariantPredicate permutation) (wanted : Nat) :
    cycleSourceSubsetMobius (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward outer)
      (fun actual => if cycleSourcePhysicalSize vertices permutation actual = wanted then 1 else 0) =
    cycleDAGSourceMobiusNative (actualMarkedNumericProfile vertices permutation outer) wanted := by
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let outerCount := selectionSize orbits.elements ((invariantPredicateOrbitLabels permutation).forward outer)
  let weight := fun chosen : PermutationOrbit permutation → Prop =>
    AlternatingSign (outerCount + selectionSize orbits.elements chosen) *
      (if cycleSourcePhysicalSize vertices permutation chosen = wanted then 1 else 0)
  let allowed := fun chosen : PermutationOrbit permutation → Prop =>
    SelectionHit orbits.elements ((invariantPredicateOrbitLabels permutation).forward outer) chosen
  have filtered := weighted_subtype_sum_integer (predicateListing orbits.elements orbits.complete) allowed weight
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [elements] at filtered
  refine filtered.symm.trans ?_
  let inside := subtypeListing vertices outer.val
  let phi := invariantSubsetPermutation permutation outer
  let profile := actualMarkedNumericProfile vertices permutation outer
  have moved := weighted_sum_relabel_integer
    (subtypeListing (predicateListing orbits.elements orbits.complete) allowed)
    (invariantPredicateListing inside phi) (cycleSourceOrbitIntervalLabels vertices permutation outer)
    (fun chosen => weight chosen.val)
    (fun chosen => AlternatingSign (numericCycleProfileCycleCount profile +
      numericCycleProfileCycleCount (actualMarkedNumericProfile inside phi chosen)) *
      (if numericCycleProfileWeight (actualMarkedNumericProfile inside phi chosen) = wanted then 1 else 0))
    (by
      intro chosen
      let original := (invariantPredicateOrbitLabels permutation).backward chosen.val
      have contained : ∀ v, original.val v → outer.val v :=
        (cycle_source_ORBIT_containment_iff_VERTEX_containment vertices permutation outer chosen.val).mp chosen.property
      have inventory := cycle_source_interval_MARKED_numeric_inventory vertices permutation outer original contained
      have countOuter := cycle_source_selected_ORBIT_size_profile vertices permutation outer
      have countChosen := cycle_source_selected_ORBIT_size_profile vertices permutation original
      erw [(invariantPredicateOrbitLabels permutation).right_inverse chosen.val] at countChosen
      have physical : cycleSourcePhysicalSize vertices permutation chosen.val =
          numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation original) :=
        (cycle_source_selected_PHYSICAL_size_profile vertices permutation original).symm
      change AlternatingSign (outerCount + selectionSize orbits.elements chosen.val) *
          (if cycleSourcePhysicalSize vertices permutation chosen.val = wanted then 1 else 0) = _
      dsimp only [outerCount, orbits]
      erw [countOuter, countChosen, physical,
        numeric_cycle_profile_cycle_count_invariant _ _ inventory,
        numeric_cycle_profile_weight_invariant _ _ inventory]
      rfl)
  exact moved.trans (cycle_source_MOBIUS_native_INNER_full_numeric_model inside phi profile rfl wanted)

theorem cycle_source_unrestricted_DAG_fixed_native_profile_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : unrestrictedDAGFixedNative first = unrestrictedDAGFixedNative second :=
  (unrestricted_DAG_ENTIRE_unfuelled_native_IS_original_FIXED_graph_count first).trans
    ((congrArg (fun count : Nat => (count : Int)) (unrestricted_DAG_profile_number_inventory_invariant first second same)).trans
      (unrestricted_DAG_ENTIRE_unfuelled_native_IS_original_FIXED_graph_count second).symm)

def cycleDAGSourceProfileTerm (wanted : Nat) (selected remainder : NumericCycleProfile) : Int :=
  cycleDAGSourceMobiusNative selected wanted * unrestrictedDAGFixedNative remainder *
    (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      selected.multiplicity remainder.multiplicity : Nat)

theorem cycle_source_DAG_source_PROFILE_term_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (wanted : Nat) :
    cycleDAGSourceProfileTerm wanted firstSelected firstRemainder = cycleDAGSourceProfileTerm wanted secondSelected secondRemainder := by
  unfold cycleDAGSourceProfileTerm
  rw [cycle_source_MOBIUS_native_profile_inventory_invariant firstSelected secondSelected sameSelected wanted,
    cycle_source_unrestricted_DAG_fixed_native_profile_inventory_invariant firstRemainder secondRemainder sameRemainder,
    numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder, sameSelected, sameRemainder]

theorem cycle_source_actual_DAG_intersection_IS_full_numeric_term
    (vertices : FiniteListing V) (permutation : LabelIso V V) (outer : InvariantPredicate permutation) (wanted : Nat) :
    cycleDAGSourceMobiusNative (actualMarkedNumericProfile vertices permutation outer) wanted *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) outer : Int) =
    cycleDAGSourceProfileTerm wanted (actualMarkedNumericProfile vertices permutation outer)
      (actualUnmarkedNumericProfile vertices permutation outer) := by
  rw [unrestricted_DAG_ENTIRE_selected_SOURCE_factor]
  unfold cycleDAGSourceProfileTerm
  rw [unrestricted_DAG_ENTIRE_unfuelled_native_IS_original_FIXED_graph_count]
  unfold actualMarkedNumericProfile actualUnmarkedNumericProfile
  erw [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_weight,
    actual_permutation_numeric_profile_inventory, actual_permutation_numeric_profile_inventory,
    ← unrestricted_DAG_ENTIRE_FIXED_count_AT_complete_numeric_inventory
      (subtypeListing vertices (fun v => ¬ outer.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation outer))
      (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ outer.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation outer))) rfl,
    Int.natCast_mul, Int.mul_assoc]

/-- Complete SOURCE-count refinement of the fixed-DAG family, over actual invariant supports. -/
theorem cycle_source_DAG_ENTIRE_original_exact_source_NUMERIC_support_sum
    (vertices : FiniteListing V) (permutation : LabelIso V V) (wanted : Nat) :
    (UnrestrictedFixedDAGSourceNumber vertices permutation wanted : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        cycleDAGSourceProfileTerm wanted (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
  rw [unrestricted_DAG_ENTIRE_original_exact_PHYSICAL_source_count_inversion]
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let labels := invariantPredicateOrbitLabels permutation
  let weight := fun chosen : PermutationOrbit permutation → Prop =>
    cycleSourceSubsetMobius orbits.elements chosen
      (fun actual => if cycleSourcePhysicalSize vertices permutation actual = wanted then 1 else 0) *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl)
        (labels.backward chosen) : Int)
  have moved := weighted_sum_relabel_integer (predicateListing orbits.elements orbits.complete)
    (invariantPredicateListing vertices permutation) labels.symm weight
    (fun selected => cycleDAGSourceMobiusNative (actualMarkedNumericProfile vertices permutation selected) wanted *
      (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) selected : Int))
    (by
      intro chosen
      have mobius := cycle_source_ENTIRE_physical_ORBIT_mobius_IS_native_selected_profile vertices permutation (labels.backward chosen) wanted
      erw [labels.right_inverse] at mobius
      exact congrArg (fun coefficient : Int => coefficient *
        (equivariantSelectedSourceFactor vertices vertices (fun v : V => v) permutation permutation (fun _ => rfl) (labels.backward chosen) : Int)) mobius)
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [elements] at moved
  exact moved.trans (congrArg List.sum (List.map_congr_left (fun selected _ =>
    cycle_source_actual_DAG_intersection_IS_full_numeric_term vertices permutation selected wanted)))

def unrestrictedDAGSourceFixedNative (profile : NumericCycleProfile) (wanted : Nat) : Int :=
  ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      cycleDAGSourceProfileTerm wanted (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum

theorem cycle_source_DAG_ENTIRE_fixed_source_native_exact (profile : NumericCycleProfile) (wanted : Nat) :
    unrestrictedDAGSourceFixedNative profile wanted =
      (UnrestrictedFixedDAGSourceNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) wanted : Int) := by
  rw [cycle_source_DAG_ENTIRE_original_exact_source_NUMERIC_support_sum]
  exact (numeric_invariant_profile_vector_sum profile (cycleDAGSourceProfileTerm wanted)
    (fun firstS secondS firstR secondR sameS sameR =>
      cycle_source_DAG_source_PROFILE_term_inventory_invariant firstS secondS firstR secondR sameS sameR wanted)).symm



def cycleDAGFixedSourceTransportLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (wanted : Nat) :
    LabelIso (UnrestrictedFixedDAGSourceFamily source first wanted) (UnrestrictedFixedDAGSourceFamily target second wanted) where
  forward graph := ⟨(unrestrictedDAGFixedTransportLabels labels first second commutes).forward graph.val,
    (transported_dag_source_count source target labels graph.val.val).symm.trans graph.property⟩
  backward graph := ⟨(unrestrictedDAGFixedTransportLabels labels first second commutes).backward graph.val,
    (transported_dag_source_count target source labels.symm graph.val.val).symm.trans graph.property⟩
  left_inverse graph := Subtype.ext ((unrestrictedDAGFixedTransportLabels labels first second commutes).left_inverse graph.val)
  right_inverse graph := Subtype.ext ((unrestrictedDAGFixedTransportLabels labels first second commutes).right_inverse graph.val)

theorem cycle_source_DAG_ENTIRE_fixed_source_count_complete_inventory
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (wanted : Nat) :
    UnrestrictedFixedDAGSourceNumber vertices permutation wanted =
      UnrestrictedFixedDAGSourceNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) wanted := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile inventory
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile inventory
  let iso := cycleDAGFixedSourceTransportLabels vertices (numericCycleProfileVertexListing profile) labels
    permutation (numericCycleProfilePermutation profile) commutes wanted
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem cycle_source_DAG_ENTIRE_fixed_source_NATIVE_at_ANY_actual_permutation
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (wanted : Nat) :
    unrestrictedDAGSourceFixedNative profile wanted = (UnrestrictedFixedDAGSourceNumber vertices permutation wanted : Int) :=
  (cycle_source_DAG_ENTIRE_fixed_source_native_exact profile wanted).trans
    (congrArg (fun count : Nat => (count : Int))
      (cycle_source_DAG_ENTIRE_fixed_source_count_complete_inventory vertices permutation profile inventory wanted)).symm

def DAGWithExactSources (vertices : FiniteListing V) (wanted : Nat) (E : V → V → Prop) : Prop :=
  Acyclic E ∧ selectionSize vertices.elements (Source E) = wanted

noncomputable def dagWithExactSourcesListing (vertices : FiniteListing V) (wanted : Nat) :
    FiniteListing {E // DAGWithExactSources vertices wanted E} :=
  rootedGraphFamilyListing vertices (DAGWithExactSources vertices wanted)

def dagWithExactSourcesAction (vertices : FiniteListing V) (wanted : Nat) :
    FiniteGroupAction (LabelIso V V) {E // DAGWithExactSources vertices wanted E} where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act labels graph := ⟨transportedRelation labels graph.val,
    graph_iso_acyclic (transportedRelationIso labels graph.val) graph.property.1,
    (transported_dag_source_count vertices vertices labels ⟨graph.val, graph.property.1⟩).symm.trans graph.property.2⟩
  one_act _ := Subtype.ext rfl
  multiply_act _ _ _ := Subtype.ext rfl

theorem cycle_source_DAG_exact_sources_ACTION_fixed_iff (vertices : FiniteListing V) (wanted : Nat)
    (permutation : LabelIso V V) (graph : {E // DAGWithExactSources vertices wanted E}) :
    (dagWithExactSourcesAction vertices wanted).act permutation graph = graph ↔ PermutationInvariant permutation graph.val := by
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

noncomputable def dagExactSourceOrbitCount (vertices : FiniteListing V) (wanted : Nat) : Nat :=
  (groupActionOrbitListing (dagWithExactSourcesAction vertices wanted) (dagWithExactSourcesListing vertices wanted)).elements.length

noncomputable def dagExactSourceBurnsideNumerator (vertices : FiniteListing V) (wanted : Nat) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation => UnrestrictedFixedDAGSourceNumber vertices permutation wanted)).sum

theorem cycle_source_DAG_ENTIRE_exact_source_Burnside_numerator (vertices : FiniteListing V) (wanted : Nat) :
    dagExactSourceBurnsideNumerator vertices wanted = dagExactSourceOrbitCount vertices wanted * Factorial vertices.elements.length := by
  have fixed (permutation : LabelIso V V) :
      (groupActionFixedPointListing (dagWithExactSourcesAction vertices wanted) (dagWithExactSourcesListing vertices wanted) permutation).elements.length =
        UnrestrictedFixedDAGSourceNumber vertices permutation wanted := by
    rw [UnrestrictedFixedDAGSourceNumber, cardinality_from_listing _ (unrestrictedFixedDAGSourceListing vertices permutation wanted)]
    exact bijection_listing_length _ _
      (fun graph => ⟨⟨⟨graph.val.val, graph.val.property.1⟩,
        (cycle_source_DAG_exact_sources_ACTION_fixed_iff vertices wanted permutation graph.val).mp graph.property⟩, graph.val.property.2⟩)
      (fun graph => ⟨⟨graph.val.val.val, graph.val.val.property, graph.property⟩,
        (cycle_source_DAG_exact_sources_ACTION_fixed_iff vertices wanted permutation _).mpr graph.val.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  have counted := finite_group_burnside_sum (dagWithExactSourcesAction vertices wanted) (labelIsoListing vertices)
    (dagWithExactSourcesListing vertices wanted)
  rw [label_iso_listing_factorial] at counted
  exact (congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => fixed permutation))).symm.trans counted

def dagExactSourceCINativeCell (profile : NumericCycleProfile) (wanted : Nat) : Int :=
  (arithmeticCycleClassWeight profile : Int) * unrestrictedDAGSourceFixedNative profile wanted

theorem cycle_source_DAG_ENTIRE_exact_source_permutation_CLASS_sum (vertices : FiniteListing V)
    (output : CyclePartition vertices.elements.length) (wanted : Nat) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      if PermutationOrbitInventory vertices permutation = output.val then
        (UnrestrictedFixedDAGSourceNumber vertices permutation wanted : Int) else 0)).sum =
      dagExactSourceCINativeCell (cyclePartitionNumericProfile vertices.elements.length output) wanted := by
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => (UnrestrictedFixedDAGSourceNumber vertices permutation wanted : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => (cycle_source_DAG_ENTIRE_fixed_source_NATIVE_at_ANY_actual_permutation
      vertices permutation.val profile permutation.property wanted).symm))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count, dagExactSourceCINativeCell, Int.mul_comm]

theorem cycle_source_DAG_ENTIRE_exact_source_NATIVE_class_sum_IS_Burnside_numerator
    (vertices : FiniteListing V) (wanted : Nat) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => dagExactSourceCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition) wanted)).sum =
      (dagExactSourceBurnsideNumerator vertices wanted : Int) := by
  let weight := fun permutation : LabelIso V V => (UnrestrictedFixedDAGSourceNumber vertices permutation wanted : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows (partition : CyclePartition vertices.elements.length) :
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      dagExactSourceCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition) wanted := by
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
    exact cycle_source_DAG_ENTIRE_exact_source_permutation_CLASS_sum vertices partition wanted
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

abbrev UnlabeledDAGExactSourceFamily (n wanted : Nat) :=
  Quotient (graphFamilyPlainSetoid (DAGWithExactSources (finListing n) wanted))

noncomputable def unlabeledDAGExactSourceListing (n wanted : Nat) : FiniteListing (UnlabeledDAGExactSourceFamily n wanted) :=
  graphFamilyPlainOrbitListing (finListing n) (DAGWithExactSources (finListing n) wanted)

noncomputable def UnlabeledDAGExactSourceNumber (n wanted : Nat) : Nat := finiteCardinality ⟨unlabeledDAGExactSourceListing n wanted⟩

def unlabeledDAGExactSourceRawNative (n wanted : Nat) : Int :=
  ((oeisArithmeticCyclePartitionListing n).elements.map
    (fun partition => dagExactSourceCINativeCell (cyclePartitionNumericProfile n partition) wanted)).sum

def unlabeledDAGExactSourceNative (n wanted : Nat) : Nat := (unlabeledDAGExactSourceRawNative n wanted).toNat / Factorial n

theorem cycle_source_DAG_ENTIRE_plain_exact_source_family_IS_actual_action_orbits (n wanted : Nat) :
    UnlabeledDAGExactSourceNumber n wanted = dagExactSourceOrbitCount (finListing n) wanted := by
  rw [UnlabeledDAGExactSourceNumber, cardinality_from_listing _ (unlabeledDAGExactSourceListing n wanted)]
  let labels := optionalPlainGraphActionOrbitLabels (DAGWithExactSources (finListing n) wanted)
    (dagWithExactSourcesAction (finListing n) wanted) (fun _ _ => rfl)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem cycle_source_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial (n wanted : Nat) :
    unlabeledDAGExactSourceRawNative n wanted = (UnlabeledDAGExactSourceNumber n wanted * Factorial n : Nat) := by
  have counted := cycle_source_DAG_ENTIRE_exact_source_NATIVE_class_sum_IS_Burnside_numerator (finListing n) wanted
  rw [fin_listing_length] at counted
  change unlabeledDAGExactSourceRawNative n wanted = _ at counted
  rw [cycle_source_DAG_ENTIRE_exact_source_Burnside_numerator, fin_listing_length,
    ← cycle_source_DAG_ENTIRE_plain_exact_source_family_IS_actual_action_orbits] at counted
  exact counted

theorem cycle_source_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family (n wanted : Nat) :
    unlabeledDAGExactSourceNative n wanted = UnlabeledDAGExactSourceNumber n wanted := by
  rw [unlabeledDAGExactSourceNative, cycle_source_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial,
    Int.toNat_natCast, Nat.mul_div_cancel _ (factorial_positive n)]

theorem cycle_source_DAG_ENTIRE_RAW_NATIVE_nonnegative_DIVISIBLE_before_conversion (n wanted : Nat) :
    0 ≤ unlabeledDAGExactSourceRawNative n wanted ∧ Factorial n ∣ (unlabeledDAGExactSourceRawNative n wanted).toNat := by
  rw [cycle_source_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial, Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _, ⟨UnlabeledDAGExactSourceNumber n wanted, Nat.mul_comm _ _⟩⟩

noncomputable def A122078EntryNumber (n k : Nat) : Nat :=
  if k ≤ n then UnlabeledDAGExactSourceNumber n (n - k) else 0

def A122078Native (n k : Nat) : Nat :=
  if k ≤ n then unlabeledDAGExactSourceNative n (n - k) else 0

theorem a122078_ENTIRE_literal_n_MINUS_k_source_cell_NATIVE (n k : Nat) :
    A122078Native n k = A122078EntryNumber n k := by
  unfold A122078Native A122078EntryNumber
  by_cases within : k ≤ n
  · rw [if_pos within, if_pos within, cycle_source_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family]
  · rw [if_neg within, if_neg within]


theorem cycle_source_DAG_ALL_vertices_sources_plain_count_ONE (n : Nat) : UnlabeledDAGExactSourceNumber n n = 1 := by
  let graph : {E : Fin n → Fin n → Prop // DAGWithExactSources (finListing n) n E} :=
    ⟨fun _ _ => False, (fun _ _ edge _ => edge),
      ((selection_size_full_iff (finListing n) (Source (fun _ _ : Fin n => False))).mpr (fun _ _ edge => edge)).trans
        (fin_listing_length n)⟩
  let point : UnlabeledDAGExactSourceFamily n n := Quotient.mk _ graph
  have unique (other : UnlabeledDAGExactSourceFamily n n) : other = point := by
    induction other using Quotient.inductionOn with
    | h other =>
      have full : selectionSize (finListing n).elements (Source other.val) = (finListing n).elements.length :=
        other.property.2.trans (fin_listing_length n).symm
      have all := (selection_size_full_iff (finListing n) (Source other.val)).mp full
      have edges : other.val = (fun _ _ => False) := by
        funext a b
        apply propext
        exact ⟨fun edge => False.elim (all b a edge), False.elim⟩
      exact congrArg (Quotient.mk (graphFamilyPlainSetoid (DAGWithExactSources (finListing n) n))) (Subtype.ext edges)
  exact finite_listing_unique_cardinality (unlabeledDAGExactSourceListing n n) point unique

theorem cycle_source_DAG_ZERO_sources_plain_count_ZERO_at_positive_order (n : Nat) (positive : 0 < n) :
    UnlabeledDAGExactSourceNumber n 0 = 0 := by
  apply cardinality_empty
  intro other
  induction other using Quotient.inductionOn with
  | h graph =>
    have source := dag_source_count_positive (finListing n) ⟨0, positive⟩ ⟨graph.val, graph.property.1⟩
    have zero := graph.property.2
    change 0 < selectionSize (finListing n).elements (Source graph.val) at source
    change selectionSize (finListing n).elements (Source graph.val) = 0 at zero
    omega

theorem a122078_ALL_row_FIRST_values_are_ONE_including_row_ZERO (n : Nat) : A122078Native n 0 = 1 := by
  rw [a122078_ENTIRE_literal_n_MINUS_k_source_cell_NATIVE, A122078EntryNumber, if_pos (Nat.zero_le n), Nat.sub_zero,
    cycle_source_DAG_ALL_vertices_sources_plain_count_ONE]

theorem a122078_ALL_positive_row_LAST_values_are_ZERO (n : Nat) (positive : 0 < n) : A122078Native n n = 0 := by
  rw [a122078_ENTIRE_literal_n_MINUS_k_source_cell_NATIVE, A122078EntryNumber, if_pos (Nat.le_refl n), Nat.sub_self,
    cycle_source_DAG_ZERO_sources_plain_count_ZERO_at_positive_order n positive]

abbrev UnlabeledDAGSourceNativeCache := List ((Nat × Nat) × Nat)

noncomputable def UnlabeledDAGSourceNativeCacheModels (cache : UnlabeledDAGSourceNativeCache) : Prop :=
  ∀ n wanted value, cache.lookup (n, wanted) = some value → value = UnlabeledDAGExactSourceNumber n wanted

def unlabeledDAGSourceNativeQuery (n wanted : Nat) (cache : UnlabeledDAGSourceNativeCache) : Nat × UnlabeledDAGSourceNativeCache :=
  match cache.lookup (n, wanted) with
  | some value => (value, cache)
  | none => let value := unlabeledDAGExactSourceNative n wanted; (value, ((n, wanted), value) :: cache)

theorem cycle_source_DAG_native_query_ENTIRE_count_and_cache_models
    (n wanted : Nat) (cache : UnlabeledDAGSourceNativeCache) (models : UnlabeledDAGSourceNativeCacheModels cache) :
    (unlabeledDAGSourceNativeQuery n wanted cache).fst = UnlabeledDAGExactSourceNumber n wanted ∧
      UnlabeledDAGSourceNativeCacheModels (unlabeledDAGSourceNativeQuery n wanted cache).snd := by
  unfold unlabeledDAGSourceNativeQuery
  cases found : cache.lookup (n, wanted) with
  | some value => exact ⟨models n wanted value found, models⟩
  | none =>
    refine ⟨cycle_source_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family n wanted, ?_⟩
    intro query sources value hit
    by_cases same : (query, sources) = (n, wanted)
    · have first := congrArg Prod.fst same
      have second := congrArg Prod.snd same
      dsimp only [Prod.fst, Prod.snd] at first second
      subst query; subst sources
      simp only [List.lookup_cons_self] at hit
      cases hit
      exact cycle_source_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family n wanted
    · have different : ((query, sources) == (n, wanted)) = false := beq_eq_false_iff_ne.mpr same
      have previous : cache.lookup (query, sources) = some value := by simpa only [List.lookup_cons, different] using hit
      exact models query sources value previous

def unlabeledDAGSourceNativeHistory (requests : List (Nat × Nat)) : UnlabeledDAGSourceNativeCache :=
  requests.foldl (fun cache key => (unlabeledDAGSourceNativeQuery key.fst key.snd cache).snd) []

theorem cycle_source_DAG_EVERY_cold_native_history_DERIVES_exact_cache_models (requests : List (Nat × Nat)) :
    UnlabeledDAGSourceNativeCacheModels (unlabeledDAGSourceNativeHistory requests) := by
  have all : ∀ items : List (Nat × Nat), ∀ cache, UnlabeledDAGSourceNativeCacheModels cache →
      UnlabeledDAGSourceNativeCacheModels
        (items.foldl (fun cache key => (unlabeledDAGSourceNativeQuery key.fst key.snd cache).snd) cache) := by
    intro items
    induction items with
    | nil => intro cache models; exact models
    | cons key rest ih =>
      intro cache models
      exact ih _ (cycle_source_DAG_native_query_ENTIRE_count_and_cache_models key.fst key.snd cache models).2
  exact all requests [] (by intro n wanted value impossible; simp at impossible)

def A122078CachedNative (requests : List (Nat × Nat)) (n k : Nat) : Nat :=
  if k ≤ n then (unlabeledDAGSourceNativeQuery n (n-k) (unlabeledDAGSourceNativeHistory requests)).fst else 0

theorem a122078_ENTIRE_cell_after_EVERY_cold_native_cache_history (requests : List (Nat × Nat)) (n k : Nat) :
    A122078CachedNative requests n k = A122078EntryNumber n k := by
  unfold A122078CachedNative A122078EntryNumber
  by_cases within : k ≤ n
  · rw [if_pos within, if_pos within]
    exact (cycle_source_DAG_native_query_ENTIRE_count_and_cache_models n (n-k) _
      (cycle_source_DAG_EVERY_cold_native_history_DERIVES_exact_cache_models requests)).1
  · rw [if_neg within, if_neg within]

theorem cycle_source_DAG_actual_native_memo_HIT_skips_recomputation
    (n wanted value : Nat) (cache : UnlabeledDAGSourceNativeCache) (hit : cache.lookup (n, wanted) = some value) :
    unlabeledDAGSourceNativeQuery n wanted cache = (value, cache) := by
  simp [unlabeledDAGSourceNativeQuery, hit]

def A122078NativeRow (n : Nat) : List Nat := List.ofFn (fun k : Fin (n+1) => A122078Native n k.val)

theorem a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell (n : Nat) :
    (A122078NativeRow n).length = n + 1 ∧
    ∀ k, k ≤ n → (A122078NativeRow n).getD k 0 = A122078EntryNumber n k := by
  refine ⟨List.length_ofFn, ?_⟩
  intro k within
  rw [A122078NativeRow, ← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  exact a122078_ENTIRE_literal_n_MINUS_k_source_cell_NATIVE n k

def A122078NativeFlat : Nat → List Nat
  | 0 => A122078NativeRow 0
  | bound+1 => A122078NativeFlat bound ++ A122078NativeRow (bound+1)

theorem a122078_ENTIRE_FLAT_length (bound : Nat) :
    (A122078NativeFlat bound).length = optionalDagTriangleSize (bound+1) := by
  induction bound with
  | zero =>
    rw [A122078NativeFlat, (a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell 0).1]
    rfl
  | succ bound ih =>
    rw [A122078NativeFlat, List.length_append, ih, (a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell (bound+1)).1]
    rfl

theorem a122078_ENTIRE_FLAT_ALL_row_column_getter (bound n k : Nat) (included : n ≤ bound) (column : k ≤ n) :
    (A122078NativeFlat bound).getD (optionalDagTriangleSize n + k) 0 = A122078EntryNumber n k := by
  induction bound with
  | zero =>
    have row : n = 0 := by omega
    have col : k = 0 := by omega
    subst n; subst k
    exact (a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell 0).2 0 (by omega)
  | succ bound ih =>
    by_cases previous : n ≤ bound
    · rw [A122078NativeFlat, optional_DAG_native_append_getter_BEFORE]
      · exact ih previous
      · rw [a122078_ENTIRE_FLAT_length]
        have order := optional_DAG_triangle_size_monotone (n+1) (bound+1) (by omega)
        have step : optionalDagTriangleSize (n+1) = optionalDagTriangleSize n + (n+1) := rfl
        omega
    · have row : n = bound+1 := by omega
      subst n
      rw [A122078NativeFlat, ← a122078_ENTIRE_FLAT_length bound,
        optional_DAG_native_append_getter_AFTER]
      · exact (a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell (bound+1)).2 k column
      · rw [(a122078_ENTIRE_zero_BASED_native_ROW_length_and_cell (bound+1)).1]; omega

theorem a122078_ENTIRE_FLAT_published_ZERO_based_quadratic_index
    (bound n k : Nat) (included : n ≤ bound) (column : k ≤ n) :
    (A122078NativeFlat bound).getD (n*(n+1)/2+k) 0 = A122078EntryNumber n k := by
  rw [← optional_DAG_triangle_size_exact_QUADRATIC n]
  exact a122078_ENTIRE_FLAT_ALL_row_column_getter bound n k included column

theorem a122078_ENTIRE_FLAT_every_index_HAS_valid_ROW_and_column (bound index : Nat)
    (within : index < (A122078NativeFlat bound).length) :
    ∃ n k, n ≤ bound ∧ k ≤ n ∧ index = optionalDagTriangleSize n + k := by
  have valid : index < (A058876NativeFlat (bound+1)).length := by
    rw [a058876_ENTIRE_FLAT_triangle_length, ← a122078_ENTIRE_FLAT_length]
    exact within
  obtain ⟨n, k, positive, included, column, wide, same⟩ :=
    a058876_ENTIRE_FLAT_every_published_index_has_a_VALID_ROW_and_column (bound+1) index valid
  exact ⟨n-1, k-1, by omega, by omega, same⟩

theorem a122078_ENTIRE_FLAT_valid_coordinates_HAVE_unique_indices (n k m l : Nat)
    (kWithin : k ≤ n) (lWithin : l ≤ m) (same : optionalDagTriangleSize n + k = optionalDagTriangleSize m + l) :
    n = m ∧ k = l := by
  have equal := a058876_ENTIRE_flat_triangle_VALID_coordinates_HAVE_UNIQUE_indices
    (n+1) (k+1) (m+1) (l+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel_right] using same)
  omega

def A122078NativeSequence (bound : Nat) : List Nat := (A122078NativeFlat bound).take (bound+1)

theorem a122078_ENTIRE_native_sequence_exact_ZERO_offset_length (bound : Nat) :
    (A122078NativeSequence bound).length = bound+1 := by
  rw [A122078NativeSequence, List.length_take, a122078_ENTIRE_FLAT_length,
    Nat.min_eq_left (optional_DAG_triangle_size_covers_ALL_positive_flat_indices (bound+1))]

theorem a122078_ENTIRE_native_sequence_ALL_ROW_column_getter (bound n k : Nat) (column : k ≤ n)
    (included : n*(n+1)/2+k ≤ bound) :
    (A122078NativeSequence bound).getD (n*(n+1)/2+k) 0 = A122078EntryNumber n k := by
  have first := optional_DAG_triangle_size_covers_ALL_positive_flat_indices n
  rw [optional_DAG_triangle_size_exact_QUADRATIC] at first
  have rowWithin : n ≤ bound := by omega
  rw [A122078NativeSequence, ← List.getElem_eq_getD (h := by
    rw [List.length_take, a122078_ENTIRE_FLAT_length]
    have length := optional_DAG_triangle_size_covers_ALL_positive_flat_indices (bound+1)
    omega), List.getElem_take, List.getElem_eq_getD]
  exact a122078_ENTIRE_FLAT_published_ZERO_based_quadratic_index bound n k rowWithin column

def optionalUnlabeledDAGSourceAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A122078" then some (A122078NativeSequence bound) else none

theorem a122078_LITERAL_ID_native_selector (bound : Nat) :
    optionalUnlabeledDAGSourceAdapterSequence "A122078" bound = some (A122078NativeSequence bound) := by
  simp [optionalUnlabeledDAGSourceAdapterSequence]

theorem a122078_unknown_ID_fails_closed (entry : String) (bound : Nat) (unknown : entry ≠ "A122078") :
    optionalUnlabeledDAGSourceAdapterSequence entry bound = none := by
  simp [optionalUnlabeledDAGSourceAdapterSequence, unknown]


theorem cycle_source_DAG_every_vertex_is_REACHED_from_a_genuine_SOURCE
    (vertices : FiniteListing V) (E : V → V → Prop) (acyclic : Acyclic E) (target : V) :
    ∃ root, Source E root ∧ Reach E root target := by
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction target
  intro v ih
  by_cases source : Source E v
  · exact ⟨v, source, Reach.refl⟩
  · have incoming : ∃ a, E a v := by
      apply Classical.byContradiction
      intro absent
      apply source
      intro a edge
      exact absent ⟨a, edge⟩
    obtain ⟨a, edge⟩ := incoming
    obtain ⟨root, noIncoming, path⟩ := ih a edge
    exact ⟨root, noIncoming, Reach.tail path edge⟩

theorem cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source
    (vertices : FiniteListing V) (E : V → V → Prop) (acyclic : Acyclic E) :
    selectionSize vertices.elements (Source E) = 1 ↔ ∃ root, Source E root ∧ Flow E root := by
  constructor
  · intro one
    let selected := subtypeListing vertices (Source E)
    have length : selected.elements.length = 1 := (selection_size_listing vertices (Source E)).trans one
    obtain ⟨root, listing⟩ := List.length_eq_one_iff.mp length
    have unique (v : V) (source : Source E v) : v = root.val := by
      have member := selected.complete ⟨v, source⟩
      rw [listing] at member
      exact congrArg Subtype.val (List.mem_singleton.mp member)
    refine ⟨root.val, root.property, ?_⟩
    intro v
    obtain ⟨before, source, path⟩ := cycle_source_DAG_every_vertex_is_REACHED_from_a_genuine_SOURCE vertices E acyclic v
    rw [unique before source] at path
    exact path
  · rintro ⟨root, source, reaches⟩
    have unique (v : {v : V // Source E v}) : v = ⟨root, source⟩ := by
      apply Subtype.ext
      exact (source_reach_only v.property (reaches v.val)).symm
    rw [← selection_size_listing, finite_listing_unique (subtypeListing vertices (Source E)) ⟨root, source⟩ unique]
    rfl

def DAGWithGlobalSource (E : V → V → Prop) : Prop := Acyclic E ∧ ∃ root, Source E root ∧ Flow E root

theorem cycle_source_DAG_literal_unique_LOCAL_source_family_EQUALS_GLOBAL_source_family (vertices : FiniteListing V) :
    DAGWithExactSources vertices 1 = @DAGWithGlobalSource V := by
  funext E
  apply propext
  constructor
  · rintro ⟨acyclic, one⟩
    exact ⟨acyclic, (cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices E acyclic).mp one⟩
  · rintro ⟨acyclic, global⟩
    exact ⟨acyclic, (cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices E acyclic).mpr global⟩

theorem cycle_source_DAG_ALL_plain_isomorphisms_CARRY_structurally_unique_GLOBAL_source
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (root : V) (target : W)
    (source : Source E root) (reaches : Flow F target) : iso.forward root = target :=
  (source_reach_only (graph_iso_source iso source) (reaches (iso.forward root))).symm

abbrev A350415Family (n : Nat) := Quotient (graphFamilyPlainSetoid (@DAGWithGlobalSource (Fin n)))

noncomputable def a350415FamilyListing (n : Nat) : FiniteListing (A350415Family n) :=
  graphFamilyPlainOrbitListing (finListing n) DAGWithGlobalSource

noncomputable def A350415EntryNumber (n : Nat) : Nat := finiteCardinality ⟨a350415FamilyListing n⟩

theorem a350415_ENTIRE_literal_unrooted_GLOBAL_source_DAG_quotient_EQUALS_exactly_ONE_SOURCE (n : Nat) :
    A350415EntryNumber n = UnlabeledDAGExactSourceNumber n 1 := by
  exact (congrArg (fun family : (Fin n → Fin n → Prop) → Prop =>
    finiteCardinality ⟨graphFamilyPlainOrbitListing (finListing n) family⟩)
    (cycle_source_DAG_literal_unique_LOCAL_source_family_EQUALS_GLOBAL_source_family (finListing n))).symm

def A350415Native (n : Nat) : Nat := unlabeledDAGExactSourceNative n 1

theorem a350415_ENTIRE_literal_GLOBAL_source_DAG_count_NATIVE (n : Nat) :
    A350415Native n = A350415EntryNumber n := by
  rw [A350415Native, cycle_source_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family,
    a350415_ENTIRE_literal_unrooted_GLOBAL_source_DAG_quotient_EQUALS_exactly_ONE_SOURCE]

def A350415CachedNative (requests : List (Nat × Nat)) (n : Nat) : Nat :=
  (unlabeledDAGSourceNativeQuery n 1 (unlabeledDAGSourceNativeHistory requests)).fst

theorem a350415_ENTIRE_GLOBAL_source_native_after_EVERY_cold_cache_history (requests : List (Nat × Nat)) (n : Nat) :
    A350415CachedNative requests n = A350415EntryNumber n := by
  rw [a350415_ENTIRE_literal_unrooted_GLOBAL_source_DAG_quotient_EQUALS_exactly_ONE_SOURCE]
  exact (cycle_source_DAG_native_query_ENTIRE_count_and_cache_models n 1 _
    (cycle_source_DAG_EVERY_cold_native_history_DERIVES_exact_cache_models requests)).1

def A350415PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A350415Native 1 bound

theorem a350415_ENTIRE_published_positive_OFFSET_one_whole_native_TABLE (bound : Nat) :
    (A350415PositiveNativeTable bound).length = bound ∧
    ∀ n, 1 ≤ n → n ≤ bound → (A350415PositiveNativeTable bound).getD (n-1) 0 = A350415EntryNumber n := by
  have table := optional_DAG_ENTIRE_offset_native_table_length_and_getter A350415Native 1 bound
  refine ⟨by simpa [A350415PositiveNativeTable] using table.1, ?_⟩
  intro n positive within
  simpa only [A350415PositiveNativeTable, a350415_ENTIRE_literal_GLOBAL_source_DAG_count_NATIVE n] using table.2 n positive within

theorem a350415_native_table_BELOW_published_offset_IS_empty : A350415PositiveNativeTable 0 = [] := rfl

def optionalUnlabeledDAGGlobalSourceAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A350415" then some (A350415PositiveNativeTable bound) else none

theorem a350415_LITERAL_ID_native_selector (bound : Nat) :
    optionalUnlabeledDAGGlobalSourceAdapterSequence "A350415" bound = some (A350415PositiveNativeTable bound) := by
  simp [optionalUnlabeledDAGGlobalSourceAdapterSequence]

theorem a350415_unknown_ID_fails_closed (entry : String) (bound : Nat) (unknown : entry ≠ "A350415") :
    optionalUnlabeledDAGGlobalSourceAdapterSequence entry bound = none := by
  simp [optionalUnlabeledDAGGlobalSourceAdapterSequence, unknown]


variable {A B : Type}

/-- The independent core/cross data retain every actual physical edge. -/
def cycleDAGSplitSourceDataLabels (left : LabelIso A A) (right : LabelIso B B) :
    LabelIso {graph : UnrestrictedFixedDAG (left.sum right) // ∀ a, Source graph.val.val (.inl a)}
      (UnrestrictedFixedDAG right × InvariantPredicate (left.product right)) where
  forward graph :=
    (⟨(sourceLayerEncode ⟨graph.val.val.val, graph.val.val.property, graph.property⟩).fst,
        fun a b => graph.val.property (.inr a) (.inr b)⟩,
      ⟨fun pair => graph.val.val.val (.inl pair.fst) (.inr pair.snd),
        fun pair => graph.val.property (.inl pair.fst) (.inr pair.snd)⟩)
  backward data :=
    ⟨⟨⟨sourceLayerRelation data.fst.val.val (fun a b => data.snd.val (a,b)),
      (source_layer_acyclic_iff _ _).mpr data.fst.val.property⟩, by
        intro a b
        cases a <;> cases b
        · exact Iff.rfl
        · exact data.snd.property _
        · exact Iff.rfl
        · exact data.fst.property _ _⟩,
      source_layer_left_source _ _⟩
  left_inverse graph := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact source_layer_relation_roundtrip graph.val.val.val graph.property
  right_inverse data := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

noncomputable def cycleDAGPhysicalSourceSplitLabels (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    LabelIso {graph : UnrestrictedFixedDAG permutation // ∀ v, selected.val v → Source graph.val.val v}
      {graph : UnrestrictedFixedDAG
        ((invariantSubsetPermutation permutation selected).sum
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) //
        ∀ a : {v // selected.val v}, Source graph.val.val (.inl a)} := by
  let split := predicateLabelIso selected.val
  let first := invariantSubsetPermutation permutation selected
  let second := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let whole := unrestrictedDAGFixedTransportLabels split permutation (first.sum second)
    (invariant_subset_split_commutes permutation selected)
  refine markedSubtypeLabels whole _ _ ?_
  intro graph
  constructor
  · intro sources v chosen
    have old := (transported_dag_source_at split graph.val (.inl ⟨v,chosen⟩)).mp (sources ⟨v,chosen⟩)
    exact old
  · intro sources a
    exact (transported_dag_source_at split graph.val (.inl a)).mpr (sources a.val a.property)

noncomputable def cycleDAGSelectedSourceDataLabels (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    LabelIso {graph : UnrestrictedFixedDAG permutation // ∀ v, selected.val v → Source graph.val.val v}
      (UnrestrictedFixedDAG (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) ×
        InvariantPredicate ((invariantSubsetPermutation permutation selected).product
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))) :=
  (cycleDAGPhysicalSourceSplitLabels permutation selected).trans
    (cycleDAGSplitSourceDataLabels (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))

/-- Sink statistics are proved through the actual complete physical graph map. -/
theorem cycle_source_sink_selected_SOURCE_ENTIRE_actual_sink_statistics
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (graph : {graph : UnrestrictedFixedDAG permutation // ∀ v, selected.val v → Source graph.val.val v}) :
    let data := (cycleDAGSelectedSourceDataLabels permutation selected).forward graph
    selectionSize vertices.elements (Sink graph.val.val.val) =
      selectionSize (subtypeListing vertices selected.val).elements
        (fun a => ∀ b, ¬ data.snd.val (a,b)) +
      selectionSize (subtypeListing vertices (fun v => ¬ selected.val v)).elements (Sink data.fst.val.val) := by
  let first := subtypeListing vertices selected.val
  let second := subtypeListing vertices (fun v => ¬ selected.val v)
  let split := (cycleDAGPhysicalSourceSplitLabels permutation selected).forward graph
  let data := (cycleDAGSelectedSourceDataLabels permutation selected).forward graph
  have moved := transported_dag_sink_count vertices (sumListing first second) (predicateLabelIso selected.val) graph.val.val
  change selectionSize vertices.elements (Sink graph.val.val.val) =
    selectionSize (sumListing first second).elements (Sink split.val.val.val) at moved
  have recovered := source_layer_relation_roundtrip split.val.val.val split.property
  have counted := source_layer_sink_count first second data.fst.val.val (fun a b => data.snd.val (a,b))
  have same : sourceLayerRelation data.fst.val.val (fun a b => data.snd.val (a,b)) = split.val.val.val := recovered
  have measured := congrArg (fun E => selectionSize (sumListing first second).elements (Sink E)) same
  exact moved.trans (measured.symm.trans counted)

abbrev UnrestrictedFixedDAGSinkFamily (vertices : FiniteListing V) (permutation : LabelIso V V) (sinks : Nat) :=
  {graph : UnrestrictedFixedDAG permutation // selectionSize vertices.elements (Sink graph.val.val) = sinks}

noncomputable def unrestrictedFixedDAGSinkListing (vertices : FiniteListing V) (permutation : LabelIso V V) (sinks : Nat) :
    FiniteListing (UnrestrictedFixedDAGSinkFamily vertices permutation sinks) :=
  subtypeListing (unrestrictedFixedDAGListing vertices permutation) _

noncomputable def UnrestrictedFixedDAGSinkNumber (vertices : FiniteListing V) (permutation : LabelIso V V) (sinks : Nat) : Nat :=
  finiteCardinality ⟨unrestrictedFixedDAGSinkListing vertices permutation sinks⟩

def cycleDAGFixedSourceSinkReversalLabels (vertices : FiniteListing V) (permutation : LabelIso V V) (count : Nat) :
    LabelIso (UnrestrictedFixedDAGSourceFamily vertices permutation count)
      (UnrestrictedFixedDAGSinkFamily vertices permutation count) where
  forward graph := ⟨⟨⟨fun a b => graph.val.val.val b a, acyclic_reverse graph.val.val.property⟩,
    fun a b => graph.val.property b a⟩, graph.property⟩
  backward graph := ⟨⟨⟨fun a b => graph.val.val.val b a, acyclic_reverse graph.val.val.property⟩,
    fun a b => graph.val.property b a⟩, graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem cycle_source_sink_ENTIRE_fixed_sink_count_IS_source_count
    (vertices : FiniteListing V) (permutation : LabelIso V V) (count : Nat) :
    UnrestrictedFixedDAGSinkNumber vertices permutation count = UnrestrictedFixedDAGSourceNumber vertices permutation count := by
  let labels := cycleDAGFixedSourceSinkReversalLabels vertices permutation count
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

/-- The nonempty cross rows are an independent population, with the actual
product permutation acting on every selected and remaining physical vertex. -/
abbrev CycleDAGNonemptyCross (left : LabelIso A A) (right : LabelIso B B) :=
  {cross : InvariantPredicate (left.product right) // ∀ a, ∃ b, cross.val (a,b)}

noncomputable def cycleDAGNonemptyCrossListing (first : FiniteListing A) (second : FiniteListing B)
    (left : LabelIso A A) (right : LabelIso B B) : FiniteListing (CycleDAGNonemptyCross left right) :=
  subtypeListing (invariantPredicateListing (productListing first second) (left.product right)) _

noncomputable def CycleDAGNonemptyCrossNumber (first : FiniteListing A) (second : FiniteListing B)
    (left : LabelIso A A) (right : LabelIso B B) : Nat :=
  finiteCardinality ⟨cycleDAGNonemptyCrossListing first second left right⟩

theorem cycle_source_sink_ENTIRE_empty_row_count_ZERO_iff_ALL_rows_nonempty
    (first : FiniteListing A) (cross : A × B → Prop) :
    selectionSize first.elements (fun a => ∀ b, ¬ cross (a,b)) = 0 ↔ ∀ a, ∃ b, cross (a,b) := by
  constructor
  · intro zero a
    apply Classical.byContradiction
    intro none
    exact selection_size_zero_no_member zero (first.complete a) (fun b edge => none ⟨b,edge⟩)
  · intro rows
    unfold selectionSize
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro a _
      intro bad
      have missed := of_decide_eq_true bad
      obtain ⟨b,edge⟩ := rows a
      exact missed b edge

theorem cycle_source_sink_ENTIRE_one_sink_DATA_iff_core_one_sink_AND_ALL_rows_nonempty
    (first : FiniteListing A) (second : FiniteListing B) (anchor : B) (right : LabelIso B B)
    (data : UnrestrictedFixedDAG right × (A × B → Prop)) :
    selectionSize first.elements (fun a => ∀ b, ¬ data.snd (a,b)) +
      selectionSize second.elements (Sink data.fst.val.val) = 1 ↔
    selectionSize second.elements (Sink data.fst.val.val) = 1 ∧ ∀ a, ∃ b, data.snd (a,b) := by
  have positive := dag_sink_count_positive second anchor data.fst.val
  have zero := cycle_source_sink_ENTIRE_empty_row_count_ZERO_iff_ALL_rows_nonempty first data.snd
  constructor
  · intro count
    exact ⟨by omega, zero.mp (by omega)⟩
  · intro count
    have empty := zero.mpr count.2
    omega


abbrev CycleDAGSelectedSourceOneSink (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :=
  {graph : UnrestrictedFixedDAG permutation //
    (∀ v, selected.val v → Source graph.val.val v) ∧ selectionSize vertices.elements (Sink graph.val.val) = 1}

noncomputable def cycleDAGSelectedSourceOneSinkListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : FiniteListing (CycleDAGSelectedSourceOneSink vertices permutation selected) :=
  subtypeListing (unrestrictedFixedDAGListing vertices permutation) _

noncomputable def CycleDAGSelectedSourceOneSinkNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Nat :=
  finiteCardinality ⟨cycleDAGSelectedSourceOneSinkListing vertices permutation selected⟩

/-- BOTH original selected-source/one-sink graph maps, over independent core
and nonempty-row populations. Nonempty remainder is explicit; singleton handled separately. -/
noncomputable def cycleDAGSelectedSourceOneSinkLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (anchor : {v // ¬ selected.val v}) :
    LabelIso (CycleDAGSelectedSourceOneSink vertices permutation selected)
      (UnrestrictedFixedDAGSinkFamily (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) 1 ×
      CycleDAGNonemptyCross (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) := by
  let first := subtypeListing vertices selected.val
  let second := subtypeListing vertices (fun v => ¬ selected.val v)
  let left := invariantSubsetPermutation permutation selected
  let right := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let labels := cycleDAGSelectedSourceDataLabels permutation selected
  have condition (graph : {graph : UnrestrictedFixedDAG permutation // ∀ v, selected.val v → Source graph.val.val v}) :
      selectionSize vertices.elements (Sink graph.val.val.val) = 1 ↔
      selectionSize second.elements (Sink (labels.forward graph).fst.val.val) = 1 ∧
        ∀ a, ∃ b, (labels.forward graph).snd.val (a,b) := by
    rw [cycle_source_sink_selected_SOURCE_ENTIRE_actual_sink_statistics vertices permutation selected graph]
    exact cycle_source_sink_ENTIRE_one_sink_DATA_iff_core_one_sink_AND_ALL_rows_nonempty
      first second anchor right ((labels.forward graph).fst, (labels.forward graph).snd.val)
  let refined := markedSubtypeLabels labels
    (fun graph => selectionSize vertices.elements (Sink graph.val.val.val) = 1)
    (fun data => selectionSize second.elements (Sink data.fst.val.val) = 1 ∧ ∀ a, ∃ b, data.snd.val (a,b))
    (fun graph => (condition graph).symm)
  let flatten : LabelIso (CycleDAGSelectedSourceOneSink vertices permutation selected)
      {graph : {graph : UnrestrictedFixedDAG permutation // ∀ v, selected.val v → Source graph.val.val v} //
        selectionSize vertices.elements (Sink graph.val.val.val) = 1} :=
    ⟨fun graph => ⟨⟨graph.val,graph.property.1⟩,graph.property.2⟩,
      fun graph => ⟨graph.val.val,graph.val.property,graph.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let product : LabelIso
      {data : UnrestrictedFixedDAG right × InvariantPredicate (left.product right) //
        selectionSize second.elements (Sink data.fst.val.val) = 1 ∧ ∀ a, ∃ b, data.snd.val (a,b)}
      (UnrestrictedFixedDAGSinkFamily second right 1 × CycleDAGNonemptyCross left right) :=
    ⟨fun data => (⟨data.val.fst,data.property.1⟩,⟨data.val.snd,data.property.2⟩),
      fun data => ⟨(data.fst.val,data.snd.val),data.fst.property,data.snd.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact flatten.trans (refined.trans product)

/-- Full fixed-permutation intersection count, not a source/sink marginal. -/
theorem cycle_source_sink_ENTIRE_actual_selected_SOURCE_one_SINK_independent_FACTOR
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (anchor : {v // ¬ selected.val v}) :
    CycleDAGSelectedSourceOneSinkNumber vertices permutation selected =
      UnrestrictedFixedDAGSourceNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) 1 *
      CycleDAGNonemptyCrossNumber (subtypeListing vertices selected.val)
        (subtypeListing vertices (fun v => ¬ selected.val v)) (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) := by
  let first := subtypeListing vertices selected.val
  let second := subtypeListing vertices (fun v => ¬ selected.val v)
  let left := invariantSubsetPermutation permutation selected
  let right := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let core := unrestrictedFixedDAGSinkListing second right 1
  let cross := cycleDAGNonemptyCrossListing first second left right
  let labels := cycleDAGSelectedSourceOneSinkLabels vertices permutation selected anchor
  have count := cardinality_bijection ⟨cycleDAGSelectedSourceOneSinkListing vertices permutation selected⟩
    ⟨productListing core cross⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product := cardinality_product ⟨core⟩ ⟨cross⟩ ⟨productListing core cross⟩
  have sink := cycle_source_sink_ENTIRE_fixed_sink_count_IS_source_count second right 1
  exact count.trans (product.trans (congrArg (fun n => n * finiteCardinality ⟨cross⟩) sink))


/-- Full empty-core branch: every selected-source graph is literally edgeless.
A single sink then forces exactly one physical vertex. -/
theorem cycle_source_sink_ENTIRE_selected_SOURCE_empty_CORE_boundary
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (empty : ∀ v, selected.val v) :
    CycleDAGSelectedSourceOneSinkNumber vertices permutation selected =
      if vertices.elements.length = 1 then 1 else 0 := by
  have edges (graph : CycleDAGSelectedSourceOneSink vertices permutation selected) :
      graph.val.val.val = (fun _ _ => False) := by
    funext a b
    exact propext ⟨fun edge => False.elim (graph.property.1 b (empty b) a edge),False.elim⟩
  have cardinal (graph : CycleDAGSelectedSourceOneSink vertices permutation selected) : vertices.elements.length = 1 := by
    have sinks := graph.property.2
    rw [edges graph] at sinks
    have all := (selection_size_full_iff vertices (Sink (fun _ _ : V => False))).mpr (fun _ _ edge => edge)
    exact all.symm.trans sinks
  by_cases size : vertices.elements.length = 1
  · rw [if_pos size]
    let point : CycleDAGSelectedSourceOneSink vertices permutation selected :=
      ⟨⟨⟨fun _ _ => False,fun _ _ edge _ => edge⟩,fun _ _ => Iff.rfl⟩,
        (fun _ _ _ edge => edge),
        ((selection_size_full_iff vertices (Sink (fun _ _ : V => False))).mpr (fun _ _ edge => edge)).trans size⟩
    exact finite_listing_unique_cardinality (cycleDAGSelectedSourceOneSinkListing vertices permutation selected)
      point (fun graph => Subtype.ext (Subtype.ext (Subtype.ext (edges graph))))
  · rw [if_neg size]
    exact cardinality_empty _ (fun graph => size (cardinal graph))

noncomputable def cycleDAGOneSinkSelectedSourceFactor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Nat :=
  if (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length = 0 then
    if vertices.elements.length = 1 then 1 else 0
  else
    UnrestrictedFixedDAGSourceNumber (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) 1 *
    CycleDAGNonemptyCrossNumber (subtypeListing vertices selected.val)
      (subtypeListing vertices (fun v => ¬ selected.val v)) (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))

theorem cycle_source_sink_ENTIRE_selected_SOURCE_one_SINK_FACTOR_including_ALL_boundaries
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    CycleDAGSelectedSourceOneSinkNumber vertices permutation selected =
      cycleDAGOneSinkSelectedSourceFactor vertices permutation selected := by
  unfold cycleDAGOneSinkSelectedSourceFactor
  by_cases zero : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length = 0
  · rw [if_pos zero]
    apply cycle_source_sink_ENTIRE_selected_SOURCE_empty_CORE_boundary
    intro v
    apply Classical.byContradiction
    intro missed
    have member := (subtypeListing vertices (fun v => ¬ selected.val v)).complete ⟨v,missed⟩
    rw [List.eq_nil_of_length_eq_zero zero] at member
    exact List.not_mem_nil member
  · rw [if_neg zero]
    have nonempty : (subtypeListing vertices (fun v => ¬ selected.val v)).elements ≠ [] := by
      intro nil
      exact zero (by rw [nil]; rfl)
    obtain ⟨anchor,_⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact cycle_source_sink_ENTIRE_actual_selected_SOURCE_one_SINK_independent_FACTOR vertices permutation selected anchor

abbrev UnrestrictedFixedDAGSourceSinkFamily (vertices : FiniteListing V) (permutation : LabelIso V V) (sources sinks : Nat) :=
  {graph : UnrestrictedFixedDAG permutation //
    selectionSize vertices.elements (Source graph.val.val) = sources ∧ selectionSize vertices.elements (Sink graph.val.val) = sinks}

noncomputable def unrestrictedFixedDAGSourceSinkListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sources sinks : Nat) : FiniteListing (UnrestrictedFixedDAGSourceSinkFamily vertices permutation sources sinks) :=
  subtypeListing (unrestrictedFixedDAGListing vertices permutation) _

noncomputable def UnrestrictedFixedDAGSourceSinkNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sources sinks : Nat) : Nat := finiteCardinality ⟨unrestrictedFixedDAGSourceSinkListing vertices permutation sources sinks⟩

/-- Source-orbit intersections inside the genuine one-sink population. -/
noncomputable def cycleDAGOneSinkSourceEventLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : PermutationOrbit permutation → Prop) :
    LabelIso {graph : UnrestrictedFixedDAGSinkFamily vertices permutation 1 //
      SelectionHit (quotientListing vertices (permutationOrbitSetoid permutation)).elements
        (Source (PermutationOrbitRelation graph.val.val.val permutation)) selected}
      (CycleDAGSelectedSourceOneSink vertices permutation (sourceOrbitSelectionPredicate permutation selected)) where
  forward graph := ⟨graph.val.val,
    (source_orbit_selection_iff vertices permutation graph.val.val.property selected).mp graph.property,graph.val.property⟩
  backward graph := ⟨⟨graph.val,graph.property.2⟩,
    (source_orbit_selection_iff vertices permutation graph.val.property selected).mpr graph.property.1⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- ENTIRE genuine joint fixed-DAG count, obtained from independent actual
one-sink source intersections, with the singleton and empty-core branch retained. -/
theorem cycle_source_sink_ENTIRE_original_joint_one_SINK_source_COUNT_support_inversion
    (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) :
    (UnrestrictedFixedDAGSourceSinkNumber vertices permutation sources 1 : Int) =
      ((predicateCandidates (quotientListing vertices (permutationOrbitSetoid permutation)).elements).map (fun selected =>
        cycleSourceSubsetMobius (quotientListing vertices (permutationOrbitSetoid permutation)).elements selected
          (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0) *
        (cycleDAGOneSinkSelectedSourceFactor vertices permutation (sourceOrbitSelectionPredicate permutation selected) : Int))).sum := by
  let population := unrestrictedFixedDAGSinkListing vertices permutation 1
  let events := quotientListing vertices (permutationOrbitSetoid permutation)
  let hit := fun graph : UnrestrictedFixedDAGSinkFamily vertices permutation 1 =>
    Source (PermutationOrbitRelation graph.val.val.val permutation)
  let condition := fun graph : UnrestrictedFixedDAGSinkFamily vertices permutation 1 =>
    selectionSize vertices.elements (Source graph.val.val.val) = sources
  let exact := subtypeListing population condition
  let labels : LabelIso (UnrestrictedFixedDAGSourceSinkFamily vertices permutation sources 1)
      {graph : UnrestrictedFixedDAGSinkFamily vertices permutation 1 // condition graph} :=
    ⟨fun graph => ⟨⟨graph.val,graph.property.2⟩,graph.property.1⟩,
      fun graph => ⟨graph.val.val,graph.property,graph.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  have count := cardinality_bijection ⟨unrestrictedFixedDAGSourceSinkListing vertices permutation sources 1⟩
    ⟨exact⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have indicator := finite_listing_indicator_count_integer population condition
  have flags (graph : UnrestrictedFixedDAGSinkFamily vertices permutation 1) :
      (if condition graph then 1 else 0 : Int) =
      (if cycleSourcePhysicalSize vertices permutation (hit graph) = sources then 1 else 0) := by
    rw [cycle_source_actual_ORBIT_support_IS_physical_SOURCE_count vertices permutation graph.val.val.val graph.val.property]
  have moved := congrArg List.sum (List.map_congr_left (fun graph (_ : graph ∈ population.elements) => flags graph))
  have inversion := cycle_source_population_ENTIRE_support_inversion population events hit
    (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0)
  refine (congrArg (fun n : Nat => (n : Int)) count).trans (indicator.symm.trans (moved.trans (inversion.trans ?_)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun n : Nat => cycleSourceSubsetMobius events.elements selected
    (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0) * (n : Int))
  let transport := cycleDAGOneSinkSourceEventLabels vertices permutation selected
  exact (cardinality_bijection _ ⟨cycleDAGSelectedSourceOneSinkListing vertices permutation
    (sourceOrbitSelectionPredicate permutation selected)⟩ transport.forward transport.backward
      transport.left_inverse transport.right_inverse).trans
        (cycle_source_sink_ENTIRE_selected_SOURCE_one_SINK_FACTOR_including_ALL_boundaries vertices permutation
          (sourceOrbitSelectionPredicate permutation selected))


/-- Exact complementary sieve for arbitrary finite actual populations. -/
theorem cycle_source_sink_population_ENTIRE_NO_event_sieve {G I : Type}
    (population : FiniteListing G) (events : FiniteListing I) (hit : G → I → Prop) :
    (finiteCardinality ⟨subtypeListing population (fun graph => ¬ SomeHit events.elements (hit graph))⟩ : Int) =
      ((predicateCandidates events.elements).map (fun selected => AlternatingSign (selectionSize events.elements selected) *
        (finiteCardinality ⟨selectedEventListing population events hit selected⟩ : Int))).sum := by
  have indicator := finite_listing_indicator_count_integer population (fun graph => ¬ SomeHit events.elements (hit graph))
  have flags (graph : G) : (if ¬ SomeHit events.elements (hit graph) then 1 else 0 : Int) =
      ContainedSieve events.elements (hit graph) := by
    rw [signed_contained_sieve events.nodup]
    by_cases some : SomeHit events.elements (hit graph) <;> simp [some]
  refine indicator.symm.trans ((congrArg List.sum (List.map_congr_left (fun graph _ => flags graph))).trans ?_)
  change (population.elements.map (fun graph => ((predicateCandidates events.elements).map (fun selected =>
    if SelectionHit events.elements (hit graph) selected then AlternatingSign (selectionSize events.elements selected) else 0)).sum)).sum = _
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have terms : (fun graph : G => if SelectionHit events.elements (hit graph) selected then
      AlternatingSign (selectionSize events.elements selected) else 0) =
      (fun graph => AlternatingSign (selectionSize events.elements selected) *
        (if SelectionHit events.elements (hit graph) selected then 1 else 0)) := by
    funext graph
    by_cases allowed : SelectionHit events.elements (hit graph) selected <;> simp [allowed]
  rw [terms,sum_map_mul_left_integer,finite_listing_indicator_count_integer]

/-- Empty rows form a real invariant subset, not independently postulated flags. -/
def cycleDAGEmptyCrossRows (left : LabelIso A A) (right : LabelIso B B)
    (cross : InvariantPredicate (left.product right)) : InvariantPredicate left :=
  ⟨fun a => ∀ b, ¬ cross.val (a,b), by
    intro a
    constructor
    · intro empty b edge
      apply empty (right.backward b)
      apply (cross.property (a,right.backward b)).mpr
      simpa only [LabelIso.product, right.right_inverse] using edge
    · intro empty b edge
      exact empty (right.forward b) ((cross.property (a,b)).mp edge)⟩

def cycleDAGEmptyCrossOrbitHit (left : LabelIso A A) (right : LabelIso B B)
    (cross : InvariantPredicate (left.product right)) : PermutationOrbit left → Prop :=
  (invariantPredicateOrbitLabels left).forward (cycleDAGEmptyCrossRows left right cross)

theorem cycle_source_sink_ENTIRE_nonempty_cross_rows_IFF_NO_actual_empty_ROW_orbit
    (first : FiniteListing A) (left : LabelIso A A) (right : LabelIso B B)
    (cross : InvariantPredicate (left.product right)) :
    (∀ a, ∃ b, cross.val (a,b)) ↔
      ¬ SomeHit (quotientListing first (permutationOrbitSetoid left)).elements (cycleDAGEmptyCrossOrbitHit left right cross) := by
  constructor
  · intro rows ⟨orbit,_,empty⟩
    induction orbit using Quotient.inductionOn with
    | h a =>
      obtain ⟨b,edge⟩ := rows a
      exact empty b edge
  · intro none a
    apply Classical.byContradiction
    intro missed
    apply none
    exact ⟨permutationOrbitOf left a,(quotientListing first (permutationOrbitSetoid left)).complete _,
      fun b edge => missed ⟨b,edge⟩⟩

/-- Both empty-row intersection maps preserve every unrestricted cross cell. -/
def cycleDAGEmptyRowsRestrictionLabels (left : LabelIso A A) (right : LabelIso B B)
    (selected : InvariantPredicate left) :
    LabelIso {cross : InvariantPredicate (left.product right) // ∀ a, selected.val a → ∀ b, ¬ cross.val (a,b)}
      (InvariantPredicate ((invariantSubsetPermutation left (complementInvariantPredicate left selected)).product right)) where
  forward cross := ⟨fun pair => cross.val.val (pair.fst.val,pair.snd),
    fun pair => cross.val.property (pair.fst.val,pair.snd)⟩
  backward cross := ⟨⟨fun pair => ∃ missed : ¬ selected.val pair.fst, cross.val (⟨pair.fst,missed⟩,pair.snd), by
    intro pair
    constructor
    · rintro ⟨missed,edge⟩
      have next : ¬ selected.val (left.forward pair.fst) := fun chosen => missed ((selected.property pair.fst).mpr chosen)
      exact ⟨next,(cross.property (⟨pair.fst,missed⟩,pair.snd)).mp edge⟩
    · rintro ⟨missed,edge⟩
      have before : ¬ selected.val pair.fst := fun chosen => missed ((selected.property pair.fst).mp chosen)
      exact ⟨before,(cross.property (⟨pair.fst,before⟩,pair.snd)).mpr edge⟩⟩,
    fun a chosen b ⟨missed,_⟩ => missed chosen⟩
  left_inverse cross := by
    apply Subtype.ext
    apply Subtype.ext
    funext pair
    apply propext
    constructor
    · rintro ⟨_,edge⟩
      exact edge
    · intro edge
      exact ⟨fun chosen => cross.property pair.fst chosen pair.snd edge,edge⟩
  right_inverse cross := by
    apply Subtype.ext
    funext pair
    apply propext
    exact ⟨fun ⟨_,edge⟩ => edge,fun edge => ⟨pair.fst.property,edge⟩⟩

noncomputable def cycleDAGEmptyOrbitRowsRestrictionLabels (first : FiniteListing A) (left : LabelIso A A) (right : LabelIso B B)
    (chosen : PermutationOrbit left → Prop) :
    LabelIso {cross : InvariantPredicate (left.product right) //
      SelectionHit (quotientListing first (permutationOrbitSetoid left)).elements
        (cycleDAGEmptyCrossOrbitHit left right cross) chosen}
      (InvariantPredicate ((invariantSubsetPermutation left
        (complementInvariantPredicate left (sourceOrbitSelectionPredicate left chosen))).product right)) := by
  let selected := sourceOrbitSelectionPredicate left chosen
  let flatten : LabelIso {cross : InvariantPredicate (left.product right) //
      SelectionHit (quotientListing first (permutationOrbitSetoid left)).elements
        (cycleDAGEmptyCrossOrbitHit left right cross) chosen}
      {cross : InvariantPredicate (left.product right) // ∀ a, selected.val a → ∀ b, ¬ cross.val (a,b)} :=
    ⟨fun cross => ⟨cross.val,fun a member => cross.property (permutationOrbitOf left a)
      ((quotientListing first (permutationOrbitSetoid left)).complete _) member⟩,
      fun cross => ⟨cross.val,by
        intro orbit _ member
        induction orbit using Quotient.inductionOn with
        | h a => exact cross.property a member⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact flatten.trans (cycleDAGEmptyRowsRestrictionLabels left right selected)

/-- All empty-row intersections have the complete derived gcd arc kernel. -/
theorem cycle_source_sink_ENTIRE_empty_ROW_orbit_intersection_IS_full_arc_kernel
    (first : FiniteListing A) (second : FiniteListing B) (left : LabelIso A A) (right : LabelIso B B)
    (chosen : PermutationOrbit left → Prop) :
    finiteCardinality ⟨selectedEventListing
      (invariantPredicateListing (productListing first second) (left.product right))
      (quotientListing first (permutationOrbitSetoid left)) (cycleDAGEmptyCrossOrbitHit left right) chosen⟩ =
      2 ^ OrbitInventoryEdgeKernel
        (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a))).elements.length second.elements.length
        (PermutationOrbitInventory (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a)))
          (invariantSubsetPermutation left (complementInvariantPredicate left (sourceOrbitSelectionPredicate left chosen))))
        (PermutationOrbitInventory second right) := by
  let remaining := subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a))
  let next := invariantSubsetPermutation left (complementInvariantPredicate left (sourceOrbitSelectionPredicate left chosen))
  let labels := cycleDAGEmptyOrbitRowsRestrictionLabels first left right chosen
  exact (cardinality_bijection _ ⟨invariantPredicateListing (productListing remaining second) (next.product right)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (finite_invariant_cross_edge_inventory_kernel remaining second next right remaining.elements.length second.elements.length
        (finite_permutation_orbit_length_bounded remaining next) (finite_permutation_orbit_length_bounded second right))

/-- Complete nonempty-row count over arbitrary actual independent permutations.
Every term is an unrestricted complement cross-edge count, before conversion. -/
theorem cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_rows_signed_full_inventory_count
    (first : FiniteListing A) (second : FiniteListing B) (left : LabelIso A A) (right : LabelIso B B) :
    (CycleDAGNonemptyCrossNumber first second left right : Int) =
      ((predicateCandidates (quotientListing first (permutationOrbitSetoid left)).elements).map (fun chosen =>
        AlternatingSign (selectionSize (quotientListing first (permutationOrbitSetoid left)).elements chosen) *
        ((2 ^ OrbitInventoryEdgeKernel
          (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a))).elements.length second.elements.length
          (PermutationOrbitInventory (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a)))
            (invariantSubsetPermutation left (complementInvariantPredicate left (sourceOrbitSelectionPredicate left chosen))))
          (PermutationOrbitInventory second right) : Nat) : Int))).sum := by
  let population := invariantPredicateListing (productListing first second) (left.product right)
  let events := quotientListing first (permutationOrbitSetoid left)
  let labels : LabelIso (CycleDAGNonemptyCross left right)
      {cross : InvariantPredicate (left.product right) // ¬ SomeHit events.elements (cycleDAGEmptyCrossOrbitHit left right cross)} :=
    ⟨fun cross => ⟨cross.val,(cycle_source_sink_ENTIRE_nonempty_cross_rows_IFF_NO_actual_empty_ROW_orbit first left right cross.val).mp cross.property⟩,
      fun cross => ⟨cross.val,(cycle_source_sink_ENTIRE_nonempty_cross_rows_IFF_NO_actual_empty_ROW_orbit first left right cross.val).mpr cross.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have count := cardinality_bijection ⟨cycleDAGNonemptyCrossListing first second left right⟩
    ⟨subtypeListing population (fun cross => ¬ SomeHit events.elements (cycleDAGEmptyCrossOrbitHit left right cross))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine (congrArg (fun n : Nat => (n : Int)) count).trans
    ((cycle_source_sink_population_ENTIRE_NO_event_sieve population events (cycleDAGEmptyCrossOrbitHit left right)).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  exact congrArg (fun n : Nat => AlternatingSign (selectionSize events.elements chosen) * (n : Int))
    (cycle_source_sink_ENTIRE_empty_ROW_orbit_intersection_IS_full_arc_kernel first second left right chosen)


def cycleDAGNonemptyCrossProfileTerm (target removed retained : NumericCycleProfile) : Int :=
  AlternatingSign (numericCycleProfileCycleCount removed) *
    (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight retained) (numericCycleProfileWeight target)
      retained.multiplicity target.multiplicity : Nat)

theorem cycle_source_sink_NONEMPTY_cross_PROFILE_term_inventory_invariant
    (target firstRemoved secondRemoved firstRetained secondRetained : NumericCycleProfile)
    (sameRemoved : firstRemoved.multiplicity = secondRemoved.multiplicity)
    (sameRetained : firstRetained.multiplicity = secondRetained.multiplicity) :
    cycleDAGNonemptyCrossProfileTerm target firstRemoved firstRetained =
      cycleDAGNonemptyCrossProfileTerm target secondRemoved secondRetained := by
  unfold cycleDAGNonemptyCrossProfileTerm
  rw [numeric_cycle_profile_cycle_count_invariant firstRemoved secondRemoved sameRemoved,
    numeric_cycle_profile_weight_invariant firstRetained secondRetained sameRetained,sameRetained]

def cycleDAGNonemptyCrossNative (source target : NumericCycleProfile) : Int :=
  ((numericCycleVectorArithmeticListing source).elements.map (fun chosen =>
    numericCycleSelectionBinomial source chosen * cycleDAGNonemptyCrossProfileTerm target
      (numericCycleSelectedProfile source chosen) (numericCycleRemainderProfile source chosen))).sum

theorem cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_numeric_MODEL
    (first : FiniteListing A) (second : FiniteListing B) (left : LabelIso A A) (right : LabelIso B B)
    (source target : NumericCycleProfile)
    (sourceInventory : PermutationOrbitInventory first left = source.multiplicity)
    (targetInventory : PermutationOrbitInventory second right = target.multiplicity) :
    cycleDAGNonemptyCrossNative source target = (CycleDAGNonemptyCrossNumber first second left right : Int) := by
  let value := cycleDAGNonemptyCrossProfileTerm target
  have invariant := cycle_source_sink_NONEMPTY_cross_PROFILE_term_inventory_invariant target
  let orbitLabels := invariantPredicateOrbitLabels left
  let orbits := quotientListing first (permutationOrbitSetoid left)
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  let original := fun chosen : PermutationOrbit left → Prop =>
    AlternatingSign (selectionSize orbits.elements chosen) *
      ((2 ^ OrbitInventoryEdgeKernel
        (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a))).elements.length second.elements.length
        (PermutationOrbitInventory (subtypeListing first (fun a => ¬ chosen (permutationOrbitOf left a)))
          (invariantSubsetPermutation left (complementInvariantPredicate left (sourceOrbitSelectionPredicate left chosen))))
        (PermutationOrbitInventory second right) : Nat) : Int)
  have targetWeight : numericCycleProfileWeight target = second.elements.length := by
    have same := (actual_permutation_numeric_profile_inventory second right).trans targetInventory
    exact (numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile second right) target same).symm.trans
      (actual_permutation_numeric_profile_weight second right)
  have actual (selected : InvariantPredicate left) :
      original (orbitLabels.forward selected) =
      value (actualMarkedNumericProfile first left selected) (actualUnmarkedNumericProfile first left selected) := by
    dsimp only [original,value]
    rw [cycle_source_selected_ORBIT_size_profile first left selected]
    have recovered : sourceOrbitSelectionPredicate left (orbitLabels.forward selected) = selected := orbitLabels.left_inverse selected
    change _ * ((2 ^ OrbitInventoryEdgeKernel
      (subtypeListing first (fun a => ¬ (sourceOrbitSelectionPredicate left (orbitLabels.forward selected)).val a)).elements.length
      second.elements.length
      (PermutationOrbitInventory (subtypeListing first (fun a => ¬ (sourceOrbitSelectionPredicate left (orbitLabels.forward selected)).val a))
        (invariantSubsetPermutation left (complementInvariantPredicate left (sourceOrbitSelectionPredicate left (orbitLabels.forward selected)))))
      (PermutationOrbitInventory second right) : Nat) : Int) = _
    rw [recovered]
    unfold cycleDAGNonemptyCrossProfileTerm actualUnmarkedNumericProfile
    erw [actual_permutation_numeric_profile_weight,actual_permutation_numeric_profile_inventory,targetWeight,targetInventory]
  have moved := weighted_sum_relabel_integer (invariantPredicateListing first left)
    (predicateListing orbits.elements orbits.complete) orbitLabels
    (fun chosen => value (actualMarkedNumericProfile first left chosen) (actualUnmarkedNumericProfile first left chosen))
    original (fun chosen => (actual chosen).symm)
  rw [elements] at moved
  let canonical := numericCycleProfileVertexListing source
  let phi := numericCycleProfilePermutation source
  let labels := numericCycleProfileSourceLabels first left source sourceInventory
  let commutes := numeric_cycle_profile_source_labels_commutes first left source sourceInventory
  let marks := invariantPredicateRelabelLabels labels left phi commutes
  have relabeled := weighted_sum_relabel_integer (invariantPredicateListing first left)
    (invariantPredicateListing canonical phi) marks
    (fun chosen => value (actualMarkedNumericProfile first left chosen) (actualUnmarkedNumericProfile first left chosen))
    (fun chosen => value (actualMarkedNumericProfile canonical phi chosen) (actualUnmarkedNumericProfile canonical phi chosen))
    (by
      intro chosen
      have compatible : ∀ v, chosen.val v ↔ (marks.forward chosen).val (labels.forward v) := by
        intro v
        change chosen.val v ↔ chosen.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel first canonical labels left phi commutes chosen (marks.forward chosen) compatible)
        (actual_unmarked_numeric_profile_relabel first canonical labels left phi commutes chosen (marks.forward chosen) compatible))
  exact ((relabeled.trans (numeric_invariant_profile_vector_sum source value invariant)).symm.trans moved).trans
    (cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_rows_signed_full_inventory_count first second left right).symm


def cycleDAGOneSinkProfileFactor (selected remainder : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then
    if numericCycleProfileWeight selected = 1 then 1 else 0
  else unrestrictedDAGSourceFixedNative remainder 1 * cycleDAGNonemptyCrossNative selected remainder

theorem cycle_source_sink_ENTIRE_actual_one_SINK_source_FACTOR_IS_native
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    (cycleDAGOneSinkSelectedSourceFactor vertices permutation selected : Int) =
      cycleDAGOneSinkProfileFactor (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) := by
  let first := subtypeListing vertices selected.val
  let second := subtypeListing vertices (fun v => ¬ selected.val v)
  let left := invariantSubsetPermutation permutation selected
  let right := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  have total : vertices.elements.length = first.elements.length + second.elements.length := by
    let split := predicateLabelIso selected.val
    have count := bijection_listing_length vertices (sumListing first second) split.forward split.backward split.left_inverse split.right_inverse
    simpa only [sumListing,List.length_append,List.length_map] using count
  have core := cycle_source_DAG_ENTIRE_fixed_source_NATIVE_at_ANY_actual_permutation second right
    (actualPermutationNumericProfile second right) (actual_permutation_numeric_profile_inventory second right) 1
  have cross := cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_numeric_MODEL first second left right
    (actualPermutationNumericProfile first left) (actualPermutationNumericProfile second right)
    (actual_permutation_numeric_profile_inventory first left) (actual_permutation_numeric_profile_inventory second right)
  unfold cycleDAGOneSinkSelectedSourceFactor cycleDAGOneSinkProfileFactor actualMarkedNumericProfile actualUnmarkedNumericProfile
  erw [actual_permutation_numeric_profile_weight,actual_permutation_numeric_profile_weight,core,cross]
  change (↑(if second.elements.length = 0 then if vertices.elements.length = 1 then 1 else 0
    else UnrestrictedFixedDAGSourceNumber second right 1 * CycleDAGNonemptyCrossNumber first second left right) : Int) =
    if second.elements.length = 0 then if first.elements.length = 1 then 1 else 0
    else (UnrestrictedFixedDAGSourceNumber second right 1 : Int) * (CycleDAGNonemptyCrossNumber first second left right : Int)
  by_cases empty : second.elements.length = 0
  · have size : vertices.elements.length = first.elements.length := by omega
    by_cases one : first.elements.length = 1 <;> simp [empty,size,one]
  · simp [empty]

def cycleDAGSourceOneSinkProfileTerm (sources : Nat) (selected remainder : NumericCycleProfile) : Int :=
  cycleDAGSourceMobiusNative selected sources * cycleDAGOneSinkProfileFactor selected remainder

/-- Whole original fixed-DAG joint count, now with genuine arithmetic terms. -/
theorem cycle_source_sink_ENTIRE_original_joint_one_SINK_source_COUNT_numeric_support_sum
    (vertices : FiniteListing V) (permutation : LabelIso V V) (sources : Nat) :
    (UnrestrictedFixedDAGSourceSinkNumber vertices permutation sources 1 : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        cycleDAGSourceOneSinkProfileTerm sources (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
  rw [cycle_source_sink_ENTIRE_original_joint_one_SINK_source_COUNT_support_inversion]
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let labels := invariantPredicateOrbitLabels permutation
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  have moved := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing orbits.elements orbits.complete) labels
    (fun selected => cycleDAGSourceOneSinkProfileTerm sources (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected))
    (fun selected => cycleSourceSubsetMobius orbits.elements selected
      (fun actual => if cycleSourcePhysicalSize vertices permutation actual = sources then 1 else 0) *
      (cycleDAGOneSinkSelectedSourceFactor vertices permutation (sourceOrbitSelectionPredicate permutation selected) : Int))
    (by
      intro selected
      have recovered : sourceOrbitSelectionPredicate permutation (labels.forward selected) = selected := labels.left_inverse selected
      rw [recovered,cycle_source_ENTIRE_physical_ORBIT_mobius_IS_native_selected_profile vertices permutation selected sources,
        cycle_source_sink_ENTIRE_actual_one_SINK_source_FACTOR_IS_native]
      rfl)
  rw [elements] at moved
  exact moved.symm

/-- The numeric nonempty-row factor depends only on both complete inventories. -/
theorem cycle_source_sink_NONEMPTY_cross_native_profile_inventory_invariant
    (firstSource secondSource firstTarget secondTarget : NumericCycleProfile)
    (sameSource : firstSource.multiplicity = secondSource.multiplicity)
    (sameTarget : firstTarget.multiplicity = secondTarget.multiplicity) :
    cycleDAGNonemptyCrossNative firstSource firstTarget = cycleDAGNonemptyCrossNative secondSource secondTarget := by
  let firstVertices := numericCycleProfileVertexListing firstSource
  let firstPermutation := numericCycleProfilePermutation firstSource
  let secondVertices := numericCycleProfileVertexListing firstTarget
  let secondPermutation := numericCycleProfilePermutation firstTarget
  have first := cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_numeric_MODEL firstVertices secondVertices firstPermutation secondPermutation
    firstSource firstTarget (numeric_cycle_profile_permutation_inventory firstSource) (numeric_cycle_profile_permutation_inventory firstTarget)
  have second := cycle_source_sink_ENTIRE_independent_NONEMPTY_cross_numeric_MODEL firstVertices secondVertices firstPermutation secondPermutation
    secondSource secondTarget ((numeric_cycle_profile_permutation_inventory firstSource).trans sameSource)
    ((numeric_cycle_profile_permutation_inventory firstTarget).trans sameTarget)
  exact first.trans second.symm

theorem cycle_source_sink_SOURCE_one_SINK_PROFILE_term_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (sources : Nat) :
    cycleDAGSourceOneSinkProfileTerm sources firstSelected firstRemainder =
      cycleDAGSourceOneSinkProfileTerm sources secondSelected secondRemainder := by
  unfold cycleDAGSourceOneSinkProfileTerm cycleDAGOneSinkProfileFactor
  rw [cycle_source_MOBIUS_native_profile_inventory_invariant firstSelected secondSelected sameSelected sources,
    numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder,
    cycle_source_sink_NONEMPTY_cross_native_profile_inventory_invariant firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder]
  have source := cycle_source_DAG_ENTIRE_fixed_source_count_complete_inventory
    (numericCycleProfileVertexListing firstRemainder) (numericCycleProfilePermutation firstRemainder) secondRemainder
    ((numeric_cycle_profile_permutation_inventory firstRemainder).trans sameRemainder) 1
  have first := cycle_source_DAG_ENTIRE_fixed_source_native_exact firstRemainder 1
  have second := cycle_source_DAG_ENTIRE_fixed_source_native_exact secondRemainder 1
  have equal : unrestrictedDAGSourceFixedNative firstRemainder 1 = unrestrictedDAGSourceFixedNative secondRemainder 1 :=
    first.trans ((congrArg (fun n : Nat => (n : Int)) source).trans second.symm)
  rw [equal]

def unrestrictedDAGSourceOneSinkFixedNative (profile : NumericCycleProfile) (sources : Nat) : Int :=
  ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      cycleDAGSourceOneSinkProfileTerm sources (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected))).sum

/-- ENTIRE actual joint fixed-DAG source/one-sink count at EVERY numeric profile.
The arithmetic kernel has no graph scan, fuel or assumed source grammar. -/
theorem cycle_source_sink_ENTIRE_fixed_source_one_SINK_native_exact
    (profile : NumericCycleProfile) (sources : Nat) :
    unrestrictedDAGSourceOneSinkFixedNative profile sources =
      (UnrestrictedFixedDAGSourceSinkNumber (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) sources 1 : Int) := by
  rw [cycle_source_sink_ENTIRE_original_joint_one_SINK_source_COUNT_numeric_support_sum]
  exact (numeric_invariant_profile_vector_sum profile (cycleDAGSourceOneSinkProfileTerm sources)
    (fun firstS secondS firstR secondR sameS sameR =>
      cycle_source_sink_SOURCE_one_SINK_PROFILE_term_inventory_invariant firstS secondS firstR secondR sameS sameR sources)).symm


def cycleDAGFixedSourceOneSinkTransportLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (wanted : Nat) :
    LabelIso (UnrestrictedFixedDAGSourceSinkFamily source first wanted 1)
      (UnrestrictedFixedDAGSourceSinkFamily target second wanted 1) where
  forward graph := ⟨(unrestrictedDAGFixedTransportLabels labels first second commutes).forward graph.val,
    (transported_dag_source_count source target labels graph.val.val).symm.trans graph.property.1,
    (transported_dag_sink_count source target labels graph.val.val).symm.trans graph.property.2⟩
  backward graph := ⟨(unrestrictedDAGFixedTransportLabels labels first second commutes).backward graph.val,
    (transported_dag_source_count target source labels.symm graph.val.val).symm.trans graph.property.1,
    (transported_dag_sink_count target source labels.symm graph.val.val).symm.trans graph.property.2⟩
  left_inverse graph := Subtype.ext ((unrestrictedDAGFixedTransportLabels labels first second commutes).left_inverse graph.val)
  right_inverse graph := Subtype.ext ((unrestrictedDAGFixedTransportLabels labels first second commutes).right_inverse graph.val)

theorem cycle_source_sink_ENTIRE_fixed_source_one_SINK_NATIVE_at_ANY_actual_permutation
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (wanted : Nat) :
    unrestrictedDAGSourceOneSinkFixedNative profile wanted = (UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1 : Int) := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile inventory
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile inventory
  let iso := cycleDAGFixedSourceOneSinkTransportLabels vertices (numericCycleProfileVertexListing profile) labels
    permutation (numericCycleProfilePermutation profile) commutes wanted
  have count := cardinality_bijection ⟨unrestrictedFixedDAGSourceSinkListing vertices permutation wanted 1⟩
    ⟨unrestrictedFixedDAGSourceSinkListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) wanted 1⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact (cycle_source_sink_ENTIRE_fixed_source_one_SINK_native_exact profile wanted).trans
    (congrArg (fun n : Nat => (n : Int)) count).symm

def DAGWithExactSourcesOneSink (vertices : FiniteListing V) (wanted : Nat) (E : V → V → Prop) : Prop :=
  Acyclic E ∧ selectionSize vertices.elements (Source E) = wanted ∧ selectionSize vertices.elements (Sink E) = 1

noncomputable def dagWithExactSourcesOneSinkListing (vertices : FiniteListing V) (wanted : Nat) :
    FiniteListing {E // DAGWithExactSourcesOneSink vertices wanted E} :=
  rootedGraphFamilyListing vertices (DAGWithExactSourcesOneSink vertices wanted)

def dagWithExactSourcesOneSinkAction (vertices : FiniteListing V) (wanted : Nat) :
    FiniteGroupAction (LabelIso V V) {E // DAGWithExactSourcesOneSink vertices wanted E} where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act labels graph := ⟨transportedRelation labels graph.val,
    graph_iso_acyclic (transportedRelationIso labels graph.val) graph.property.1,
    (transported_dag_source_count vertices vertices labels ⟨graph.val, graph.property.1⟩).symm.trans graph.property.2.1,
    (transported_dag_sink_count vertices vertices labels ⟨graph.val, graph.property.1⟩).symm.trans graph.property.2.2⟩
  one_act _ := Subtype.ext rfl
  multiply_act _ _ _ := Subtype.ext rfl

theorem cycle_source_sink_DAG_exact_sources_ACTION_fixed_iff (vertices : FiniteListing V) (wanted : Nat)
    (permutation : LabelIso V V) (graph : {E // DAGWithExactSourcesOneSink vertices wanted E}) :
    (dagWithExactSourcesOneSinkAction vertices wanted).act permutation graph = graph ↔ PermutationInvariant permutation graph.val := by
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

noncomputable def dagExactSourceOneSinkOrbitCount (vertices : FiniteListing V) (wanted : Nat) : Nat :=
  (groupActionOrbitListing (dagWithExactSourcesOneSinkAction vertices wanted) (dagWithExactSourcesOneSinkListing vertices wanted)).elements.length

noncomputable def dagExactSourceOneSinkBurnsideNumerator (vertices : FiniteListing V) (wanted : Nat) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation => UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1)).sum

theorem cycle_source_sink_DAG_ENTIRE_exact_source_Burnside_numerator (vertices : FiniteListing V) (wanted : Nat) :
    dagExactSourceOneSinkBurnsideNumerator vertices wanted = dagExactSourceOneSinkOrbitCount vertices wanted * Factorial vertices.elements.length := by
  have fixed (permutation : LabelIso V V) :
      (groupActionFixedPointListing (dagWithExactSourcesOneSinkAction vertices wanted) (dagWithExactSourcesOneSinkListing vertices wanted) permutation).elements.length =
        UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1 := by
    rw [UnrestrictedFixedDAGSourceSinkNumber, cardinality_from_listing _ (unrestrictedFixedDAGSourceSinkListing vertices permutation wanted 1)]
    exact bijection_listing_length _ _
      (fun graph => ⟨⟨⟨graph.val.val, graph.val.property.1⟩,
        (cycle_source_sink_DAG_exact_sources_ACTION_fixed_iff vertices wanted permutation graph.val).mp graph.property⟩, graph.val.property.2⟩)
      (fun graph => ⟨⟨graph.val.val.val, graph.val.val.property, graph.property⟩,
        (cycle_source_sink_DAG_exact_sources_ACTION_fixed_iff vertices wanted permutation _).mpr graph.val.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  have counted := finite_group_burnside_sum (dagWithExactSourcesOneSinkAction vertices wanted) (labelIsoListing vertices)
    (dagWithExactSourcesOneSinkListing vertices wanted)
  rw [label_iso_listing_factorial] at counted
  exact (congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => fixed permutation))).symm.trans counted

def dagExactSourceOneSinkCINativeCell (profile : NumericCycleProfile) (wanted : Nat) : Int :=
  (arithmeticCycleClassWeight profile : Int) * unrestrictedDAGSourceOneSinkFixedNative profile wanted

theorem cycle_source_sink_DAG_ENTIRE_exact_source_permutation_CLASS_sum (vertices : FiniteListing V)
    (output : CyclePartition vertices.elements.length) (wanted : Nat) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      if PermutationOrbitInventory vertices permutation = output.val then
        (UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1 : Int) else 0)).sum =
      dagExactSourceOneSinkCINativeCell (cyclePartitionNumericProfile vertices.elements.length output) wanted := by
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => (UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1 : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => (cycle_source_sink_ENTIRE_fixed_source_one_SINK_NATIVE_at_ANY_actual_permutation
      vertices permutation.val profile permutation.property wanted).symm))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count, dagExactSourceOneSinkCINativeCell, Int.mul_comm]

theorem cycle_source_sink_DAG_ENTIRE_exact_source_NATIVE_class_sum_IS_Burnside_numerator
    (vertices : FiniteListing V) (wanted : Nat) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => dagExactSourceOneSinkCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition) wanted)).sum =
      (dagExactSourceOneSinkBurnsideNumerator vertices wanted : Int) := by
  let weight := fun permutation : LabelIso V V => (UnrestrictedFixedDAGSourceSinkNumber vertices permutation wanted 1 : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows (partition : CyclePartition vertices.elements.length) :
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      dagExactSourceOneSinkCINativeCell (cyclePartitionNumericProfile vertices.elements.length partition) wanted := by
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
    exact cycle_source_sink_DAG_ENTIRE_exact_source_permutation_CLASS_sum vertices partition wanted
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

abbrev UnlabeledDAGExactSourceOneSinkFamily (n wanted : Nat) :=
  Quotient (graphFamilyPlainSetoid (DAGWithExactSourcesOneSink (finListing n) wanted))

noncomputable def unlabeledDAGExactSourceOneSinkListing (n wanted : Nat) : FiniteListing (UnlabeledDAGExactSourceOneSinkFamily n wanted) :=
  graphFamilyPlainOrbitListing (finListing n) (DAGWithExactSourcesOneSink (finListing n) wanted)

noncomputable def UnlabeledDAGExactSourceOneSinkNumber (n wanted : Nat) : Nat := finiteCardinality ⟨unlabeledDAGExactSourceOneSinkListing n wanted⟩

def unlabeledDAGExactSourceOneSinkRawNative (n wanted : Nat) : Int :=
  ((oeisArithmeticCyclePartitionListing n).elements.map
    (fun partition => dagExactSourceOneSinkCINativeCell (cyclePartitionNumericProfile n partition) wanted)).sum

def unlabeledDAGExactSourceOneSinkNative (n wanted : Nat) : Nat := (unlabeledDAGExactSourceOneSinkRawNative n wanted).toNat / Factorial n

theorem cycle_source_sink_DAG_ENTIRE_plain_exact_source_family_IS_actual_action_orbits (n wanted : Nat) :
    UnlabeledDAGExactSourceOneSinkNumber n wanted = dagExactSourceOneSinkOrbitCount (finListing n) wanted := by
  rw [UnlabeledDAGExactSourceOneSinkNumber, cardinality_from_listing _ (unlabeledDAGExactSourceOneSinkListing n wanted)]
  let labels := optionalPlainGraphActionOrbitLabels (DAGWithExactSourcesOneSink (finListing n) wanted)
    (dagWithExactSourcesOneSinkAction (finListing n) wanted) (fun _ _ => rfl)
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem cycle_source_sink_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial (n wanted : Nat) :
    unlabeledDAGExactSourceOneSinkRawNative n wanted = (UnlabeledDAGExactSourceOneSinkNumber n wanted * Factorial n : Nat) := by
  have counted := cycle_source_sink_DAG_ENTIRE_exact_source_NATIVE_class_sum_IS_Burnside_numerator (finListing n) wanted
  rw [fin_listing_length] at counted
  change unlabeledDAGExactSourceOneSinkRawNative n wanted = _ at counted
  rw [cycle_source_sink_DAG_ENTIRE_exact_source_Burnside_numerator, fin_listing_length,
    ← cycle_source_sink_DAG_ENTIRE_plain_exact_source_family_IS_actual_action_orbits] at counted
  exact counted

theorem cycle_source_sink_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family (n wanted : Nat) :
    unlabeledDAGExactSourceOneSinkNative n wanted = UnlabeledDAGExactSourceOneSinkNumber n wanted := by
  rw [unlabeledDAGExactSourceOneSinkNative, cycle_source_sink_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial,
    Int.toNat_natCast, Nat.mul_div_cancel _ (factorial_positive n)]

theorem cycle_source_sink_DAG_ENTIRE_RAW_NATIVE_nonnegative_DIVISIBLE_before_conversion (n wanted : Nat) :
    0 ≤ unlabeledDAGExactSourceOneSinkRawNative n wanted ∧ Factorial n ∣ (unlabeledDAGExactSourceOneSinkRawNative n wanted).toNat := by
  rw [cycle_source_sink_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial, Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _, ⟨UnlabeledDAGExactSourceOneSinkNumber n wanted, Nat.mul_comm _ _⟩⟩



def DAGWithGlobalSourceSink (E : V → V → Prop) : Prop :=
  Acyclic E ∧ (∃ root, Source E root ∧ Flow E root) ∧ (∃ tail, Sink E tail ∧ ∀ v, Reach E v tail)

theorem cycle_source_sink_ENTIRE_unique_LOCAL_endpoints_IFF_GLOBAL_reach_all_endpoints
    (vertices : FiniteListing V) : DAGWithExactSourcesOneSink vertices 1 = @DAGWithGlobalSourceSink V := by
  funext E
  apply propext
  constructor
  · rintro ⟨acyclic,source,sink⟩
    obtain ⟨tail,noOutgoing,paths⟩ :=
      (cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices (fun a b => E b a) (acyclic_reverse acyclic)).mp sink
    exact ⟨acyclic,(cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices E acyclic).mp source,
      tail,noOutgoing,fun v => reach_reverse (paths v)⟩
  · rintro ⟨acyclic,source,tail,noOutgoing,paths⟩
    exact ⟨acyclic,(cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices E acyclic).mpr source,
      (cycle_source_DAG_exactly_ONE_source_IFF_unique_GLOBAL_source vertices (fun a b => E b a) (acyclic_reverse acyclic)).mpr
        ⟨tail,noOutgoing,fun v => reach_reverse (paths v)⟩⟩

theorem cycle_source_sink_ENTIRE_ALL_plain_isomorphisms_CARRY_BOTH_structurally_unique_endpoints
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (root tail : V) (nextRoot nextTail : W)
    (source : Source E root) (sink : Sink E tail)
    (fromRoot : Flow F nextRoot) (toTail : ∀ v, Reach F v nextTail) :
    iso.forward root = nextRoot ∧ iso.forward tail = nextTail := by
  refine ⟨cycle_source_DAG_ALL_plain_isomorphisms_CARRY_structurally_unique_GLOBAL_source iso root nextRoot source fromRoot,?_⟩
  have reversed : Source (fun a b => F b a) (iso.forward tail) := (iso_sink_iff iso tail).mp sink
  have path : Reach (fun a b => F b a) nextTail (iso.forward tail) := reach_reverse (toTail (iso.forward tail))
  exact (source_reach_only reversed path).symm

abbrev A345258Family (n : Nat) := UnlabeledDAGExactSourceOneSinkFamily n 1

noncomputable def A345258EntryNumber (n : Nat) : Nat := UnlabeledDAGExactSourceOneSinkNumber n 1

def A345258RawNative (n : Nat) : Int := unlabeledDAGExactSourceOneSinkRawNative n 1

def A345258Native (n : Nat) : Nat := unlabeledDAGExactSourceOneSinkNative n 1

theorem a345258_ENTIRE_native_exact_plain_unrooted_source_sink_DAG_quotient (n : Nat) :
    A345258Native n = A345258EntryNumber n :=
  cycle_source_sink_DAG_ENTIRE_native_counts_plain_unrooted_exact_source_family n 1

theorem a345258_ENTIRE_RAW_native_IS_original_plain_count_TIMES_factorial_before_conversion (n : Nat) :
    A345258RawNative n = (A345258EntryNumber n * Factorial n : Nat) :=
  cycle_source_sink_DAG_ENTIRE_RAW_native_IS_exact_plain_count_TIMES_factorial n 1

theorem a345258_ENTIRE_RAW_native_nonnegative_and_EXACTLY_divisible (n : Nat) :
    0 ≤ A345258RawNative n ∧ Factorial n ∣ (A345258RawNative n).toNat :=
  cycle_source_sink_DAG_ENTIRE_RAW_NATIVE_nonnegative_DIVISIBLE_before_conversion n 1

abbrev A345258NativeCache := List (Nat × Nat)

noncomputable def A345258NativeCacheModels (cache : A345258NativeCache) : Prop :=
  ∀ n value, cache.lookup n = some value → value = A345258EntryNumber n

/-- A memo for this new arithmetic exporter, not a CPython or frozen _dag_ci port. -/
def a345258NativeQuery (n : Nat) (cache : A345258NativeCache) : Nat × A345258NativeCache :=
  match cache.lookup n with
  | some value => (value, cache)
  | none => let value := A345258Native n; (value, (n, value) :: cache)

theorem a345258_native_query_ENTIRE_count_and_cache_models
    (n : Nat) (cache : A345258NativeCache) (models : A345258NativeCacheModels cache) :
    (a345258NativeQuery n cache).fst = A345258EntryNumber n ∧
      A345258NativeCacheModels (a345258NativeQuery n cache).snd := by
  unfold a345258NativeQuery
  cases found : cache.lookup n with
  | some value => exact ⟨models n value found, models⟩
  | none =>
    refine ⟨a345258_ENTIRE_native_exact_plain_unrooted_source_sink_DAG_quotient n, ?_⟩
    intro query value hit
    by_cases same : query = n
    · subst query
      simp only [List.lookup_cons_self] at hit
      cases hit
      exact a345258_ENTIRE_native_exact_plain_unrooted_source_sink_DAG_quotient n
    · have different : (query == n) = false := by simp [same]
      have previous : cache.lookup query = some value := by simpa only [List.lookup_cons, different] using hit
      exact models query value previous

def a345258NativeHistory (requests : List Nat) : A345258NativeCache :=
  requests.foldl (fun cache n => (a345258NativeQuery n cache).snd) []

theorem a345258_EVERY_cold_native_history_DERIVES_exact_cache_models (requests : List Nat) :
    A345258NativeCacheModels (a345258NativeHistory requests) := by
  have all : ∀ items : List Nat, ∀ cache, A345258NativeCacheModels cache →
      A345258NativeCacheModels (items.foldl (fun cache n => (a345258NativeQuery n cache).snd) cache) := by
    intro items
    induction items with
    | nil => intro cache models; exact models
    | cons n rest ih =>
      intro cache models
      exact ih _ (a345258_native_query_ENTIRE_count_and_cache_models n cache models).2
  exact all requests [] (by intro n value impossible; simp at impossible)

theorem a345258_ENTIRE_native_after_EVERY_cold_cached_history (requests : List Nat) (n : Nat) :
    (a345258NativeQuery n (a345258NativeHistory requests)).fst = A345258EntryNumber n ∧
      A345258NativeCacheModels (a345258NativeQuery n (a345258NativeHistory requests)).snd :=
  a345258_native_query_ENTIRE_count_and_cache_models n _
    (a345258_EVERY_cold_native_history_DERIVES_exact_cache_models requests)

theorem a345258_actual_memo_HIT_skips_entire_native_recomputation
    (n value : Nat) (cache : A345258NativeCache) (hit : cache.lookup n = some value) :
    a345258NativeQuery n cache = (value, cache) := by
  simp [a345258NativeQuery, hit]


def A345258PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A345258Native 1 bound

theorem a345258_ENTIRE_published_positive_OFFSET_one_whole_native_TABLE (bound : Nat) :
    (A345258PositiveNativeTable bound).length = bound ∧
    ∀ n, 1 ≤ n → n ≤ bound → (A345258PositiveNativeTable bound).getD (n-1) 0 = A345258EntryNumber n := by
  have table := optional_DAG_ENTIRE_offset_native_table_length_and_getter A345258Native 1 bound
  refine ⟨by simpa [A345258PositiveNativeTable] using table.1, ?_⟩
  intro n positive within
  simpa only [A345258PositiveNativeTable, a345258_ENTIRE_native_exact_plain_unrooted_source_sink_DAG_quotient n] using table.2 n positive within

theorem a345258_native_table_BELOW_published_offset_IS_empty : A345258PositiveNativeTable 0 = [] := rfl

def optionalUnlabeledDAGSourceSinkAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A345258" then some (A345258PositiveNativeTable bound) else none

theorem a345258_LITERAL_ID_native_selector (bound : Nat) :
    optionalUnlabeledDAGSourceSinkAdapterSequence "A345258" bound = some (A345258PositiveNativeTable bound) := by
  simp [optionalUnlabeledDAGSourceSinkAdapterSequence]

theorem a345258_unknown_ID_fails_closed (entry : String) (bound : Nat) (unknown : entry ≠ "A345258") :
    optionalUnlabeledDAGSourceSinkAdapterSequence entry bound = none := by
  simp [optionalUnlabeledDAGSourceSinkAdapterSequence, unknown]



end ReducibleFlow.Formal

