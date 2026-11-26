module
public import OeisSourceStrongOrbitExports
public import OeisPointedExitOrbitExports
public import OeisLoopySourceSinkExports
public import OeisSourceSinkOrbitExports
public import NumericPointedCoReachNativeSum
public import OeisSourceSinkFixedNative
public import ActualSourceFixedInventoryFormula
public import ElectionRMTRestrictionNativeCells
public import TowerOriginalRawWholeSourceCaller
public import ElectionRMTCyclicOrientedGraphProductsPart01
import all ElectionRMTCyclicOrientedGraphProductsPart01

@[expose] public section

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRootedMarkedRSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionRMTRootedMarkedRPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionRMTRootedMarkedRNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericGlobalOriginalRCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩=
      electionRMTRootedMarkedRPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_R_count_IS_complete_physical_frame_SUM vertices permutation).trans
    (moved.trans grouped)

theorem election_ring_rooted_graft_ENTIRE_ALL_actual_R_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRMTRootedMarkedRPrivateHistogramSourceCount vertices permutation=
      electionRMTRootedMarkedRNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTNumericGlobalOriginalRCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTNumericGlobalOriginalRCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionRMTRootedMarkedRPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionRMTRootedMarkedRSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionRMTRootedMarkedRNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩=
      electionRMTRootedMarkedRNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_ring_rooted_graft_ENTIRE_ALL_actual_R_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRootedMarkedRBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRMTNumericGlobalOriginalRCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionRMTRootedMarkedRNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTRootedMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_ring_rooted_graft_ENTIRE_R_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericGlobalOriginalRCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionRMTRootedMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTNumericGlobalOriginalRCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionRMTRootedMarkedRBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_ring_rooted_graft_ENTIRE_WHOLE_BLOCK_R_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionRMTRootedMarkedRNormalizedSourceConvolution profile := by
  unfold electionRMTRootedMarkedRNumericSourceCount electionRMTRootedMarkedRNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_ring_rooted_graft_ENTIRE_R_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_ring_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_R_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_ring_rooted_graft_ENTIRE_WHOLE_BLOCK_R_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionRMTRootedMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_ring_rooted_graft_ENTIRE_original_R_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRootedMarkedRBaseCycleCoefficient first=electionRMTRootedMarkedRBaseCycleCoefficient second := by
  unfold electionRMTRootedMarkedRBaseCycleCoefficient
  rw [election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionRMTRootedMarkedRBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionRMTRootedMarkedRBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_ring_rooted_graft_ENTIRE_original_R_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionRMTRootedMarkedRBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionRMTRootedMarkedRBaseCycleCoefficient profile := by
  unfold electionRMTRootedMarkedRBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_ring_rooted_graft_ENTIRE_original_R_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionRMTRootedMarkedRBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionRMTRootedMarkedRBaseWordCoefficient word)))

theorem election_ring_rooted_graft_ENTIRE_actual_R_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionRMTRootedMarkedRBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionRMTRootedMarkedRBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionRMTRootedMarkedRBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_ring_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_R_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionRMTRootedMarkedRBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionRMTRootedMarkedRBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_ring_rooted_graft_ENTIRE_actual_R_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionRMTRootedMarkedRBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_ring_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_R_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedMarkedRBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_ring_rooted_graft_ENTIRE_original_R_BLOCK_word_coefficient]
  rfl

/-- GENUINE articulation substitution counts the ENTIRE original whole
all-valid graph with its actual support block and fixed internal R, on every
physical permutation. BOTH independent graft inverses justify this count. -/
theorem election_ring_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedMarkedRBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_ring_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_R_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_ring_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedMarkedRBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ := by
  rw [election_ring_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkCycleTableCanonical bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) := by
  have one:=election_CDE_promotion_ENTIRE_BOTH_literal_UNIT_unique_ordered_positive_bounded false bound
  rcases letter with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  all_goals simp only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false]
  · exact election_network_PA_compose_ENTIRE_BOTH_literal_BARE_SOURCE_dictionary_PROPERTIES false bound
  · apply election_AV_network_genuine_ENTIRE_source_ADD_canonical bound
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨10,by simp⟩ false bound
    · exact one
  · apply election_AV_network_genuine_ENTIRE_source_ADD_canonical bound
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨14,by simp⟩ false bound
    · exact one

theorem election_ring_rooted_trace_ENTIRE_actual_BARE_BODY_Adams_source_alphabet
    (bound bodyBound period : Nat) (positive : 0<period) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkCycleTableCanonical bound (electionRationalCycleAdams bound
      (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) period) := by
  have body:=election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet bodyBound letter
  exact ⟨election_rational_cycle_ENTIRE_Adams_unique bound _ body.1 period positive,
    election_rational_cycle_ENTIRE_Adams_ordered bound _ body.2.1 period,
    election_rational_cycle_ENTIRE_Adams_positive_keys bound _ body.2.2.1 period positive,
    election_rational_cycle_ENTIRE_clean_bounded bound _⟩

theorem election_ring_rooted_trace_ENTIRE_raw_vertex_monomial_actual_positive_period_alphabet
    (bound period : Nat) (positive : 0<period) (within : period≤bound) :
    ElectionAVNetworkCycleTableCanonical bound (electionRMTRingRawBoundaryMonomial period 1) := by
  have shape:=election_ring_boundary_X_ENTIRE_actual_boundary_monomial_unique_ordered period 1
  refine ⟨shape.1,shape.2,?_,?_⟩
  · intro entry member length present
    have same:=List.mem_singleton.mp member
    subst entry
    have lengthSame : length=period:=by simpa only [List.replicate_one,List.mem_singleton] using present
    exact lengthSame ▸ positive
  · intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    simpa only [List.replicate_one,List.sum_cons,List.sum_nil,Nat.add_zero] using within

theorem election_ring_rooted_trace_ENTIRE_independent_raw_BODY_promoted_fields_have_BOTH_source_alphabets
    (bound bodyBound period : Nat) (positive : 0<period) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkCycleDualCanonical bound (electionRMTRingRawBodySourcePromoted bound bodyBound period residual) := by
  have body (letter : ElectionRMTRingForwardLetter):=election_ring_rooted_trace_ENTIRE_actual_BARE_BODY_Adams_source_alphabet bound bodyBound period positive letter
  have empty:=election_AV_network_genuine_ENTIRE_empty_source_canonical bound
  unfold electionRMTRingRawBodySourcePromoted
  constructor
  · split
    · exact body _
    · split
      · exact body _
      · split
        · exact body _
        · exact empty
  · exact empty

theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_factors_have_BOTH_complete_alphabets
    (bound bodyBound period : Nat) (positive : 0<period) (within : period≤bound)
    (factors : ElectionAVSourceCycleDual×ElectionAVSourceCycleDual)
    (read : electionAVSourceBlockRingFactors bound 1 period (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBodySourcePromoted bound bodyBound 1) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some factors) :
    ElectionAVNetworkCycleDualCanonical bound factors.fst ∧ ElectionAVNetworkCycleDualCanonical bound factors.snd := by
  have ops:=election_AV_network_genuine_ENTIRE_actual_source_ops_preserve_complete_alphabet bound
  have fields (period : Nat) (positive : 0<period) (residual : ElectionOriginalElevenResidual):=
    election_ring_rooted_trace_ENTIRE_independent_raw_BODY_promoted_fields_have_BOTH_source_alphabets bound bodyBound period positive residual
  by_cases one : period=1
  · subst period
    have xd : ElectionAVNetworkCycleDualCanonical bound (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne):=
      ⟨election_ring_rooted_trace_ENTIRE_raw_vertex_monomial_actual_positive_period_alphabet bound 1 (by omega) (by omega),
        election_CDE_promotion_ENTIRE_BOTH_literal_UNIT_unique_ordered_positive_bounded false bound⟩
    have empty:=ops.mul _ _ ([],[]) ([],[]) xd (fields 1 (by omega) .c)
    have sum:=ops.add _ ([],[]) _ [([],[])] (fields 1 (by omega) .rap) (.cons (fields 1 (by omega) .e) .nil)
    have occupied:=ops.mul _ _ ([],[]) ([],[]) xd sum
    have same:=Option.some.inj read
    exact same ▸ And.intro empty occupied
  · have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bodyBound period
    simp only [ite_eq_left (And.intro positive within)] at reads
    rw [electionAVSourceBlockRingFactors,ite_eq_right one,Nat.one_mul,reads.1,reads.2] at read
    have same:=Option.some.inj read
    have x:=election_ring_rooted_trace_ENTIRE_raw_vertex_monomial_actual_positive_period_alphabet bound period positive within
    have empty:=election_AV_network_genuine_ENTIRE_source_MUL_canonical bound _ _ x (fields period positive .c).1
    have sum:=election_AV_network_genuine_ENTIRE_source_ADD_canonical bound
      [(electionRMTRingRawBodySourcePromoted bound bodyBound period .rap).fst,(electionRMTRingRawBodySourcePromoted bound bodyBound period .e).fst] (by
        intro table member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl
        · exact (fields period positive .rap).1
        · exact (fields period positive .e).1)
    have occupied:=election_AV_network_genuine_ENTIRE_source_MUL_canonical bound _ _ x sum
    have zero:=election_AV_network_genuine_ENTIRE_empty_source_canonical bound
    exact same ▸ And.intro (And.intro empty zero) (And.intro occupied zero)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_OUTER_preserves_BOTH_complete_source_alphabets
    (bound bodyBound : Nat) (initial : ElectionAVSourceCycleDual) (canonical : ElectionAVNetworkCycleDualCanonical bound initial) :
    ∀ steps,steps≤bound→∃ result,
      electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
        (electionRMTRingRawBodySourcePromoted bound bodyBound 1) (electionRMTRingRawVertexSourceStock bound)
        (electionRMTRingRawBodySourceStore bound bodyBound) steps initial=some result ∧
      ElectionAVNetworkCycleDualCanonical bound result := by
  have ops:=election_AV_network_genuine_ENTIRE_actual_source_ops_preserve_complete_alphabet bound
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨initial,rfl,canonical⟩
  | succ steps ih=>
    intro before
    obtain ⟨previous,done,previousCanonical⟩:=ih (by omega)
    obtain ⟨factors,read,_,_⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries
      bound bodyBound (steps+1) (Nat.zero_lt_succ _) before
    have factorsCanonical:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_factors_have_BOTH_complete_alphabets
      bound bodyBound (steps+1) (Nat.zero_lt_succ _) before factors read
    let transfer:=electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd
    have cells:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops
      factors.fst factors.snd factors.fst factors.snd factorsCanonical.1 factorsCanonical.2
    have resultCanonical:=(election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
      ops transfer transfer cells (steps+1) previous previous previousCanonical (electionAVBlockRingTop bound 1 (steps+1))).2
    refine ⟨_,?_,resultCanonical⟩
    rw [electionAVSourceBlockRingOuterRun,done,read]
    rfl

theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_has_BOTH_complete_source_alphabets
    (bound bodyBound : Nat) (positive : 0<bound) :
    ∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result ∧ ElectionAVNetworkCycleDualCanonical bound result := by
  have zero:=election_AV_network_genuine_ENTIRE_empty_source_canonical bound
  obtain ⟨result,done,canonical⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_OUTER_preserves_BOTH_complete_source_alphabets
    bound bodyBound ([],[]) ⟨zero,zero⟩ bound (Nat.le_refl _)
  have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bodyBound 1
  have fits : 0<1 ∧ 1≤bound:=by omega
  simp only [ite_eq_left fits] at reads
  refine ⟨result,?_,canonical⟩
  rw [electionAVSourceBlockRingCaller,reads.1,reads.2,Nat.div_one]
  exact done

theorem election_ring_rooted_trace_ENTIRE_independent_original_R_BASE_specification_has_complete_source_alphabet
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionRMTRootedMarkedRBaseSpecificationDictionary bound) := by
  change ElectionAVNetworkCycleTableCanonical bound (electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRCount)
  exact ⟨election_rmt_sparse_ENTIRE_native_component_unique _ _,election_rmt_sparse_ENTIRE_native_component_ordered _ _,
    election_rmt_sparse_ENTIRE_native_component_positive_keys _ _,election_rational_cycle_ENTIRE_clean_bounded _ _⟩

theorem election_ring_rooted_trace_ENTIRE_independent_original_R_BASE_specification_ALL_numeric_getters
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTRootedMarkedRBaseSpecificationDictionary bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then mkRat (electionRMTNumericGlobalOriginalRCount profile : Int)
        (numericCycleCentralizerFactor profile) else 0 := by
  exact election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionRMTNumericGlobalOriginalRCount
    election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant profile

theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ALL_numeric_getters
    (bound bodyBound : Nat) (positive : 0<bound) (productWithinBody : bound≤bodyBound)
    (result : ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet result.fst (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTNumericGlobalOriginalRCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  have size : vertices.elements.length≤bound:=by rw [numeric_cycle_profile_vertex_weight];exact within
  obtain ⟨actual,executed,_,count⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_getter_IS_FULL_normalized_original_GLOBAL_R_GRAPH_count
    vertices permutation bound bodyBound positive productWithinBody size
  have same : result=actual:=Option.some.inj (done.symm.trans executed)
  rw [←same] at count
  have inventory : (actualPermutationNumericProfile vertices permutation).multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at count
  have original:=election_rmt_original_R_ENTIRE_EVERY_numeric_profile_GLOBAL_original_GRAPH_R_count_IS_numeric_evaluator profile
  rw [original] at count
  exact count

/-- ENTIRE real raw source caller is the independently counted original R
specification at EVERY observation/WORD, including empty and default keys.
The alphabet is derived from actual operations, not assumed in a count model. -/
theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS
    (bound bodyBound : Nat) (positive : 0<bound) (productWithinBody : bound≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result ∧ ElectionAVNetworkCycleDualCanonical bound result ∧
      ElectionAVNetworkWordSame result.fst (electionRMTRootedMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨result,done,canonical⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_has_BOTH_complete_source_alphabets bound bodyBound positive
  have spec:=election_ring_rooted_trace_ENTIRE_independent_original_R_BASE_specification_has_complete_source_alphabet bound
  refine ⟨result,done,canonical,?_⟩
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ canonical.1.1 spec.1 canonical.1.2.1 spec.2.1
    canonical.1.2.2.1 spec.2.2.1 canonical.1.2.2.2 spec.2.2.2
  intro profile within
  rw [election_ring_rooted_trace_ENTIRE_independent_original_R_BASE_specification_ALL_numeric_getters,ite_eq_left within]
  exact election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ALL_numeric_getters bound bodyBound positive productWithinBody result done profile within

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Articulation substitution preserves the COMPLETE actual caller/source
identification before any profile coefficient or integer extraction. -/
theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ARTICULATION_COMPOSE_IS_original_R_SPECIFICATION_ALL_WORDS
    (bound bodyBound : Nat) (positive : 0<bound) (productWithinBody : bound≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result ∧
      ElectionAVNetworkWordSame (electionRationalCycleCompose bound result.fst (electionBlockTreeActualRootedArticulationSource bound))
        (electionRationalCycleCompose bound (electionRMTRootedMarkedRBaseSpecificationDictionary bound)
          (electionBlockTreeActualRootedArticulationSource bound)) := by
  obtain ⟨result,done,_,same⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS
    bound bodyBound positive productWithinBody
  refine ⟨result,done,?_⟩
  intro observe
  rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
  exact same _

/-- The REAL raw source CALLER followed by the REAL articulation COMPOSE
counts the ENTIRE original whole graph/actual block/internal-R stock.
Physical graph/graft inverses and the full source alphabet justify the join. -/
theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (positive : 0<vertices.elements.length)
    (bodyBound : Nat) (withinBody : vertices.elements.length≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller vertices.elements.length 1 (electionRMTRingRawVertexSourceStock vertices.elements.length)
      (electionRMTRingRawBodySourceStore vertices.elements.length bodyBound)=some result ∧
      electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length result.fst
        (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨result,done,same⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ARTICULATION_COMPOSE_IS_original_R_SPECIFICATION_ALL_WORDS
    vertices.elements.length bodyBound positive withinBody
  refine ⟨result,done,?_⟩
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have coeff:=same (fun candidate=>if candidate=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique _ _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique _ _ _)] at coeff
  exact coeff.trans (election_ring_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count vertices permutation)

theorem election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (positive : 0<vertices.elements.length)
    (bodyBound : Nat) (withinBody : vertices.elements.length≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller vertices.elements.length 1 (electionRMTRingRawVertexSourceStock vertices.elements.length)
      (electionRMTRingRawBodySourceStore vertices.elements.length bodyBound)=some result ∧
      (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length result.fst
        (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
          finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ := by
  obtain ⟨result,done,count⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count
    vertices permutation positive bodyBound withinBody
  refine ⟨result,done,?_⟩
  rw [count,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_trace_ENTIRE_actual_original_CDE_promoted_ordinary_SOURCE_IS_genuine_BARE_plus_UNIT_ARTICULATION_COMPOSE
    (classTag : ElectionOriginalCDEParallelTag) (bound : Nat) :
    ElectionAVNetworkWordSame (electionAVSourceOriginalCDEPromotedCycleDualCell classTag bound).fst
      (electionRationalCycleCompose bound
        (electionRationalCycleAdd bound [electionNetworkOriginalCDEBareSourceIndex classTag false bound,electionRationalCycleOne])
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let bare:=electionNetworkOriginalCDEBareSourceIndex classTag false bound
  have positive:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound
  intro observe
  have actual:=election_CDE_promotion_ENTIRE_BOTH_actual_literal_A_P_plus_ONE_AST_ALL_observations classTag false bound observe
  have composed:=election_rational_cycle_ENTIRE_compose_add_observation bound [bare,electionRationalCycleOne] inner positive observe
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,
    election_rational_cycle_ENTIRE_compose_one_observation] at composed
  have sum:=election_rational_cycle_ENTIRE_add_bounded_observation bound
    [electionRationalCycleCompose bound bare inner,electionRationalCycleOne] (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact election_rational_cycle_ENTIRE_compose_bounded bound _ _
      · exact election_rational_cycle_ENTIRE_one_bounded bound) observe
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at sum
  exact actual.trans (sum.trans composed.symm)

/-- The ACTUAL promoted original WHOLE-network RAP/C/E ordinary ports are
literal articulation Compose of the EXACT original bare BODY characters.
C/E include the real seed UNIT; this does not infer pointed semantics. -/
theorem election_ring_rooted_trace_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_ordinary_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame ((electionAVNetworkGenuineDerived bound).promoted letter.val).fst
      (electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  rw [election_AV_network_genuine_ENTIRE_actual_snapshot_A_IS_protected_original_WHOLE_A_SOURCE]
  rcases letter with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  · intro observe
    have actual:=election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation false bound observe
    have composed:=election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation false bound observe
    simpa only [electionHeadOriginalADSourceCycleCell,electionAVSourceOriginalOneWayACycleDualCell,
      electionRMTRingOriginalForwardBodyCharacterSource,ite_true,electionAVSourceDualColumn] using actual.trans composed.symm
  · simpa only [electionHeadOriginalADSourceCycleCell,electionRMTRingOriginalForwardBodyCharacterSource,
      reduceCtorEq,ite_true,ite_false] using
      election_ring_rooted_trace_ENTIRE_actual_original_CDE_promoted_ordinary_SOURCE_IS_genuine_BARE_plus_UNIT_ARTICULATION_COMPOSE ⟨10,by simp⟩ bound
  · simpa only [electionHeadOriginalADSourceCycleCell,electionRMTRingOriginalForwardBodyCharacterSource,
      reduceCtorEq,ite_true,ite_false] using
      election_ring_rooted_trace_ENTIRE_actual_original_CDE_promoted_ordinary_SOURCE_IS_genuine_BARE_plus_UNIT_ARTICULATION_COMPOSE ⟨14,by simp⟩ bound

/-- EVERY positive Adams level of the ACTUAL original WHOLE-network BODY
port is Compose of the corresponding genuine bare Adams source, at ALL WORDs. -/
theorem election_ring_rooted_trace_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_ordinary_Adams_SOURCE_IS_BARE_BODY_Adams_ARTICULATION_COMPOSE
    (bound period : Nat) (positive : 0<period) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame (electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted letter.val).fst period)
      (electionRationalCycleCompose bound
        (electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  intro observe
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  have actual:=election_ring_rooted_trace_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_ordinary_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter
    (fun word=>if word.sum*period≤bound then observe (electionPowerSumAdamsKey period word) else 0)
  refine actual.trans ?_
  rw [←election_rational_cycle_ENTIRE_Adams_observation]
  exact (election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound _ _
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) period positive observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_trace_ENTIRE_actual_boundary_vertex_ARTICULATION_COMPOSE_IS_genuine_X_Adams
    (bound period : Nat) (positive : 0<period) (within : period≤bound) :
    ElectionAVNetworkWordSame (electionRationalCycleCompose bound (electionRMTRingRawBoundaryMonomial period 1)
      (electionBlockTreeActualRootedArticulationSource bound))
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have atom : ElectionAVNetworkWordSame (electionRMTRingRawBoundaryMonomial period 1)
      (electionRationalCycleAdams bound electionRationalCycleX period) := by
    intro observe
    rw [election_block_substitution_ENTIRE_actual_ADAMS_X_monomial,ite_eq_left within]
    change 1*observe [period]+0=observe [period]
    rw [Rat.one_mul,Rat.add_zero]
  intro observe
  have outer : electionRationalCycleObservation (electionRationalCycleCompose bound (electionRMTRingRawBoundaryMonomial period 1) inner) observe=
      electionRationalCycleObservation (electionRationalCycleCompose bound (electionRationalCycleAdams bound electionRationalCycleX period) inner) observe := by
    rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
    exact atom _
  refine outer.trans ((election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound electionRationalCycleX inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) period positive observe).trans ?_)
  rw [election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
  exact election_rational_cycle_ENTIRE_compose_X_bounded_ordered_observation bound inner
    (election_rational_cycle_ENTIRE_clean_bounded _ _) (election_rational_cycle_ENTIRE_mul_ordered _ _ _) _

theorem election_ring_rooted_trace_ENTIRE_actual_ARTICULATION_COMPOSE_ADD_IS_complete_ADD_of_COMPOSE_sources
    (bound : Nat) (tables : List ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRationalCycleCompose bound (electionRationalCycleAdd bound tables)
      (electionBlockTreeActualRootedArticulationSource bound))
      (electionRationalCycleAdd bound (tables.map (fun table=>electionRationalCycleCompose bound table
        (electionBlockTreeActualRootedArticulationSource bound)))) := by
  intro observe
  rw [election_rational_cycle_ENTIRE_compose_add_observation bound tables _
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)]
  have sum:=election_rational_cycle_ENTIRE_add_bounded_observation bound
    (tables.map (fun table=>electionRationalCycleCompose bound table (electionBlockTreeActualRootedArticulationSource bound))) (by
      intro table member
      obtain ⟨source,_,rfl⟩:=List.mem_map.mp member
      exact election_rational_cycle_ENTIRE_compose_bounded _ _ _) observe
  simpa only [List.map_map,Function.comp_def] using sum.symm

/-- BOTH literal raw transfer inputs under genuine articulation Compose
are EXACT actual original WHOLE-network ordinary E/V products, ALL WORDs. -/
theorem election_ring_rooted_trace_ENTIRE_actual_raw_TRANSFER_E_V_ARTICULATION_COMPOSE_IS_original_WHOLE_NETWORK_products
    (bound period : Nat) (positive : 0<period) (within : period≤bound) :
    ElectionAVNetworkWordSame
      (electionRationalCycleMul bound (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period)
        (electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted .c).fst period))
      (electionRationalCycleCompose bound (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 0)
        (electionBlockTreeActualRootedArticulationSource bound)) ∧
    ElectionAVNetworkWordSame
      (electionRationalCycleMul bound (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period)
        (electionRationalCycleAdd bound
          [electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted .rap).fst period,
           electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted .e).fst period]))
      (electionRationalCycleCompose bound (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 1)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let raw:=fun letter=>electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period
  let whole:=fun letter : ElectionRMTRingForwardLetter=>electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted letter.val).fst period
  have arity : period-1+1=period:=by omega
  have atom:=election_ring_rooted_trace_ENTIRE_actual_boundary_vertex_ARTICULATION_COMPOSE_IS_genuine_X_Adams bound period positive within
  have body (letter : ElectionRMTRingForwardLetter):=
    election_ring_rooted_trace_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_ordinary_Adams_SOURCE_IS_BARE_BODY_Adams_ARTICULATION_COMPOSE bound period positive letter
  have c:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _
    (fun observe=>(atom observe).symm) (body electionRMTRingForwardCLetter)
  have vc:=(election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound
    (electionRMTRingRawBoundaryMonomial period 1) (raw electionRMTRingForwardCLetter) inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound))
  have sum:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
    (.cons (body electionRMTRingForwardRALetter) (.cons (body electionRMTRingForwardELetter) .nil))
  have v:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _
    (fun observe=>(atom observe).symm) sum
  have sumCompose:=election_ring_rooted_trace_ENTIRE_actual_ARTICULATION_COMPOSE_ADD_IS_complete_ADD_of_COMPOSE_sources bound
    [raw electionRMTRingForwardRALetter,raw electionRMTRingForwardELetter]
  have combine:=election_rational_cycle_ENTIRE_mul_right_observation_congr bound
    (electionRationalCycleCompose bound (electionRMTRingRawBoundaryMonomial period 1) inner)
    (electionRationalCycleAdd bound [electionRationalCycleCompose bound (raw electionRMTRingForwardRALetter) inner,
      electionRationalCycleCompose bound (raw electionRMTRingForwardELetter) inner])
    (electionRationalCycleCompose bound (electionRationalCycleAdd bound [raw electionRMTRingForwardRALetter,raw electionRMTRingForwardELetter]) inner)
    (fun observe=>(sumCompose observe).symm)
  have vv:=election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound
    (electionRMTRingRawBoundaryMonomial period 1) (electionRationalCycleAdd bound [raw electionRMTRingForwardRALetter,raw electionRMTRingForwardELetter]) inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  constructor
  · intro observe
    have result:=(c observe).trans (vc observe).symm
    rw [show electionRMTRingForwardCLetter.val=ElectionOriginalElevenResidual.c from rfl] at result
    simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,arity,raw,inner] using result
  · intro observe
    have result:=(v observe).trans ((combine observe).trans (vv observe).symm)
    rw [show electionRMTRingForwardRALetter.val=ElectionOriginalElevenResidual.rap from rfl,
      show electionRMTRingForwardELetter.val=ElectionOriginalElevenResidual.e from rfl] at result
    simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,arity,raw,inner] using result

/-- Actual production E/V ordinary inputs are the literal p1=0 projection
of genuine articulated raw transfers, AFTER EACH reached Adams level.
The k=1 live dual and k>1 zero-pointed branches remain the source's branches. -/
theorem election_ring_rooted_trace_ENTIRE_actual_original_GRAPH_E_V_ordinary_INPUTS_ARE_genuine_ARTICULATION_transfers_AFTER_each_Adams_projection
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) (within : level*period≤bound) :
    ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingFactors bound level period).fst.fst
      (electionRMTLiteralFirstInputZero (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) 0 0)
        (electionBlockTreeActualRootedArticulationSource bound))) ∧
    ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingFactors bound level period).snd.fst
      (electionRMTLiteralFirstInputZero (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) 0 1)
        (electionBlockTreeActualRootedArticulationSource bound))) := by
  have positive:=Nat.mul_pos levelPositive periodPositive
  have products:=election_ring_rooted_trace_ENTIRE_actual_raw_TRANSFER_E_V_ARTICULATION_COMPOSE_IS_original_WHOLE_NETWORK_products
    bound (level*period) positive within
  have x:=election_AV_pone_projection_ENTIRE_actual_signed_X_models_original_Adams_AFTER_restriction bound (level*period) positive
  have body (residual : ElectionOriginalElevenResidual) : ElectionAVNetworkPoneModels
      ((electionAVNetworkOriginalProjectedDerived bound (level*period)).promoted residual).fst
      (electionRationalCycleAdams bound ((electionAVNetworkGenuineDerived bound).promoted residual).fst (level*period)) :=
    election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source _
  have empty:=election_AV_pone_projection_ENTIRE_MUL_models_literal_restriction bound _ _ _ _ x (body .c)
  have sum:=election_AV_pone_projection_ENTIRE_ADD_models_literal_restriction bound _ _ (.cons (body .rap) (.cons (body .e) .nil))
  have occupied:=election_AV_pone_projection_ENTIRE_MUL_models_literal_restriction bound _ _ _ _ x sum
  have resultC : ElectionAVNetworkWordSame
      (electionRationalCycleMul bound (electionAVSignedXOriginalSource bound (level*period))
        ((electionAVNetworkOriginalProjectedDerived bound (level*period)).promoted .c).fst)
      (electionRMTLiteralFirstInputZero (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) 0 0) (electionBlockTreeActualRootedArticulationSource bound))) := by
    intro observe
    exact (empty observe).trans ((products.1 (electionAVNetworkPoneObservation observe)).trans
      (election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation _ observe).symm)
  have resultV : ElectionAVNetworkWordSame
      (electionRationalCycleMul bound (electionAVSignedXOriginalSource bound (level*period))
        (electionRationalCycleAdd bound [((electionAVNetworkOriginalProjectedDerived bound (level*period)).promoted .rap).fst,
          ((electionAVNetworkOriginalProjectedDerived bound (level*period)).promoted .e).fst]))
      (electionRMTLiteralFirstInputZero (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) 0 1) (electionBlockTreeActualRootedArticulationSource bound))) := by
    intro observe
    exact (occupied observe).trans ((products.2 (electionAVNetworkPoneObservation observe)).trans
      (election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation _ observe).symm)
  by_cases one : period=1
  · subst period
    simpa only [electionAVBlockOriginalGraphRingFactors,ite_true,Nat.mul_one,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,
      List.map_cons,List.map_nil] using And.intro resultC resultV
  · simpa only [electionAVBlockOriginalGraphRingFactors,ite_eq_right one] using And.intro resultC resultV

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The genuine production ordinary substitution, in the literal order:
articulation Compose, positive Adams level, THEN p1=0 restriction. -/
def electionRMTRingGenuineRootedLevelSource (bound level : Nat) (raw : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
    (electionRationalCycleCompose bound raw (electionBlockTreeActualRootedArticulationSource bound)) level)

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality
    (bound level : Nat) (first second : ElectionRationalCycleTable) (same : ElectionAVNetworkWordSame first second) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level first) (electionRMTRingGenuineRootedLevelSource bound level second) := by
  intro observe
  simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_compose_observation]
  exact same _

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO (bound level : Nat) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level []) [] := by
  intro observe
  rfl

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ONE (bound level : Nat) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level electionRationalCycleOne) electionRationalCycleOne := by
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_compose_one_observation]
  change 1*(if 0*level≤bound then observe [] else 0)+0=1*observe []+0
  rw [Nat.zero_mul,ite_eq_left (Nat.zero_le bound)]

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD
    (bound level : Nat) (positive : 0<level) (tables : List ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level (electionRationalCycleAdd bound tables))
      (electionRationalCycleAdd bound (tables.map (electionRMTRingGenuineRootedLevelSource bound level))) := by
  let composed:=tables.map (fun table=>electionRationalCycleCompose bound table (electionBlockTreeActualRootedArticulationSource bound))
  have projectedRows (rows : List ElectionRationalCycleTable) : ElectionAVNetworkRelatedLists ElectionAVNetworkPoneModels
      (rows.map (electionRMTRingGenuineRootedLevelSource bound level))
      (rows.map (fun table=>electionRationalCycleAdams bound (electionRationalCycleCompose bound table (electionBlockTreeActualRootedArticulationSource bound)) level)) := by
    induction rows with
    | nil=>exact .nil
    | cons table rows ih=>exact .cons (election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source _) ih
  have projected:=election_AV_pone_projection_ENTIRE_ADD_models_literal_restriction bound _ _ (projectedRows tables)
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rational_cycle_ENTIRE_Adams_observation]
  have first:=election_ring_rooted_trace_ENTIRE_actual_ARTICULATION_COMPOSE_ADD_IS_complete_ADD_of_COMPOSE_sources bound tables
    (fun key=>if key.sum*level≤bound then electionAVNetworkPoneObservation observe (electionPowerSumAdamsKey level key) else 0)
  refine first.trans ?_
  rw [←election_rational_cycle_ENTIRE_Adams_observation]
  exact (election_AV_network_genuine_ENTIRE_Adams_ADD_complete_observation bound level positive composed
    (electionAVNetworkPoneObservation observe)).trans (by
      simpa only [composed,List.map_map,Function.comp_def] using (projected observe).symm)

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_SCALE
    (bound level : Nat) (positive : 0<level) (table : ElectionRationalCycleTable) (scalar : Rat) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level (electionRationalCycleScale bound table scalar))
      (electionRationalCycleScale bound (electionRMTRingGenuineRootedLevelSource bound level table) scalar) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let composed:=electionRationalCycleCompose bound table inner
  have composeScale : ElectionAVNetworkWordSame (electionRationalCycleCompose bound (electionRationalCycleScale bound table scalar) inner)
      (electionRationalCycleScale bound composed scalar) := by
    intro observe
    exact (election_rational_cycle_ENTIRE_compose_scale_observation bound table inner
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) scalar observe).trans
      (election_rational_cycle_ENTIRE_scale_bounded_observation bound composed (election_rational_cycle_ENTIRE_compose_bounded _ _ _) scalar observe).symm
  have projected:=election_AV_pone_projection_ENTIRE_SCALE_models_literal_restriction bound _ _
    (election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source (electionRationalCycleAdams bound composed level)) scalar
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rational_cycle_ENTIRE_Adams_observation]
  refine (composeScale _).trans ?_
  refine (election_rational_cycle_ENTIRE_Adams_observation bound (electionRationalCycleScale bound composed scalar) level
    (electionAVNetworkPoneObservation observe)).symm.trans ?_
  exact (election_AV_network_genuine_ENTIRE_Adams_SCALE_complete_observation bound level positive composed scalar
    (electionAVNetworkPoneObservation observe)).trans (projected observe).symm

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL
    (bound level : Nat) (positive : 0<level) (first second : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level (electionRationalCycleMul bound first second))
      (electionRationalCycleMul bound (electionRMTRingGenuineRootedLevelSource bound level first) (electionRMTRingGenuineRootedLevelSource bound level second)) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let a:=electionRationalCycleCompose bound first inner
  let b:=electionRationalCycleCompose bound second inner
  have composed:=election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound first second inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  have projected:=election_AV_pone_projection_ENTIRE_MUL_models_literal_restriction bound _ _ _ _
    (election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source (electionRationalCycleAdams bound a level))
    (election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source (electionRationalCycleAdams bound b level))
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rational_cycle_ENTIRE_Adams_observation]
  refine (composed _).trans ?_
  refine (election_rational_cycle_ENTIRE_Adams_observation bound (electionRationalCycleMul bound a b) level
    (electionAVNetworkPoneObservation observe)).symm.trans ?_
  exact (election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound a b level positive
    (electionAVNetworkPoneObservation observe)).trans (projected observe).symm

/-- Derived source algebra relation, applied below to the real production
transfer/INNER schedule. No graph-count or desired decomposition is a premise. -/
theorem election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE
    (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound) (electionRMTRingBodySourceTableOps bound)
      (fun actual raw=>ElectionAVNetworkWordSame actual.fst (electionRMTRingGenuineRootedLevelSource bound level raw)) := by
  refine ⟨(fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm),
    (fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ONE bound level observe).symm),?_,?_,?_⟩
  · intro a b xs ys first related
    have rows : ElectionAVNetworkRelatedLists ElectionAVNetworkWordSame (xs.map Prod.fst)
        (ys.map (electionRMTRingGenuineRootedLevelSource bound level)) := by
      induction related with
      | nil=>exact .nil
      | cons head rest ih=>exact .cons head ih
    have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons first rows)
    intro observe
    exact (added observe).trans (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD bound level positive (b::ys) observe).symm
  · intro a b same scalar
    have scaled:=election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same scalar
    intro observe
    exact (scaled observe).trans (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_SCALE bound level positive b scalar observe).symm
  · intro a b c d first second
    have product:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first second
    intro observe
    exact (product observe).trans (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL bound level positive c d observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_actual_raw_vertex_Adams_IS_full_level_period_monomial
    (bound level period : Nat) (within : level*period≤bound) :
    ElectionAVNetworkWordSame (electionRationalCycleAdams bound (electionRMTRingRawBoundaryMonomial period 1) level)
      (electionRMTRingRawBoundaryMonomial (level*period) 1) := by
  intro observe
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  change 1*(if (period+0)*level≤bound then observe [period*level] else 0)+0=1*observe [level*period]+0
  rw [Nat.add_zero,Nat.mul_comm period level,ite_eq_left within]

theorem election_ring_production_ENTIRE_actual_raw_TRANSFER_Adams_IS_same_full_level_period_TRANSFER
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) (within : level*period≤bound) :
    ∀ i j,ElectionAVNetworkWordSame (electionRationalCycleAdams bound
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j) level)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) i j) := by
  let weights:=fun letter=>electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period
  let unitWeights:=fun letter=>electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) (level*period)
  have periodArity : period-1+1=period:=by omega
  have unitArity : level*period-1+1=level*period:=by have positive:=Nat.mul_pos levelPositive periodPositive;omega
  have atom:=election_ring_production_ENTIRE_actual_raw_vertex_Adams_IS_full_level_period_monomial bound level period within
  have chars (letter : ElectionRMTRingForwardLetter) : ElectionAVNetworkWordSame (electionRationalCycleAdams bound (weights letter) level) (unitWeights letter) := by
    intro observe
    have comp:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
      (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period level levelPositive observe
    rw [Nat.mul_comm period level] at comp
    exact comp
  have sum : ElectionAVNetworkWordSame (electionRationalCycleAdams bound
      (electionRationalCycleAdd bound [weights electionRMTRingForwardRALetter,weights electionRMTRingForwardELetter]) level)
      (electionRationalCycleAdd bound [unitWeights electionRMTRingForwardRALetter,unitWeights electionRMTRingForwardELetter]) := by
    intro observe
    exact (election_AV_network_genuine_ENTIRE_Adams_ADD_complete_observation bound level levelPositive _ observe).trans
      (election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons (chars electionRMTRingForwardRALetter) (.cons (chars electionRMTRingForwardELetter) .nil)) observe)
  have empty : ElectionAVNetworkWordSame (electionRationalCycleAdams bound
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) (weights electionRMTRingForwardCLetter)) level)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial (level*period) 1) (unitWeights electionRMTRingForwardCLetter)) := by
    intro observe
    exact (election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound _ _ level levelPositive observe).trans
      (election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ atom (chars electionRMTRingForwardCLetter) observe)
  have occupied : ElectionAVNetworkWordSame (electionRationalCycleAdams bound
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1)
        (electionRationalCycleAdd bound [weights electionRMTRingForwardRALetter,weights electionRMTRingForwardELetter])) level)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial (level*period) 1)
        (electionRationalCycleAdd bound [unitWeights electionRMTRingForwardRALetter,unitWeights electionRMTRingForwardELetter])) := by
    intro observe
    exact (election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound _ _ level levelPositive observe).trans
      (election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ atom sum observe)
  intro i j observe
  by_cases row : i=0 <;> by_cases col : j=0
  · simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,periodArity,unitArity,weights,unitWeights,row,col] using empty observe
  · simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,periodArity,unitArity,weights,unitWeights,row,col] using occupied observe
  · simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,periodArity,unitArity,weights,unitWeights,row,col] using empty observe
  · simp only [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionAVBlockRingTransfer,ite_eq_right row,ite_eq_right col,electionRMTRingBodySourceTableOps]
    rfl

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_raw_TRANSFER_IS_same_reached_UNIT_articulation_projection
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) (within : level*period≤bound) :
    ∀ i j,ElectionAVNetworkWordSame (electionRMTRingGenuineRootedLevelSource bound level
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j))
      (electionRMTLiteralFirstInputZero (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) i j)
        (electionBlockTreeActualRootedArticulationSource bound))) := by
  have raw:=election_ring_production_ENTIRE_actual_raw_TRANSFER_Adams_IS_same_full_level_period_TRANSFER bound level period levelPositive periodPositive within
  intro i j observe
  have comp:=election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound
    (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j) (electionBlockTreeActualRootedArticulationSource bound)
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) level levelPositive (fun word : List Nat=>if 1∈word then 0 else observe word)
  have shifted : electionRationalCycleObservation (electionRationalCycleCompose bound
      (electionRationalCycleAdams bound (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j) level)
      (electionBlockTreeActualRootedArticulationSource bound)) (fun word : List Nat=>if 1∈word then 0 else observe word)=
      electionRationalCycleObservation (electionRationalCycleCompose bound
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound (level*period) i j)
        (electionBlockTreeActualRootedArticulationSource bound)) (fun word : List Nat=>if 1∈word then 0 else observe word) := by
    rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
    exact raw i j _
  have complete:=comp.symm.trans shifted
  simpa only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] using complete

/-- The actual production dual transfer is the proved genuine source
transform of the real raw transfer, at EVERY reached period and cell. -/
theorem election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_IS_genuine_LEVEL_SOURCE_raw_TRANSFER
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) (within : level*period≤bound) :
    ElectionAVBlockMatricesModels
      (fun actual raw=>ElectionAVNetworkWordSame actual.fst (electionRMTRingGenuineRootedLevelSource bound level raw))
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) := by
  have factors:=election_ring_rooted_trace_ENTIRE_actual_original_GRAPH_E_V_ordinary_INPUTS_ARE_genuine_ARTICULATION_transfers_AFTER_each_Adams_projection
    bound level period levelPositive periodPositive within
  have transform:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_raw_TRANSFER_IS_same_reached_UNIT_articulation_projection
    bound level period levelPositive periodPositive within
  have empty : ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingFactors bound level period).fst.fst
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 0)) :=
    fun observe=>(factors.1 observe).trans (transform 0 0 observe).symm
  have occupied : ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingFactors bound level period).snd.fst
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 1)) :=
    fun observe=>(factors.2 observe).trans (transform 0 1 observe).symm
  have ops:=election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level levelPositive
  have cells:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ empty occupied
  have same : electionAVBlockRingTransfer (electionRMTRingBodySourceTableOps bound)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 0)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 1)=electionRMTRingRawVertexLiteralSourceTransfer bound bound period := by
    funext i j
    rfl
  rw [same] at cells
  exact cells

/-- EVERY partial actual production INNER execution, including all matrix
powers and full rational weighted trace outputs, is transported by the
DERIVED genuine source transform. Pointed input columns remain unaltered. -/
theorem election_ring_production_ENTIRE_actual_original_GRAPH_INNER_ALL_partial_POWERS_and_weighted_OUTPUT_IS_genuine_LEVEL_SOURCE_raw_INNER
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) (within : level*period≤bound)
    (initial : ElectionAVSourceCycleDual) (rawInitial : ElectionRationalCycleTable)
    (same : ElectionAVNetworkWordSame initial.fst (electionRMTRingGenuineRootedLevelSource bound level rawInitial)) (steps : Nat) :
    (∀ i j,ElectionAVNetworkWordSame ((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
      period initial steps).fst i j).fst
      (electionRMTRingGenuineRootedLevelSource bound level ((electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) period rawInitial steps).fst i j))) ∧
    ElectionAVNetworkWordSame (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
      period initial steps).snd.fst
      (electionRMTRingGenuineRootedLevelSource bound level (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) period rawInitial steps).snd) := by
  exact election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level levelPositive) _ _
    (election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_IS_genuine_LEVEL_SOURCE_raw_TRANSFER bound level period levelPositive periodPositive within)
    period initial rawInitial same steps

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_is_BOUNDED
    (bound level : Nat) (raw : ElectionRationalCycleTable) :
    ElectionRationalCycleBounded bound (electionRMTRingGenuineRootedLevelSource bound level raw) := by
  intro entry member
  exact election_rational_cycle_ENTIRE_clean_bounded bound _ entry (List.mem_filter.mp member).1

theorem election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_scales_actual_minimum_degree
    (bound level degree : Nat) (raw : ElectionRationalCycleTable) (minimum : ElectionRationalCycleMinimumDegree degree raw) :
    ElectionRationalCycleMinimumDegree (level*degree) (electionRMTRingGenuineRootedLevelSource bound level raw) := by
  have composed:=election_rational_cycle_ENTIRE_compose_minimum_degree bound degree raw _ minimum
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  intro entry member
  have adamsMember: entry∈electionRationalCycleAdams bound
      (electionRationalCycleCompose bound raw (electionBlockTreeActualRootedArticulationSource bound)) level:=(List.mem_filter.mp member).1
  obtain ⟨original,present,same⟩:=List.mem_map.mp (List.mem_filter.mp adamsMember).1
  subst entry
  rw [election_power_sum_adams_ENTIRE_key_weight]
  exact (Nat.mul_comm level degree) ▸ Nat.mul_le_mul_right level (composed original (List.mem_filter.mp present).1)

theorem election_ring_production_ENTIRE_actual_raw_TRANSFER_EVERY_scalar_cell_minimum_degree_period
    (bound period : Nat) : ∀ i j,ElectionRationalCycleMinimumDegree period
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j) := by
  intro i j
  have projection : (electionRMTRingRawVertexActualDualTransfer bound bound period [] [] i j).fst=
      electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j := by
    exact election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
      (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables bound) _ _ _ _ rfl rfl i j
  exact projection ▸ (election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_TRANSFER_ordinary_MINIMUM bound bound period [] [] i j).1

theorem election_ring_production_ENTIRE_actual_original_GRAPH_E_V_ordinary_minimum_and_bounds
    (bound level period : Nat) :
    (ElectionRationalCycleMinimumDegree (level*period) (electionAVBlockOriginalGraphRingFactors bound level period).fst.fst ∧
      ElectionRationalCycleMinimumDegree (level*period) (electionAVBlockOriginalGraphRingFactors bound level period).snd.fst) ∧
    (ElectionRationalCycleBounded bound (electionAVBlockOriginalGraphRingFactors bound level period).fst.fst ∧
      ElectionRationalCycleBounded bound (electionAVBlockOriginalGraphRingFactors bound level period).snd.fst) := by
  have minimum:=election_AV_ring_cutoff_ENTIRE_original_GRAPH_E_V_MINIMUM bound level period
  constructor
  · by_cases one : period=1
    · have actual:=minimum.1 one
      simpa only [one,Nat.mul_one] using And.intro actual.1.1 actual.2.1
    · have actual:=minimum.2 one
      exact ⟨actual.1.1,actual.2.1⟩
  · by_cases one : period=1
    · simp only [electionAVBlockOriginalGraphRingFactors,ite_eq_left one,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd]
      exact ⟨election_rational_cycle_ENTIRE_clean_bounded bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
    · simp only [electionAVBlockOriginalGraphRingFactors,ite_eq_right one]
      exact ⟨election_rational_cycle_ENTIRE_clean_bounded bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩

/-- ALL tail periods are genuinely empty in the transformed ordinary
transfer. This is derived from the actual raw boundary and positive-degree
articulation producer, not a requested finite-prefix equivalence. -/
theorem election_ring_production_ENTIRE_transformed_raw_TRANSFER_above_reached_level_period_is_EMPTY
    (bound level period : Nat) (outside : bound<level*period) :
    ∀ i j,electionRMTRingGenuineRootedLevelSource bound level
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j)=[] := by
  intro i j
  exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (level*period) _
    (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_is_BOUNDED _ _ _)
    (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_scales_actual_minimum_degree bound level period _
      (election_ring_production_ENTIRE_actual_raw_TRANSFER_EVERY_scalar_cell_minimum_degree_period bound period i j)) outside

theorem election_ring_production_ENTIRE_actual_original_GRAPH_E_V_ordinary_above_reached_period_EMPTY
    (bound level period : Nat) (outside : bound<level*period) :
    (electionAVBlockOriginalGraphRingFactors bound level period).fst.fst=[] ∧
      (electionAVBlockOriginalGraphRingFactors bound level period).snd.fst=[] := by
  have properties:=election_ring_production_ENTIRE_actual_original_GRAPH_E_V_ordinary_minimum_and_bounds bound level period
  exact ⟨election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (level*period) _ properties.2.1 properties.1.1 outside,
    election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (level*period) _ properties.2.2 properties.1.2 outside⟩

/-- The exact real production transfer/source relation extends to ALL
positive periods. Beyond reached source reads BOTH ordinary sides are
proved empty; no synthetic dictionary read is added to the program. -/
theorem election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_ALL_positive_periods_IS_genuine_LEVEL_SOURCE_raw_TRANSFER
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) :
    ElectionAVBlockMatricesModels
      (fun actual raw=>ElectionAVNetworkWordSame actual.fst (electionRMTRingGenuineRootedLevelSource bound level raw))
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) := by
  by_cases within : level*period≤bound
  · exact election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_IS_genuine_LEVEL_SOURCE_raw_TRANSFER bound level period levelPositive periodPositive within
  · have outside : bound<level*period:=by omega
    have actual:=election_ring_production_ENTIRE_actual_original_GRAPH_E_V_ordinary_above_reached_period_EMPTY bound level period outside
    have raw:=election_ring_production_ENTIRE_transformed_raw_TRANSFER_above_reached_level_period_is_EMPTY bound level period outside
    intro i j observe
    have empty : (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd i j).fst=[] := by
      by_cases row : i=0 <;> by_cases col : j=0
      · simpa only [electionAVBlockRingTransfer,ite_eq_left row,ite_eq_left col] using actual.1
      · simpa only [electionAVBlockRingTransfer,ite_eq_left row,ite_eq_right col] using actual.2
      · simpa only [electionAVBlockRingTransfer,ite_eq_right row,ite_eq_left col] using actual.1
      · simp only [electionAVBlockRingTransfer,ite_eq_right row,ite_eq_right col,electionAVNetworkCycleDualOps]
    rw [empty,raw i j]


theorem election_ring_production_ENTIRE_actual_original_GRAPH_INNER_ALL_positive_periods_partial_POWERS_and_OUTPUT_source_transport
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period)
    (initial : ElectionAVSourceCycleDual) (rawInitial : ElectionRationalCycleTable)
    (same : ElectionAVNetworkWordSame initial.fst (electionRMTRingGenuineRootedLevelSource bound level rawInitial)) :
    ∀ steps,ElectionAVBlockMatricesModels
      (fun actual raw=>ElectionAVNetworkWordSame actual.fst (electionRMTRingGenuineRootedLevelSource bound level raw))
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
          (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
        period initial steps).fst
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) period rawInitial steps).fst ∧
      ElectionAVNetworkWordSame (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
          (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
        period initial steps).snd.fst
      (electionRMTRingGenuineRootedLevelSource bound level (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) period rawInitial steps).snd) :=
  election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level levelPositive) _ _
    (election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_ALL_positive_periods_IS_genuine_LEVEL_SOURCE_raw_TRANSFER bound level period levelPositive periodPositive)
    period initial rawInitial same

theorem election_ring_production_ENTIRE_actual_production_INNER_top_IS_at_most_full_raw_source_top
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) :
    electionAVBlockRingTop bound level period≤electionAVBlockRingTop bound 1 period := by
  have denominator : period≤level*period:=by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right period (Nat.succ_le_of_lt levelPositive)
  have quotient:=Nat.div_le_div_left (a:=bound) denominator periodPositive
  simp only [electionAVBlockRingTop,Nat.one_mul]
  omega

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_preserves_BOTH_dictionary_bounds
    (bound level : Nat) (initial : ElectionAVSourceCycleDual)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ∀ steps,ElectionRationalCycleBounded bound (electionAVBlockOriginalGraphRingTraceRun bound level steps initial).fst ∧
      ElectionRationalCycleBounded bound (electionAVBlockOriginalGraphRingTraceRun bound level steps initial).snd := by
  intro steps
  induction steps with
  | zero=>exact ⟨ordinary,pointed⟩
  | succ steps ih=>
    exact election_AV_ring_cutoff_ENTIRE_actual_trace_accumulator_BOUNDED_BOTH_columns bound _ (steps+1) _ ih.1 ih.2 _

/-- Every extra OUTER period has actual inner top ZERO, retaining the full
original dual state. No extra completed NETWORK read is inserted. -/
theorem election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_STABLE_after_complete_reached_PERIOD_schedule
    (bound level : Nat) (levelPositive : 0<level) (within : level≤bound) (initial : ElectionAVSourceCycleDual) :
    ∀ extra,electionAVBlockOriginalGraphRingTraceRun bound level (bound/level+extra) initial=
      electionAVBlockOriginalGraphRingTraceRun bound level (bound/level) initial := by
  have one : 1≤bound/level := (Nat.le_div_iff_mul_le levelPositive).mpr (by simpa only [Nat.one_mul] using within)
  intro extra
  induction extra with
  | zero=>rfl
  | succ extra ih=>
    have periodNotOne : bound/level+extra+1≠1:=by omega
    have outside : bound<level*(bound/level+extra+1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul levelPositive).mp (by omega)
    have top : electionAVBlockRingTop bound level (bound/level+extra+1)=0 := by
      rw [electionAVBlockRingTop,ite_eq_right periodNotOne,Nat.div_eq_of_lt outside,Nat.add_zero]
    rw [show bound/level+(extra+1)=(bound/level+extra)+1 by omega,electionAVBlockOriginalGraphRingTraceRun,top]
    exact ih

/-- All ACTUAL raw source outer prefixes are matched to the actual original
production graph trace using the FULL raw top. The source derivative top is
preserved, then exact cutoff stability reconciles the two lengths. -/
theorem election_ring_production_ENTIRE_actual_original_GRAPH_OUTER_ALL_raw_period_PREFIXES_IS_genuine_LEVEL_SOURCE_actual_RAW_OUTER
    (bound level : Nat) (levelPositive : 0<level)
    (initial : ElectionAVSourceCycleDual) (rawInitial : ElectionAVSourceCycleDual)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd)
    (initialSame : ElectionAVNetworkWordSame initial.fst (electionRMTRingGenuineRootedLevelSource bound level rawInitial.fst)) :
    ∀ steps,steps≤bound→∃ rawResult,
      electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
        (electionRMTRingRawBodySourcePromoted bound bound 1) (electionRMTRingRawVertexSourceStock bound)
        (electionRMTRingRawBodySourceStore bound bound) steps rawInitial=some rawResult ∧
      ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingTraceRun bound level steps initial).fst
        (electionRMTRingGenuineRootedLevelSource bound level rawResult.fst) := by
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨rawInitial,rfl,initialSame⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,same⟩:=ih (by omega)
    obtain ⟨factors,read,empty,occupied⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries
      bound bound (steps+1) (Nat.zero_lt_succ _) within
    let actualPrevious:=electionAVBlockOriginalGraphRingTraceRun bound level steps initial
    let rawTransfer:=electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd
    let actualTransfer:=electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
      (electionAVBlockOriginalGraphRingFactors bound level (steps+1)).fst (electionAVBlockOriginalGraphRingFactors bound level (steps+1)).snd
    let rawTop:=electionAVBlockRingTop bound 1 (steps+1)
    let actualTop:=electionAVBlockRingTop bound level (steps+1)
    let rawResult:=(electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) rawTransfer (steps+1) previous rawTop).snd
    have scalar : (fun i j=>(rawTransfer i j).fst)=electionRMTRingRawVertexLiteralSourceTransfer bound bound (steps+1) := by
      funext i j
      exact election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
        (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables bound) _ _ _ _ empty occupied i j
    have rawProjection:=(election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_run_projects_EVERY_partial_POWER_AND_trace_output bound rawTransfer (steps+1) previous rawTop).2
    rw [scalar] at rawProjection
    have transported:=(election_ring_production_ENTIRE_actual_original_GRAPH_INNER_ALL_positive_periods_partial_POWERS_and_OUTPUT_source_transport
      bound level (steps+1) levelPositive (Nat.zero_lt_succ _) actualPrevious previous.fst same rawTop).2
    have previousBounds:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_preserves_BOTH_dictionary_bounds bound level initial ordinary pointed steps
    have topLe : actualTop≤rawTop:=election_ring_production_ENTIRE_actual_production_INNER_top_IS_at_most_full_raw_source_top bound level (steps+1) levelPositive (Nat.zero_lt_succ _)
    have stable:=election_AV_ring_cutoff_ENTIRE_original_GRAPH_trace_STABLE_after_actual_top_ALL_WORDS
      bound level (steps+1) levelPositive (Nat.zero_lt_succ _) actualPrevious previousBounds.1 previousBounds.2 (rawTop-actualTop)
    have full : actualTop+(rawTop-actualTop)=rawTop:=by omega
    change ElectionAVNetworkWordDualSame (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) actualTransfer (steps+1) actualPrevious (actualTop+(rawTop-actualTop))).snd
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) actualTransfer (steps+1) actualPrevious actualTop).snd at stable
    rw [full] at stable
    refine ⟨rawResult,?_,?_⟩
    · rw [electionAVSourceBlockRingOuterRun,done,read]
      rfl
    · intro observe
      exact (stable.1 observe).symm.trans ((transported observe).trans
        (congrArg (fun table=>electionRationalCycleObservation (electionRMTRingGenuineRootedLevelSource bound level table) observe) rawProjection.symm))

/-- COMPLETE actual production graph trace, with the original OUTER and
INNER cutoffs, is the derived genuine source transformation of the REAL
complete raw SOURCE caller. All tail-period/cutoff equalities are proved. -/
theorem election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_LEVEL_SOURCE_actual_RAW_CALLER
    (bound level : Nat) (levelPositive : 0<level) (within : level≤bound) :
    ∃ rawResult,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bound)=some rawResult ∧
      ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingTrace bound level).fst
        (electionRMTRingGenuineRootedLevelSource bound level rawResult.fst) := by
  have zero : ElectionRationalCycleBounded bound []:=fun _ member=>False.elim (List.not_mem_nil member)
  obtain ⟨rawResult,done,same⟩:=election_ring_production_ENTIRE_actual_original_GRAPH_OUTER_ALL_raw_period_PREFIXES_IS_genuine_LEVEL_SOURCE_actual_RAW_OUTER
    bound level levelPositive ([],[]) ([],[]) zero zero (fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm) bound (Nat.le_refl _)
  have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bound 1
  have fits : 0<1 ∧ 1≤bound:=by omega
  simp only [ite_eq_left fits] at reads
  have tail:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_STABLE_after_complete_reached_PERIOD_schedule
    bound level levelPositive within ([],[]) (bound-bound/level)
  have full : bound/level+(bound-bound/level)=bound:=Nat.add_sub_of_le (Nat.div_le_self _ _)
  rw [full] at tail
  refine ⟨rawResult,?_,?_⟩
  · rw [electionAVSourceBlockRingCaller,reads.1,reads.2,Nat.div_one]
    exact done
  · rw [tail] at same
    exact same

/-- ENTIRE original production graph-operand ring loop equals the genuine
rooted/Adams/after-Adams-projection transform of the independently counted
original GLOBAL R specification, at ALL WORDs. No graph/count model premise. -/
theorem election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_original_R_SPECIFICATION_ALL_WORDS
    (bound level : Nat) (levelPositive : 0<level) (within : level≤bound) :
    ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingTrace bound level).fst
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRootedMarkedRBaseSpecificationDictionary bound)) := by
  obtain ⟨rawResult,done,trace⟩:=election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_LEVEL_SOURCE_actual_RAW_CALLER bound level levelPositive within
  obtain ⟨canonical,rawDone,_,spec⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS bound bound (by omega) (Nat.le_refl _)
  have same : rawResult=canonical:=Option.some.inj (done.symm.trans rawDone)
  rw [←same] at spec
  have transformed:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _ spec
  intro observe
  exact (trace observe).trans (transformed observe)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_ordinary_dictionary_is_UNIQUE
    (bound level : Nat) (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.fst) :
    ∀ steps,electionRationalCycleUnique (electionAVBlockOriginalGraphRingTraceRun bound level steps initial).fst := by
  intro steps
  induction steps with
  | zero=>exact unique
  | succ steps ih=>
    exact election_ring_raw_transfer_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_output_preserves_dictionary_UNIQUENESS bound _ (steps+1) _ ih _

theorem election_ring_production_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_stock_on_EMPTY_physical_carrier_is_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (empty : vertices.elements.length=0) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩=0 := by
  have noVertex (v : V) : False:=by
    have member:=vertices.complete v
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  have noStock (data : ElectionRMTRootedOriginalFixedMarkedGraphR vertices permutation) : False:=by
    obtain ⟨a,_,_,_,_⟩:=data.fst.val.snd.property.2
    exact noVertex a
  have absent : (electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation).elements=[]:=
    List.eq_nil_iff_forall_not_mem.mpr (fun data _=>noStock data)
  exact (cardinality_from_listing _ (electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation)).trans (congrArg List.length absent)

/-- FULL normalized original physical graph/block/internal-R count for the
ENTIRE actual production graph trace. The literal p1=0 alphabet mask is
retained exactly, with original EMPTY physical stock proved separately. -/
theorem election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionAVBlockOriginalGraphRingTrace vertices.elements.length 1).fst
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  change electionRationalCycleGet (electionAVBlockOriginalGraphRingTrace vertices.elements.length 1).fst key=
    if 1∈key then 0 else mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))
  by_cases positive : 0<vertices.elements.length
  · have unique:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_ordinary_dictionary_is_UNIQUE
      vertices.elements.length 1 ([],[]) List.nodup_nil (vertices.elements.length/1)
    change electionRationalCycleUnique (electionAVBlockOriginalGraphRingTrace vertices.elements.length 1).fst at unique
    have source:=election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_original_R_SPECIFICATION_ALL_WORDS
      vertices.elements.length 1 (by omega) (by omega) (fun candidate=>if candidate=key then 1 else 0)
    rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique] at source
    simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at source
    rw [election_rational_cycle_ENTIRE_Adams_unit_bounded_observation vertices.elements.length _
      (election_rational_cycle_ENTIRE_compose_bounded _ _ _)] at source
    by_cases unit : 1∈key
    · have masked : (fun word : List Nat=>if 1∈word then 0 else if word=key then (1 : Rat) else 0)=fun _=>0 := by
        funext word
        by_cases same : word=key
        · subst word;simp only [ite_eq_left unit]
        · simp only [ite_eq_right same,ite_self]
      rw [masked,election_rational_cycle_ENTIRE_observation_zero] at source
      simpa only [ite_eq_left unit] using source
    · have masked : (fun word : List Nat=>if 1∈word then 0 else if word=key then (1 : Rat) else 0)=fun word=>if word=key then 1 else 0 := by
        funext word
        by_cases same : word=key
        · subst word;simp only [ite_eq_right unit]
        · simp only [ite_eq_right same,ite_self]
      rw [masked,election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique _ _ _)] at source
      rw [election_ring_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count] at source
      simpa only [ite_eq_right unit] using source
  · have empty : vertices.elements.length=0:=by omega
    have count:=election_ring_production_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_stock_on_EMPTY_physical_carrier_is_ZERO vertices permutation empty
    rw [count,Int.natCast_zero,Rat.zero_mkRat,ite_self,empty]
    rfl

/-- Integer extraction occurs AFTER the complete actual original production
trace. No partial rational Phi trace is rounded into a population count. -/
theorem election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_native_INTEGER_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionAVBlockOriginalGraphRingTrace vertices.elements.length 1).fst
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ := by
  rw [election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask]
  by_cases unit : 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  · rw [ite_eq_left unit,ite_eq_left unit,Rat.zero_mul]
    rfl
  · rw [ite_eq_right unit,ite_eq_right unit,election_source_cycle_centralizer_ENTIRE_numeric_profile,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_ANY_successful_SOURCE_OUTER_preserves_ordinary_dictionary_UNIQUENESS
    (bound level : Nat) (xd : ElectionAVSourceCycleDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVSourceCycleDual)
    (stock : List (Option ElectionRationalCycleTable)) (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.fst) :
    ∀ steps result,electionAVSourceBlockRingOuterRun bound level xd currentA stock store steps initial=some result→
      electionRationalCycleUnique result.fst := by
  intro steps
  induction steps with
  | zero=>intro result done;exact Option.some.inj done ▸ unique
  | succ steps ih=>
    intro result done
    cases previousRead : electionAVSourceBlockRingOuterRun bound level xd currentA stock store steps initial with
    | none=>
      rw [electionAVSourceBlockRingOuterRun,previousRead] at done
      cases done
    | some previous=>
      have previousUnique:=ih previous previousRead
      cases factorsRead : electionAVSourceBlockRingFactors bound level (steps+1) xd currentA stock store with
      | none=>
        rw [electionAVSourceBlockRingOuterRun,previousRead,factorsRead] at done
        cases done
      | some factors=>
        rw [electionAVSourceBlockRingOuterRun,previousRead,factorsRead] at done
        have same:=Option.some.inj done
        have final:=election_ring_raw_transfer_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_output_preserves_dictionary_UNIQUENESS bound
          (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd) (steps+1) previous previousUnique
          (electionAVBlockRingTop bound level (steps+1))
        exact same ▸ final

theorem election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_ordinary_dictionary_is_UNIQUE
    (bound level : Nat) (stock : List (Option ElectionRationalCycleTable))
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual) (result : ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockRingCaller bound level stock store=some result) : electionRationalCycleUnique result.fst := by
  cases xRead : (stock[level]?).join with
  | none=>rw [electionAVSourceBlockRingCaller,xRead] at done;cases done
  | some x=>
    cases currentRead : store level with
    | none=>rw [electionAVSourceBlockRingCaller,xRead,currentRead] at done;cases done
    | some current=>
      rw [electionAVSourceBlockRingCaller,xRead,currentRead] at done
      exact election_ring_production_ENTIRE_ANY_successful_SOURCE_OUTER_preserves_ordinary_dictionary_UNIQUENESS bound level
        (x,electionRationalCycleOne) current.promoted stock store ([],[]) List.nodup_nil (bound/level) result done

/-- COMPLETE REAL source caller at EVERY legal level, preserving all actual
store reads, has the genuine original R specification at ALL WORDs. The
store correspondence is the protected original NETWORK source theorem. -/
theorem election_ring_production_ENTIRE_complete_actual_SOURCE_CALLER_ordinary_IS_genuine_original_R_SPECIFICATION_ALL_WORDS
    (bound level : Nat) (levelPositive : 0<level) (within : level≤bound)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 source) :
    ∃ result,electionAVSourceBlockRingCaller bound level (electionAVSignedXSourceStock bound) source=some result ∧
      electionRationalCycleUnique result.fst ∧
      ElectionAVNetworkWordSame result.fst
        (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRootedMarkedRBaseSpecificationDictionary bound)) := by
  obtain ⟨result,done,same⟩:=election_AV_ring_graph_ENTIRE_complete_actual_source_CALLER_IS_original_GRAPH_trace bound level levelPositive within source graph domain
  have complete:=election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_original_R_SPECIFICATION_ALL_WORDS bound level levelPositive within
  refine ⟨result,done,election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_ordinary_dictionary_is_UNIQUE bound level _ source result done,?_⟩
  intro observe
  exact (same.1 observe).trans (complete observe)

/-- FULL normalized original physical count on the REAL supplied source
caller, including its exact p1=0 mask. No desired R count/model is supplied;
original NETWORK store/source fidelity is the previously proved contract. -/
theorem election_ring_production_ENTIRE_complete_actual_SOURCE_CALLER_getter_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (positive : 0<vertices.elements.length)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels vertices.elements.length source)
    (domain : ElectionAVNetworkLevelStoreDomain vertices.elements.length 0 source) :
    ∃ result,electionAVSourceBlockRingCaller vertices.elements.length 1 (electionAVSignedXSourceStock vertices.elements.length) source=some result ∧
      electionRationalCycleGet result.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
          mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨result,done,same⟩:=election_AV_ring_graph_ENTIRE_complete_actual_source_CALLER_IS_original_GRAPH_trace
    vertices.elements.length 1 (by omega) (by omega) source graph domain
  have unique:=election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_ordinary_dictionary_is_UNIQUE vertices.elements.length 1 _ source result done
  have traceUnique:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_ordinary_dictionary_is_UNIQUE vertices.elements.length 1 ([],[]) List.nodup_nil (vertices.elements.length/1)
  change electionRationalCycleUnique (electionAVBlockOriginalGraphRingTrace vertices.elements.length 1).fst at traceUnique
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have counted:=same.1 (fun candidate=>if candidate=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,election_rational_cycle_ENTIRE_observation_actual_get _ traceUnique] at counted
  exact ⟨result,done,counted.trans (election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask vertices permutation)⟩

/-- Final ordinary native extraction of the COMPLETE actual production
caller has the SAME independently counted original whole-graph/R stock.
Pointed output, public cache/API and full PROGRAM joins remain separate. -/
theorem election_ring_production_ENTIRE_complete_actual_SOURCE_CALLER_native_INTEGER_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (positive : 0<vertices.elements.length)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels vertices.elements.length source)
    (domain : ElectionAVNetworkLevelStoreDomain vertices.elements.length 0 source) :
    ∃ result,electionAVSourceBlockRingCaller vertices.elements.length 1 (electionAVSignedXSourceStock vertices.elements.length) source=some result ∧
      (electionRationalCycleGet result.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
          if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
            finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩ := by
  obtain ⟨result,done,counted⟩:=election_ring_production_ENTIRE_complete_actual_SOURCE_CALLER_getter_IS_exact_original_WHOLE_GRAPH_BLOCK_R_count_with_literal_pONE_mask
    vertices permutation positive source graph domain
  refine ⟨result,done,?_⟩
  rw [counted]
  by_cases unit : 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  · rw [ite_eq_left unit,ite_eq_left unit,Rat.zero_mul]
    rfl
  · rw [ite_eq_right unit,ite_eq_right unit,election_source_cycle_centralizer_ENTIRE_numeric_profile,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_removal_recovers_FULL_original_inventory
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (numericCycleProfileRemoveUnit (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))).multiplicity=
      (actualPermutationNumericProfile vertices permutation).multiplicity := by
  have removed:=numeric_unit_cycle_removal_complement_profile (optionListing vertices) (protectedOptionLabels permutation)
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)) rfl none rfl
  exact removed.symm.trans (protected_option_complement_profile vertices permutation)

theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_adds_exactly_ONE_original_unit_cycle
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity 1=
      (actualPermutationNumericProfile vertices permutation).multiplicity 1+1 := by
  have positive : 0<(actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity 1:=
    permutation_fixed_header_has_unit_cycle (optionListing vertices) (protectedOptionLabels permutation) none rfl
  have count:=congrFun (election_ring_pointed_ENTIRE_actual_fixed_private_none_removal_recovers_FULL_original_inventory vertices permutation) 1
  change (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity 1-1 =_ at count
  omega

theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_keeps_EVERY_other_original_cycle
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (other : length≠1) :
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity length=
      (actualPermutationNumericProfile vertices permutation).multiplicity length := by
  have count:=congrFun (election_ring_pointed_ENTIRE_actual_fixed_private_none_removal_recovers_FULL_original_inventory vertices permutation) length
  have different : 1≠length:=Ne.symm other
  simpa only [numericCycleProfileRemoveUnit,removeOrbitInventory,ite_eq_right different] using count

theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))=
      sortedMassList (1::unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (ggf_profile_word_ordered _) (sorted_mass_list_ordered _)
  funext length
  rw [unrestricted_profile_word_multiplicity,(sorted_mass_list_permutation _).count_eq,List.count_cons,unrestricted_profile_word_multiplicity]
  by_cases one : length=1
  · subst length
    have exactCount:=election_ring_pointed_ENTIRE_actual_fixed_private_none_adds_exactly_ONE_original_unit_cycle vertices permutation
    simp only [beq_self_eq_true,ite_true]
    omega
  · have exactCount:=election_ring_pointed_ENTIRE_actual_fixed_private_none_keeps_EVERY_other_original_cycle vertices permutation length one
    simp only [show (1==length)=false from beq_eq_false_iff_ne.mpr (Ne.symm one)]
    exact exactCount

/-- The pointed coefficient uses the ORDINARY population centralizer:
adding the actual fixed private none multiplies FULL z by c1+1. -/
theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_FULL_centralizer_ratio
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    numericCycleCentralizerFactor (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))=
      ((actualPermutationNumericProfile vertices permutation).multiplicity 1+1)*
        numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) := by
  have positive : 0<(actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity 1:=
    permutation_fixed_header_has_unit_cycle (optionListing vertices) (protectedOptionLabels permutation) none rfl
  have ratio:=election_numeric_centralizer_ENTIRE_remove_one_unit
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)) positive
  rw [numeric_centralizer_factor_profile_invariant _ _
      (election_ring_pointed_ENTIRE_actual_fixed_private_none_removal_recovers_FULL_original_inventory vertices permutation),
    election_ring_pointed_ENTIRE_actual_fixed_private_none_adds_exactly_ONE_original_unit_cycle] at ratio
  exact ratio

theorem election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (count : Nat) :
    mkRat (count : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      (((actualPermutationNumericProfile vertices permutation).multiplicity 1+1 : Nat) : Rat)*
        mkRat (count : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))) := by
  let units:=(actualPermutationNumericProfile vertices permutation).multiplicity 1+1
  have factor : (units : Rat)=mkRat (units : Int) 1 := by
    simpa only [Rat.intCast_natCast] using (mk_rat_integer (units : Int)).symm
  rw [election_ring_pointed_ENTIRE_actual_fixed_private_none_FULL_centralizer_ratio]
  change mkRat (count : Int) _=(units : Rat)*mkRat (count : Int) (units*_)
  rw [factor,Rat.mkRat_mul_mkRat,Nat.one_mul]
  exact (Rat.mkRat_mul_left (Nat.ne_of_gt (Nat.zero_lt_succ _))).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EXACT original bare BODY hole source: C/E's physical private none
cannot be a seed UNIT. No child is attached to this protected hole. -/
noncomputable def electionRMTRingOriginalForwardBodyPrivateHoleSource (letter : ElectionRMTRingForwardLetter) (bound : Nat) : ElectionRationalCycleTable :=
  if letter.val=.rap then electionNetworkOriginalPABareSourceIndex true bound
  else if letter.val=.c then electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ true bound
  else electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ true bound

theorem election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE
    {V : Type} (vertices : FiniteListing V) : (optionListing vertices).elements.length=vertices.elements.length+1 :=
  (listing_length_independent (optionListing vertices) (optionVertexListing vertices)).trans
    ((option_vertex_listing_length vertices).trans (Nat.add_comm 1 vertices.elements.length))

theorem election_ring_pointed_ENTIRE_actual_OPTION_profile_WORD_is_NOT_EMPTY_and_source_ONE_getter_is_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))≠[] ∧
    electionRationalCycleGet electionRationalCycleOne
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)))=0 := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))
  have member : 1∈key:=List.count_pos_iff.mp (by
    rw [unrestricted_profile_word_multiplicity,election_ring_pointed_ENTIRE_actual_fixed_private_none_adds_exactly_ONE_original_unit_cycle]
    omega)
  have nonempty : key≠[]:=by intro empty;rw [empty] at member;cases member
  refine ⟨nonempty,?_⟩
  change (if ([] : List Nat)=key then (1 : Rat) else 0)=0
  exact ite_eq_right (Ne.symm nonempty)

/-- Genuine original private-hole RAP source is the full ordinary BODY
coefficient on the SAME graph with its fixed private none, normalized
against the ORDINARY population. The factor c1+1 is DERIVED from full z. -/
theorem election_ring_pointed_ENTIRE_actual_original_RAP_private_HOLE_source_IS_FULL_fixed_unit_extension_coefficient
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionNetworkOriginalPABareSourceIndex true bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      (((actualPermutationNumericProfile vertices permutation).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionNetworkOriginalPABareSourceIndex false (bound+1))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))) := by
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  have hole:=election_PA_private_hole_ENTIRE_ALL_PHYSICAL_WHOLE_GRAPHS_literal_GRADED_DUAL_getter_EVERY_global_N vertices permutation bound
  rw [ite_eq_left within] at hole
  have full:=election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter
    (optionListing vertices) (protectedOptionLabels permutation) (bound+1) size
  simp only [electionNetworkOriginalPABareSourceIndex]
  change electionRationalCycleGet (electionOriginalPointedPASourceIndex bound) _=_
  rw [hole,←full]
  exact election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation _

/-- Genuine C/D/E bare private-hole source, including promotion's true
NO-UNIT pointed seed, is the ordinary P+ONE coefficient of the SAME
original graph on Option V. All three original classes are retained. -/
theorem election_ring_pointed_ENTIRE_actual_original_CDE_private_HOLE_source_IS_FULL_fixed_unit_extension_P_plus_ONE_coefficient
    (classTag : ElectionOriginalCDEParallelTag) {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionNetworkOriginalCDEBareSourceIndex classTag true bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      (((actualPermutationNumericProfile vertices permutation).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionRationalCycleAdd (bound+1)
          [electionNetworkOriginalCDEBareSourceIndex classTag false (bound+1),electionRationalCycleOne])
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  have keySize : key.sum≤bound+1:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact size
  have hole:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter classTag true vertices permutation bound within
  have full:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter classTag false
    (optionListing vertices) (protectedOptionLabels permutation) (bound+1) size
  have sameCount : (electionNetworkOriginalCDEBodyGraphListing classTag true vertices permutation).elements.length=
      (electionNetworkOriginalCDEBodyGraphListing classTag false (optionListing vertices) (protectedOptionLabels permutation)).elements.length:=rfl
  have firstUnique:=(election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded classTag false (bound+1)).1
  have uniques : ∀ table,table∈[electionNetworkOriginalCDEBareSourceIndex classTag false (bound+1),electionRationalCycleOne]→electionRationalCycleUnique table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact firstUnique
    · exact election_rational_cycle_ENTIRE_one_unique
  have added:=election_rational_cycle_ENTIRE_add_get (bound+1)
    [electionNetworkOriginalCDEBareSourceIndex classTag false (bound+1),electionRationalCycleOne] uniques key
  rw [ite_eq_left keySize] at added
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at added
  have unitZero:=(election_ring_pointed_ENTIRE_actual_OPTION_profile_WORD_is_NOT_EMPTY_and_source_ONE_getter_is_ZERO vertices permutation).2
  rw [unitZero,Rat.add_zero] at added
  rw [hole,added,full,←sameCount]
  exact election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation _

/-- EVERY actual original forward BODY character retains its full pointed
physical meaning. This is a proved graph/count coefficient identity at the
shifted cutoff, not an assumed derivative equation or a generic port model. -/
theorem election_ring_pointed_ENTIRE_ALL_original_RAP_C_E_private_HOLE_sources_ARE_exact_ordinary_GRAPH_fixed_unit_extension_coefficients
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat) (within : vertices.elements.length≤bound)
    (letter : ElectionRMTRingForwardLetter) :
    electionRationalCycleGet (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      (((actualPermutationNumericProfile vertices permutation).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1))
          (sortedMassList (1::unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))) := by
  rw [←election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension]
  rcases letter with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  · simpa only [electionRMTRingOriginalForwardBodyPrivateHoleSource,electionRMTRingOriginalForwardBodyCharacterSource,ite_true] using
      election_ring_pointed_ENTIRE_actual_original_RAP_private_HOLE_source_IS_FULL_fixed_unit_extension_coefficient vertices permutation bound within
  · simpa only [electionRMTRingOriginalForwardBodyPrivateHoleSource,electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using
      election_ring_pointed_ENTIRE_actual_original_CDE_private_HOLE_source_IS_FULL_fixed_unit_extension_P_plus_ONE_coefficient ⟨10,by simp⟩ vertices permutation bound within
  · simpa only [electionRMTRingOriginalForwardBodyPrivateHoleSource,electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using
      election_ring_pointed_ENTIRE_actual_original_CDE_private_HOLE_source_IS_FULL_fixed_unit_extension_P_plus_ONE_coefficient ⟨14,by simp⟩ vertices permutation bound within

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual fixed-private-hole coefficient of a complete ordinary source.
The extra fixed vertex belongs to the ORIGINAL graph; ordinary labels alone
supply this coefficient's centralizer. The real pointed loop is separate. -/
def electionRMTRingSourceFixedPrivateHoleCoefficient (ordinary : ElectionRationalCycleTable) (word : List Nat) : Rat :=
  ((word.count 1+1 : Nat) : Rat)*electionRationalCycleGet ordinary (sortedMassList (1::word))

theorem election_ring_pointed_ENTIRE_ALL_genuine_original_BODY_HOLE_getters_ARE_complete_fixed_private_hole_coefficients
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat) (within : vertices.elements.length≤bound)
    (letter : ElectionRMTRingForwardLetter) :
    electionRationalCycleGet (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      electionRMTRingSourceFixedPrivateHoleCoefficient (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  unfold electionRMTRingSourceFixedPrivateHoleCoefficient
  rw [unrestricted_profile_word_multiplicity]
  exact election_ring_pointed_ENTIRE_ALL_original_RAP_C_E_private_HOLE_sources_ARE_exact_ordinary_GRAPH_fixed_unit_extension_coefficients vertices permutation bound within letter

/-- Complete independent original proper block/R graph with an ACTUAL fixed
private none. This is a physical graph stock, before choosing a ring frame,
cyclic representative, private owner or either possible hole placement. -/
abbrev ElectionRMTOriginalFixedPrivateHoleGlobalR {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  ElectionRMTOriginalGlobalFixedMarkedR (optionListing vertices) (protectedOptionLabels permutation)

noncomputable def electionRMTOriginalFixedPrivateHoleGlobalRListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (ElectionRMTOriginalFixedPrivateHoleGlobalR vertices permutation) :=
  electionRMTOriginalGlobalFixedMarkedRListing (optionListing vertices) (protectedOptionLabels permutation)

/-- ENTIRE fixed-hole original graph/R population is the exact coefficient
kernel of the REAL complete ordinary raw SOURCE caller at cutoff N+1.
This proves its graph meaning, not yet equality to the POINTED cyclic loop. -/
theorem election_ring_pointed_ENTIRE_actual_RAW_SOURCE_CALLER_fixed_private_HOLE_coefficient_IS_FULL_original_GRAPH_R_hole_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound : Nat)
    (within : vertices.elements.length≤bound) (bodyWithin : bound+1≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller (bound+1) 1 (electionRMTRingRawVertexSourceStock (bound+1))
      (electionRMTRingRawBodySourceStore (bound+1) bodyBound)=some result ∧
      electionRMTRingSourceFixedPrivateHoleCoefficient result.fst
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        mkRat (finiteCardinality ⟨electionRMTOriginalFixedPrivateHoleGlobalRListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  obtain ⟨result,done,_,count⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_getter_IS_FULL_normalized_original_GLOBAL_R_GRAPH_count
    (optionListing vertices) (protectedOptionLabels permutation) (bound+1) bodyBound (Nat.zero_lt_succ _) bodyWithin size
  refine ⟨result,done,?_⟩
  unfold electionRMTRingSourceFixedPrivateHoleCoefficient
  rw [unrestricted_profile_word_multiplicity,←election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension,count]
  exact (election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation _).symm

/-- Final exact integer extraction of the complete independently counted
private-hole R kernel, for ALL original orders and containing cutoffs.
No floor is distributed among partial Phi traces or local hole choices. -/
theorem election_ring_pointed_ENTIRE_actual_RAW_SOURCE_CALLER_fixed_private_HOLE_coefficient_native_INTEGER_IS_ENTIRE_original_GRAPH_R_hole_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound : Nat)
    (within : vertices.elements.length≤bound) (bodyWithin : bound+1≤bodyBound) :
    ∃ result,electionAVSourceBlockRingCaller (bound+1) 1 (electionRMTRingRawVertexSourceStock (bound+1))
      (electionRMTRingRawBodySourceStore (bound+1) bodyBound)=some result ∧
      (electionRMTRingSourceFixedPrivateHoleCoefficient result.fst
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
        finiteCardinality ⟨electionRMTOriginalFixedPrivateHoleGlobalRListing vertices permutation⟩ := by
  obtain ⟨result,done,count⟩:=election_ring_pointed_ENTIRE_actual_RAW_SOURCE_CALLER_fixed_private_HOLE_coefficient_IS_FULL_original_GRAPH_R_hole_count
    vertices permutation bound bodyBound within bodyWithin
  refine ⟨result,done,?_⟩
  rw [count,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The real promoted pointed C/D/E source has no seed UNIT. Its
private hole belongs to the bare body, and genuine articulation Compose
attaches children only at the ordinary body vertices. -/
theorem election_ring_pointed_ENTIRE_actual_original_CDE_promoted_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE
    (classTag : ElectionOriginalCDEParallelTag) (bound : Nat) :
    ElectionAVNetworkWordSame (electionAVSourceOriginalCDEPromotedCycleDualCell classTag bound).snd
      (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex classTag true bound)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  intro observe
  have actual:=election_CDE_promotion_ENTIRE_BOTH_actual_literal_A_P_plus_ONE_AST_ALL_observations classTag true bound observe
  have added:=election_rational_cycle_ENTIRE_add_bounded_observation bound
    [electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex classTag true bound)
      (electionBlockTreeActualRootedArticulationSource bound),[]] (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact election_rational_cycle_ENTIRE_compose_bounded bound _ _
      · exact fun _ member=>False.elim (List.not_mem_nil member)) observe
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    electionRationalCycleObservation,Rat.add_zero] at added
  exact actual.trans added

/-- EVERY actual WHOLE-network forward pointed port is the genuine
private-hole bare BODY Compose. This includes RAP's actual graded-dual
product rule and C/E's zero seed derivative, without an assumed grammar. -/
theorem election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame ((electionAVNetworkGenuineDerived bound).promoted letter.val).snd
      (electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  rw [election_AV_network_genuine_ENTIRE_actual_snapshot_A_IS_protected_original_WHOLE_A_SOURCE]
  rcases letter with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  · intro observe
    have actual:=election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation true bound observe
    have composed:=election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation true bound observe
    simpa only [electionHeadOriginalADSourceCycleCell,electionAVSourceOriginalOneWayACycleDualCell,
      electionRMTRingOriginalForwardBodyPrivateHoleSource,ite_true,electionAVSourceDualColumn] using actual.trans composed.symm
  · simpa only [electionHeadOriginalADSourceCycleCell,electionRMTRingOriginalForwardBodyPrivateHoleSource,
      reduceCtorEq,ite_true,ite_false] using
      election_ring_pointed_ENTIRE_actual_original_CDE_promoted_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE ⟨10,by simp⟩ bound
  · simpa only [electionHeadOriginalADSourceCycleCell,electionRMTRingOriginalForwardBodyPrivateHoleSource,
      reduceCtorEq,ite_true,ite_false] using
      election_ring_pointed_ENTIRE_actual_original_CDE_promoted_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE ⟨14,by simp⟩ bound

/-- Complete BOTH-column interface consumed by the actual cyclic dual
transfer. The two columns retain their distinct original physical stocks;
no child is ever substituted at the bare body's protected private hole. -/
theorem election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_BOTH_SOURCE_columns_ARE_genuine_BARE_BODY_ARTICULATION_COMPOSE
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordDualSame ((electionAVNetworkGenuineDerived bound).promoted letter.val)
      (electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound)
         (electionBlockTreeActualRootedArticulationSource bound),
       electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
         (electionBlockTreeActualRootedArticulationSource bound)) :=
  ⟨election_ring_rooted_trace_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_ordinary_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter,
   election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter⟩

/-- The joined genuine pointed Compose counts the ENTIRE original
whole-network private-hole stock at every physical action/global cutoff,
including exact overflow ZERO. These are the protected original stocks. -/
theorem election_ring_pointed_ENTIRE_actual_WHOLE_NETWORK_BODY_HOLE_COMPOSE_getter_IS_FULL_original_PHYSICAL_GRAPH_count_EVERY_global_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (letter : ElectionRMTRingForwardLetter) :
    electionRationalCycleGet
      (electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
        (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if vertices.elements.length≤bound then
        mkRat ((electionHeadOriginalADWholeGraphPortListing true true letter.val vertices permutation).elements.length : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0 := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have same:=election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_HOLE_SOURCE_IS_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter
    (fun word=>if word=key then 1 else 0)
  rw [election_AV_network_genuine_ENTIRE_actual_snapshot_A_IS_protected_original_WHOLE_A_SOURCE] at same
  have unique:=(election_head_hole_profile_ENTIRE_ALL_literal_AD_BOTH_SOURCE_unique_ordered true true letter.val bound).1
  change electionRationalCycleUnique (electionHeadOriginalADSourceCycleCell true letter.val bound).snd at unique
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at same
  exact same.symm.trans (election_head_body_port_ENTIRE_BOTH_ALL_original_AD_WHOLE_GRAPH_SOURCE_getter_EVERY_physical_action_global_N true true letter.val vertices permutation bound)

/-- Only the complete joined coefficient is converted to an integer.
This is the original whole-network BODY hole count, not yet the ring's
pointed output or its additional boundary-hole contribution. -/
theorem election_ring_pointed_ENTIRE_actual_WHOLE_NETWORK_BODY_HOLE_COMPOSE_native_INTEGER_IS_FULL_original_PHYSICAL_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) (letter : ElectionRMTRingForwardLetter) :
    (electionRationalCycleGet
      (electionRationalCycleCompose bound (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
        (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      (electionHeadOriginalADWholeGraphPortListing true true letter.val vertices permutation).elements.length := by
  rw [election_ring_pointed_ENTIRE_actual_WHOLE_NETWORK_BODY_HOLE_COMPOSE_getter_IS_FULL_original_PHYSICAL_GRAPH_count_EVERY_global_N,
    ite_eq_left within,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact finite-word private-hole observation. One actual fixed unit
is removed, and the ordinary physical cutoff is applied afterwards. -/
def electionRMTRingPrivateHoleWordObservation (bound : Nat) (observe : List Nat→Rat) (word : List Nat) : Rat :=
  if (word.erase 1).sum≤bound then
    (word.count 1 : Rat)*observe (sortedMassList (word.erase 1)) else 0

def electionRMTRingPrivateHoleObservation (bound : Nat) (table : ElectionRationalCycleTable) (observe : List Nat→Rat) : Rat :=
  electionRationalCycleObservation table (electionRMTRingPrivateHoleWordObservation bound observe)

theorem election_ring_pointed_ENTIRE_sorted_word_IS_invariant_under_original_WORD_permutation
    (first last : List Nat) (same : first.Perm last) : sortedMassList first=sortedMassList last := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
  funext length
  rw [(sorted_mass_list_permutation _).count_eq,(sorted_mass_list_permutation _).count_eq]
  exact same.count_eq length

theorem election_ring_pointed_ENTIRE_removing_actual_unit_decreases_FULL_word_weight_by_ONE
    (word : List Nat) (unit : 1∈word) : (word.erase 1).sum+1=word.sum := by
  have total:=(List.perm_cons_erase unit).sum_nat
  simp only [List.sum_cons] at total
  omega

theorem election_ring_pointed_ENTIRE_actual_UNIT_erasure_of_CAUCHY_WORD_is_left_physical_hole
    (first last : List Nat) (unit : 1∈first) :
    sortedMassList ((sortedMassList (first++last)).erase 1)=sortedMassList (first.erase 1++last) := by
  have same:=election_ring_pointed_ENTIRE_sorted_word_IS_invariant_under_original_WORD_permutation
    _ _ ((sorted_mass_list_permutation (first++last)).erase 1)
  rw [List.erase_append_left last unit] at same
  exact same

theorem election_ring_pointed_ENTIRE_sorted_CAUCHY_WORD_retains_same_FULL_physical_letters
    (first last : List Nat) :
    sortedMassList (sortedMassList first++last)=sortedMassList (first++last) := by
  exact election_ring_pointed_ENTIRE_sorted_word_IS_invariant_under_original_WORD_permutation _ _
    ((sorted_mass_list_permutation first).append_right last)

/-- Actual left-factor hole contribution with the full N+1 to N shift.
There is no truncation or positivity premise on either original word. -/
theorem election_ring_pointed_ENTIRE_actual_left_CAUCHY_HOLE_observation_has_exact_shifted_cutoff
    (bound : Nat) (first last : List Nat) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleWordObservation bound
      (fun rest=>if rest.sum+last.sum≤bound then observe (sortedMassList (rest++last)) else 0) first=
      if first.sum+last.sum≤bound+1 then
        (first.count 1 : Rat)*observe (sortedMassList ((sortedMassList (first++last)).erase 1)) else 0 := by
  by_cases unit : 1∈first
  · have total:=election_ring_pointed_ENTIRE_removing_actual_unit_decreases_FULL_word_weight_by_ONE first unit
    have key:=election_ring_pointed_ENTIRE_actual_UNIT_erasure_of_CAUCHY_WORD_is_left_physical_hole first last unit
    simp only [electionRMTRingPrivateHoleWordObservation]
    rw [sorted_mass_list_total,election_ring_pointed_ENTIRE_sorted_CAUCHY_WORD_retains_same_FULL_physical_letters]
    by_cases fits : first.sum+last.sum≤bound+1
    · have prefixFits : (first.erase 1).sum≤bound:=by omega
      have joint : (first.erase 1).sum+last.sum≤bound:=by omega
      rw [ite_eq_left prefixFits,ite_eq_left joint,ite_eq_left fits,key]
    · have joint : ¬((first.erase 1).sum+last.sum≤bound):=by omega
      simp only [ite_eq_right joint,ite_eq_right fits,Rat.mul_zero,ite_self]
  · have zero : first.count 1=0:=List.count_eq_zero.mpr unit
    simp only [electionRMTRingPrivateHoleWordObservation,zero,Rat.natCast_ofNat,Rat.zero_mul,ite_self]

/-- Exact word-level product rule: the protected physical hole lies in
ONE of the actual factors. The complete coefficient retains both cases. -/
theorem election_ring_pointed_ENTIRE_actual_CAUCHY_WORD_HOLE_product_rule_with_FULL_shifted_cutoff
    (bound : Nat) (first last : List Nat) (observe : List Nat→Rat) :
    (if first.sum+last.sum≤bound+1 then
      electionRMTRingPrivateHoleWordObservation bound observe (sortedMassList (first++last)) else 0)=
    electionRMTRingPrivateHoleWordObservation bound
      (fun rest=>if rest.sum+last.sum≤bound then observe (sortedMassList (rest++last)) else 0) first+
    electionRMTRingPrivateHoleWordObservation bound
      (fun rest=>if first.sum+rest.sum≤bound then observe (sortedMassList (first++rest)) else 0) last := by
  rw [election_ring_pointed_ENTIRE_actual_left_CAUCHY_HOLE_observation_has_exact_shifted_cutoff]
  have right:=election_ring_pointed_ENTIRE_actual_left_CAUCHY_HOLE_observation_has_exact_shifted_cutoff bound last first observe
  have sameObs : (fun rest : List Nat=>if first.sum+rest.sum≤bound then observe (sortedMassList (first++rest)) else 0)=
      (fun rest : List Nat=>if rest.sum+first.sum≤bound then observe (sortedMassList (rest++first)) else 0) := by
    funext rest
    rw [Nat.add_comm,election_sorted_cycle_ENTIRE_concat_comm]
  rw [sameObs,right,Nat.add_comm last.sum first.sum,election_sorted_cycle_ENTIRE_concat_comm last first]
  by_cases fits : first.sum+last.sum≤bound+1
  · simp only [ite_eq_left fits]
    by_cases unit : 1∈sortedMassList (first++last)
    · have mass:=election_ring_pointed_ENTIRE_removing_actual_unit_decreases_FULL_word_weight_by_ONE _ unit
      rw [sorted_mass_list_total,List.sum_append] at mass
      have left : ((sortedMassList (first++last)).erase 1).sum≤bound:=by omega
      rw [electionRMTRingPrivateHoleWordObservation,ite_eq_left left,
        (sorted_mass_list_permutation _).count_eq,List.count_append,Rat.natCast_add,Rat.add_mul]
    · have zero : (sortedMassList (first++last)).count 1=0:=List.count_eq_zero.mpr unit
      have counts : first.count 1=0 ∧ last.count 1=0:=by
        rw [(sorted_mass_list_permutation _).count_eq,List.count_append] at zero
        omega
      simp only [electionRMTRingPrivateHoleWordObservation,zero,counts.1,counts.2,Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add,ite_self]
  · simp only [ite_eq_right fits,Rat.zero_add]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_private_HOLE_word_observation_ignores_only_true_above_N_plus_ONE_tail
    (bound : Nat) (observe : List Nat→Rat) (word : List Nat) :
    (if word.sum≤bound+1 then electionRMTRingPrivateHoleWordObservation bound observe word else 0)=
      electionRMTRingPrivateHoleWordObservation bound observe word := by
  by_cases unit : 1∈word
  · have mass:=election_ring_pointed_ENTIRE_removing_actual_unit_decreases_FULL_word_weight_by_ONE word unit
    by_cases fits : word.sum≤bound+1
    · exact ite_eq_left fits
    · have absent : ¬((word.erase 1).sum≤bound):=by omega
      simp only [ite_eq_right fits,electionRMTRingPrivateHoleWordObservation,ite_eq_right absent]
  · have zero : word.count 1=0:=List.count_eq_zero.mpr unit
    simp only [electionRMTRingPrivateHoleWordObservation,zero,Rat.natCast_ofNat,Rat.zero_mul,ite_self]

theorem election_ring_pointed_ENTIRE_private_HOLE_observation_keeps_FULL_original_N_cutoff
    (bound : Nat) (table : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound table (fun word=>if word.sum≤bound then observe word else 0)=
      electionRMTRingPrivateHoleObservation bound table observe := by
  apply congrArg (electionRationalCycleObservation table)
  funext word
  simp only [electionRMTRingPrivateHoleWordObservation,sorted_mass_list_total]
  by_cases fits : (word.erase 1).sum≤bound
  · simp only [ite_eq_left fits]
  · simp only [ite_eq_right fits]

theorem election_ring_pointed_ENTIRE_private_HOLE_word_observation_commutes_with_FULL_source_observation
    (bound : Nat) (table : ElectionRationalCycleTable) (observe : List Nat→List Nat→Rat) (word : List Nat) :
    electionRMTRingPrivateHoleWordObservation bound
      (fun rest=>electionRationalCycleObservation table (observe rest)) word=
      electionRationalCycleObservation table
        (fun key=>electionRMTRingPrivateHoleWordObservation bound (fun rest=>observe rest key) word) := by
  simp only [electionRMTRingPrivateHoleWordObservation]
  by_cases fits : (word.erase 1).sum≤bound
  · simp only [ite_eq_left fits,election_rational_cycle_ENTIRE_observation_scalar]
  · simp only [ite_eq_right fits,election_rational_cycle_ENTIRE_observation_zero]

/-- Full Cauchy sum, with BOTH actual physical hole contributions.
Every dictionary item, collision, zero and degree guard is retained. -/
theorem election_ring_pointed_ENTIRE_FULL_SOURCE_CAUCHY_private_HOLE_product_rule_with_shifted_cutoff
    (bound : Nat) (first last : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound (electionRationalCycleMul (bound+1) first last) observe=
      electionRMTRingPrivateHoleObservation bound first
        (fun p=>electionRationalCycleObservation last (fun q=>if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0))+
      electionRationalCycleObservation first (fun p=>electionRMTRingPrivateHoleObservation bound last
        (fun q=>if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)) := by
  unfold electionRMTRingPrivateHoleObservation
  rw [election_rational_cycle_ENTIRE_mul_observation,←election_rational_cycle_ENTIRE_observation_add]
  apply congrArg (electionRationalCycleObservation first)
  funext p
  rw [election_ring_pointed_ENTIRE_private_HOLE_word_observation_commutes_with_FULL_source_observation,
    ←election_rational_cycle_ENTIRE_observation_add]
  apply congrArg (electionRationalCycleObservation last)
  funext q
  exact election_ring_pointed_ENTIRE_actual_CAUCHY_WORD_HOLE_product_rule_with_FULL_shifted_cutoff bound p q observe

/-- Symmetric form used by the TWO real graded-dual multiplication
terms. Hole placement is exclusive; no division or rounding is local. -/
theorem election_ring_pointed_ENTIRE_FULL_SOURCE_CAUCHY_private_HOLE_product_rule_BOTH_real_dual_terms
    (bound : Nat) (first last : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound (electionRationalCycleMul (bound+1) first last) observe=
      electionRMTRingPrivateHoleObservation bound first
        (fun p=>electionRationalCycleObservation last (fun q=>if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0))+
      electionRMTRingPrivateHoleObservation bound last
        (fun q=>electionRationalCycleObservation first (fun p=>if q.sum+p.sum≤bound then observe (sortedMassList (q++p)) else 0)) := by
  rw [election_ring_pointed_ENTIRE_FULL_SOURCE_CAUCHY_private_HOLE_product_rule_with_shifted_cutoff]
  apply congrArg (fun value=>electionRMTRingPrivateHoleObservation bound first
    (fun p=>electionRationalCycleObservation last (fun q=>if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0))+value)
  unfold electionRMTRingPrivateHoleObservation
  rw [election_rational_cycle_ENTIRE_observation_exchange]
  apply congrArg (electionRationalCycleObservation last)
  funext q
  rw [←election_ring_pointed_ENTIRE_private_HOLE_word_observation_commutes_with_FULL_source_observation]
  apply congrArg (fun obs=>electionRMTRingPrivateHoleWordObservation bound obs q)
  funext rest
  apply congrArg (electionRationalCycleObservation first)
  funext p
  rw [Nat.add_comm,election_sorted_cycle_ENTIRE_concat_comm]

theorem election_ring_pointed_ENTIRE_actual_SOURCE_SCALE_preserves_FULL_private_HOLE_observation
    (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound (electionRationalCycleScale (bound+1) table scalar) observe=
      scalar*electionRMTRingPrivateHoleObservation bound table observe := by
  unfold electionRMTRingPrivateHoleObservation
  rw [election_rational_cycle_ENTIRE_scale_observation]
  apply congrArg (fun value=>scalar*value)
  apply congrArg (electionRationalCycleObservation table)
  funext word
  exact election_ring_pointed_ENTIRE_private_HOLE_word_observation_ignores_only_true_above_N_plus_ONE_tail bound observe word

theorem election_ring_pointed_ENTIRE_actual_SOURCE_ADD_preserves_FULL_private_HOLE_observation
    (bound : Nat) (tables : List ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound (electionRationalCycleAdd (bound+1) tables) observe=
      (tables.map (fun table=>electionRMTRingPrivateHoleObservation bound table observe)).sum := by
  unfold electionRMTRingPrivateHoleObservation
  rw [election_rational_cycle_ENTIRE_add_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro table _
  apply congrArg (electionRationalCycleObservation table)
  funext word
  exact election_ring_pointed_ENTIRE_private_HOLE_word_observation_ignores_only_true_above_N_plus_ONE_tail bound observe word

theorem election_ring_pointed_ENTIRE_actual_SOURCE_ONE_has_ZERO_private_HOLE_observation
    (bound : Nat) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound electionRationalCycleOne observe=0 := by
  change 1*(if 0≤bound then (0 : Rat)*observe (sortedMassList []) else 0)+0=0
  simp only [Nat.zero_le,ite_true,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]

theorem election_ring_pointed_ENTIRE_actual_private_HOLE_observation_is_linear_on_COMPLETE_output
    (bound : Nat) (table : ElectionRationalCycleTable) (first last : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound table (fun word=>first word+last word)=
      electionRMTRingPrivateHoleObservation bound table first+electionRMTRingPrivateHoleObservation bound table last := by
  unfold electionRMTRingPrivateHoleObservation
  rw [←election_rational_cycle_ENTIRE_observation_add]
  apply congrArg (electionRationalCycleObservation table)
  funext word
  simp only [electionRMTRingPrivateHoleWordObservation]
  split
  · exact Rat.mul_add _ _ _
  · exact (Rat.zero_add _).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH genuine columns against ONE complete ordinary source at N+1.
The first keeps degree at most N; the second removes one actual fixed unit. -/
def ElectionRMTRingFixedPrivateHoleDualModels (bound : Nat) (actual : ElectionAVSourceCycleDual)
    (original : ElectionRationalCycleTable) : Prop :=
  (∀ observe,electionRationalCycleObservation actual.fst observe=
    electionRationalCycleObservation original (fun word=>if word.sum≤bound then observe word else 0)) ∧
  (∀ observe,electionRationalCycleObservation actual.snd observe=
    electionRMTRingPrivateHoleObservation bound original observe)

theorem election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_ADD_keeps_ALL_terms
    (bound : Nat) (tables : List ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleAdd (bound+1) tables)
      (fun word=>if word.sum≤bound then observe word else 0)=
      (tables.map (fun table=>electionRationalCycleObservation table (fun word=>if word.sum≤bound then observe word else 0))).sum := by
  rw [election_rational_cycle_ENTIRE_add_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro table _
  apply congrArg (electionRationalCycleObservation table)
  funext word
  by_cases fits : word.sum≤bound
  · have high : word.sum≤bound+1:=by omega
    simp only [ite_eq_left fits,ite_eq_left high]
  · split <;> rfl

theorem election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_SCALE_keeps_ALL_terms
    (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleScale (bound+1) table scalar)
      (fun word=>if word.sum≤bound then observe word else 0)=
      scalar*electionRationalCycleObservation table (fun word=>if word.sum≤bound then observe word else 0) := by
  rw [election_rational_cycle_ENTIRE_scale_observation]
  apply congrArg (fun value=>scalar*value)
  apply congrArg (electionRationalCycleObservation table)
  funext word
  by_cases fits : word.sum≤bound
  · have high : word.sum≤bound+1:=by omega
    simp only [ite_eq_left fits,ite_eq_left high]
  · split <;> rfl

/-- Complete ordinary low-cutoff product obtained from the actual high
source. The output guard, rather than a finite-prefix agreement, removes tails. -/
theorem election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_CAUCHY_keeps_ALL_terms
    (bound : Nat) (a b : ElectionAVSourceCycleDual) (first last : ElectionRationalCycleTable)
    (left : ElectionRMTRingFixedPrivateHoleDualModels bound a first)
    (right : ElectionRMTRingFixedPrivateHoleDualModels bound b last) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound a.fst b.fst) observe=
      electionRationalCycleObservation (electionRationalCycleMul (bound+1) first last)
        (fun word=>if word.sum≤bound then observe word else 0) := by
  rw [election_rational_cycle_ENTIRE_mul_observation,election_rational_cycle_ENTIRE_mul_observation,left.1]
  apply congrArg (electionRationalCycleObservation first)
  funext p
  rw [right.1,←election_rational_cycle_ENTIRE_observation_ite]
  apply congrArg (electionRationalCycleObservation last)
  funext q
  simp only [sorted_mass_list_total,List.sum_append]
  by_cases fits : p.sum+q.sum≤bound
  · have pFits : p.sum≤bound:=by omega
    have qFits : q.sum≤bound:=by omega
    have high : p.sum+q.sum≤bound+1:=by omega
    simp only [ite_eq_left fits,ite_eq_left pFits,ite_eq_left qFits,ite_eq_left high]
  · simp only [ite_eq_right fits,ite_self]

/-- ONE of the two actual low graded-dual products has the full source
meaning of its physical hole factor times the other ordinary factor. -/
theorem election_ring_pointed_ENTIRE_actual_low_HOLE_times_ordinary_CAUCHY_term_has_FULL_original_source_meaning
    (bound : Nat) (a b : ElectionAVSourceCycleDual) (first last : ElectionRationalCycleTable)
    (left : ElectionRMTRingFixedPrivateHoleDualModels bound a first)
    (right : ElectionRMTRingFixedPrivateHoleDualModels bound b last) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound a.snd b.fst) observe=
      electionRMTRingPrivateHoleObservation bound first
        (fun p=>electionRationalCycleObservation last (fun q=>if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)) := by
  rw [election_rational_cycle_ENTIRE_mul_observation,left.2]
  apply congrArg (fun obs=>electionRMTRingPrivateHoleObservation bound first obs)
  funext p
  rw [right.1]
  apply congrArg (electionRationalCycleObservation last)
  funext q
  by_cases fits : p.sum+q.sum≤bound
  · have qFits : q.sum≤bound:=by omega
    simp only [ite_eq_left fits,ite_eq_left qFits]
  · simp only [ite_eq_right fits,ite_self]

/-- ALL FIVE actual dual operations preserve the complete fixed-private-
hole source semantics at the shifted cutoff. This is a derived relation,
with no graph grammar, requested count, or unproved differentiation principle as premise. -/
theorem election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source
    (bound : Nat) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound) (electionRMTRingBodySourceTableOps (bound+1))
      (ElectionRMTRingFixedPrivateHoleDualModels bound) := by
  refine ⟨⟨(fun _=>rfl),(fun _=>rfl)⟩,?_,?_,?_,?_⟩
  · constructor
    · intro observe
      change 1*observe []+0=1*(if 0≤bound then observe [] else 0)+0
      rw [ite_eq_left (Nat.zero_le bound)]
    · intro observe
      exact (election_ring_pointed_ENTIRE_actual_SOURCE_ONE_has_ZERO_private_HOLE_observation bound observe).symm
  · intro a b xs ys first related
    have all:=ElectionAVNetworkRelatedLists.cons first related
    have ordinary (us : List ElectionAVSourceCycleDual) (vs : List ElectionRationalCycleTable)
        (rows : ElectionAVNetworkRelatedLists (ElectionRMTRingFixedPrivateHoleDualModels bound) us vs) (observe : List Nat→Rat) :
        (us.map (fun item=>electionRationalCycleObservation item.fst (fun word=>if word.sum≤bound then observe word else 0))).sum=
        (vs.map (fun table=>electionRationalCycleObservation table (fun word=>if word.sum≤bound then observe word else 0))).sum := by
      induction rows with
      | nil=>rfl
      | cons head tail ih=>
        simp only [List.map_cons,List.sum_cons]
        rw [head.1,ih]
        apply congrArg (fun value=>value+_)
        apply congrArg (electionRationalCycleObservation _)
        funext word
        by_cases fits : word.sum≤bound <;> simp_all
    have pointed (us : List ElectionAVSourceCycleDual) (vs : List ElectionRationalCycleTable)
        (rows : ElectionAVNetworkRelatedLists (ElectionRMTRingFixedPrivateHoleDualModels bound) us vs) (observe : List Nat→Rat) :
        (us.map (fun item=>electionRationalCycleObservation item.snd (fun word=>if word.sum≤bound then observe word else 0))).sum=
        (vs.map (fun table=>electionRMTRingPrivateHoleObservation bound table observe)).sum := by
      induction rows with
      | nil=>rfl
      | cons head tail ih=>
        simp only [List.map_cons,List.sum_cons]
        rw [head.2,election_ring_pointed_ENTIRE_private_HOLE_observation_keeps_FULL_original_N_cutoff,ih]
    constructor
    · intro observe
      dsimp only [electionRMTRingBodySourceTableOps]
      change electionRationalCycleObservation (electionRationalCycleAdd bound (a.fst::xs.map Prod.fst)) observe=_
      rw [election_rational_cycle_ENTIRE_add_observation,election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_ADD_keeps_ALL_terms]
      simpa only [List.map_cons,List.map_map,Function.comp_def] using ordinary _ _ all observe
    · intro observe
      dsimp only [electionRMTRingBodySourceTableOps]
      change electionRationalCycleObservation (electionRationalCycleAdd bound (a.snd::xs.map Prod.snd)) observe=_
      rw [election_rational_cycle_ENTIRE_add_observation,election_ring_pointed_ENTIRE_actual_SOURCE_ADD_preserves_FULL_private_HOLE_observation]
      simpa only [List.map_cons,List.map_map,Function.comp_def] using pointed _ _ all observe
  · intro a b same scalar
    constructor
    · intro observe
      dsimp only [electionRMTRingBodySourceTableOps]
      change electionRationalCycleObservation (electionRationalCycleScale bound a.fst scalar) observe=_
      rw [election_rational_cycle_ENTIRE_scale_observation,same.1,
        election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_SCALE_keeps_ALL_terms]
      apply congrArg (fun value=>scalar*value)
      apply congrArg (electionRationalCycleObservation b)
      funext word
      by_cases fits : word.sum≤bound <;> simp_all
    · intro observe
      dsimp only [electionRMTRingBodySourceTableOps]
      change electionRationalCycleObservation (electionRationalCycleScale bound a.snd scalar) observe=_
      rw [election_rational_cycle_ENTIRE_scale_observation,same.2,
        election_ring_pointed_ENTIRE_private_HOLE_observation_keeps_FULL_original_N_cutoff,
        election_ring_pointed_ENTIRE_actual_SOURCE_SCALE_preserves_FULL_private_HOLE_observation]
  · intro a b c d first second
    constructor
    · exact election_ring_pointed_ENTIRE_original_N_projection_of_actual_SOURCE_CAUCHY_keeps_ALL_terms bound a b c d first second
    · intro observe
      dsimp only [electionRMTRingBodySourceTableOps]
      change electionRationalCycleObservation (electionRationalCycleAdd bound
        [electionRationalCycleMul bound a.snd b.fst,electionRationalCycleMul bound a.fst b.snd]) observe=_
      rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ (by
        intro table member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl <;> exact election_rational_cycle_ENTIRE_clean_bounded bound _)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [election_rational_cycle_ENTIRE_mul_comm_observation bound a.fst b.snd,
        election_ring_pointed_ENTIRE_actual_low_HOLE_times_ordinary_CAUCHY_term_has_FULL_original_source_meaning bound a b c d first second,
        election_ring_pointed_ENTIRE_actual_low_HOLE_times_ordinary_CAUCHY_term_has_FULL_original_source_meaning bound b a d c second first,
        election_ring_pointed_ENTIRE_FULL_SOURCE_CAUCHY_private_HOLE_product_rule_BOTH_real_dual_terms]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete finite source representation of removal of ONE fixed unit.
It uses the existing literal Add/accumulate/cleanup, including collisions. -/
def electionRMTRingFixedPrivateHoleSource (bound : Nat) (original : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound (original.map (fun entry=>
    [(sortedMassList (entry.fst.erase 1),entry.snd*(entry.fst.count 1 : Rat))]))

theorem election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation
    (bound : Nat) (original : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingFixedPrivateHoleSource bound original) observe=
      electionRMTRingPrivateHoleObservation bound original observe := by
  rw [electionRMTRingFixedPrivateHoleSource,election_rational_cycle_ENTIRE_add_observation,List.map_map]
  unfold electionRMTRingPrivateHoleObservation electionRationalCycleObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sorted_mass_list_total,Rat.add_zero,
    electionRMTRingPrivateHoleWordObservation]
  by_cases fits : (entry.fst.erase 1).sum≤bound
  · simp only [ite_eq_left fits,Rat.mul_assoc]
  · simp only [ite_eq_right fits,Rat.mul_zero]

theorem election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet
    (bound : Nat) (original : ElectionRationalCycleTable) (positive : ElectionRationalCyclePositiveKeys original) :
    ElectionAVNetworkCycleTableCanonical bound (electionRMTRingFixedPrivateHoleSource bound original) := by
  unfold electionRMTRingFixedPrivateHoleSource
  refine ⟨election_rational_cycle_ENTIRE_add_unique _ _,?_,?_,election_rational_cycle_ENTIRE_clean_bounded _ _⟩
  · apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    obtain ⟨entry,_,rfl⟩:=List.mem_map.mp member
    intro item member
    have same:=List.mem_singleton.mp member
    subst item
    exact sorted_mass_list_ordered _
  · apply election_rational_cycle_ENTIRE_add_positive_keys
    intro table member
    obtain ⟨entry,present,rfl⟩:=List.mem_map.mp member
    intro item member length inside
    have same:=List.mem_singleton.mp member
    subst item
    exact positive entry present length (List.mem_of_mem_erase ((sorted_mass_list_permutation _).mem_iff.mp inside))

/-- Sorted actual words reconstruct uniquely after removing ONE
present unit. This records the complete original word, not just its mass. -/
theorem election_ring_pointed_ENTIRE_original_sorted_WORD_reconstructs_from_its_actual_fixed_UNIT_removal
    (word : List Nat) (ordered : word.Pairwise (·≤·)) (unit : 1∈word) :
    sortedMassList (1::sortedMassList (word.erase 1))=word := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) ordered
  funext length
  rw [(sorted_mass_list_permutation _).count_eq]
  have same:=(List.perm_cons_erase unit).count_eq length
  simpa only [List.count_cons,(sorted_mass_list_permutation _).count_eq] using same.symm

theorem election_ring_pointed_ENTIRE_actual_sorted_UNIT_extension_removes_to_SAME_original_WORD
    (word : List Nat) (ordered : word.Pairwise (·≤·)) :
    sortedMassList ((sortedMassList (1::word)).erase 1)=word := by
  have same:=election_ring_pointed_ENTIRE_sorted_word_IS_invariant_under_original_WORD_permutation
    _ _ ((sorted_mass_list_permutation (1::word)).erase 1)
  rw [List.erase_cons_head] at same
  apply same.trans
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) ordered
  funext length
  exact (sorted_mass_list_permutation _).count_eq length

theorem election_ring_pointed_ENTIRE_private_HOLE_basis_observation_IS_exact_FULL_unit_extension_coefficient
    (bound : Nat) (key word : List Nat) (keyOrdered : key.Pairwise (·≤·))
    (wordOrdered : word.Pairwise (·≤·)) (within : key.sum≤bound) :
    electionRMTRingPrivateHoleWordObservation bound (fun rest=>if rest=key then 1 else 0) word=
      ((key.count 1+1 : Nat) : Rat)*(if word=sortedMassList (1::key) then 1 else 0) := by
  by_cases same : word=sortedMassList (1::key)
  · subst word
    have unit : 1∈sortedMassList (1::key):=(sorted_mass_list_permutation _).mem_iff.mpr (by simp)
    have remove:=election_ring_pointed_ENTIRE_actual_sorted_UNIT_extension_removes_to_SAME_original_WORD key keyOrdered
    have size : ((sortedMassList (1::key)).erase 1).sum≤bound:=by
      have total:=congrArg List.sum remove
      rw [sorted_mass_list_total] at total
      omega
    simp only [electionRMTRingPrivateHoleWordObservation,ite_eq_left size,remove,ite_true,Rat.mul_one,
      (sorted_mass_list_permutation _).count_eq,List.count_cons,beq_self_eq_true,ite_true]
  · rw [ite_eq_right same,Rat.mul_zero]
    by_cases unit : 1∈word
    · have different : sortedMassList (word.erase 1)≠key:=by
        intro erased
        have reconstruct:=election_ring_pointed_ENTIRE_original_sorted_WORD_reconstructs_from_its_actual_fixed_UNIT_removal word wordOrdered unit
        rw [erased] at reconstruct
        exact same reconstruct.symm
      simp only [electionRMTRingPrivateHoleWordObservation,ite_eq_right different,Rat.mul_zero,ite_self]
    · have zero : word.count 1=0:=List.count_eq_zero.mpr unit
      simp only [electionRMTRingPrivateHoleWordObservation,zero,Rat.natCast_ofNat,Rat.zero_mul,ite_self]

/-- FULL canonical dictionary getter equals the graph-derived unit
extension kernel, for EVERY ordered key/containing cutoff. -/
theorem election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient
    (bound : Nat) (original : ElectionRationalCycleTable) (unique : electionRationalCycleUnique original)
    (ordered : ElectionRationalCycleOrdered original) (key : List Nat) (keyOrdered : key.Pairwise (·≤·))
    (within : key.sum≤bound) :
    electionRationalCycleGet (electionRMTRingFixedPrivateHoleSource bound original) key=
      electionRMTRingSourceFixedPrivateHoleCoefficient original key := by
  have derivativeUnique : electionRationalCycleUnique (electionRMTRingFixedPrivateHoleSource bound original):=
    election_rational_cycle_ENTIRE_add_unique _ _
  rw [←election_rational_cycle_ENTIRE_observation_actual_get _ derivativeUnique,
    election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation]
  unfold electionRMTRingPrivateHoleObservation electionRMTRingSourceFixedPrivateHoleCoefficient
  rw [←election_rational_cycle_ENTIRE_observation_actual_get original unique,
    ←election_rational_cycle_ENTIRE_observation_scalar]
  unfold electionRationalCycleObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  rw [election_ring_pointed_ENTIRE_private_HOLE_basis_observation_IS_exact_FULL_unit_extension_coefficient bound key entry.fst keyOrdered (ordered entry member) within]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_ALL_original_BARE_BODY_private_HOLE_sources_have_complete_alphabet
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkCycleTableCanonical bound (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound) := by
  rcases letter with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  all_goals simp only [electionRMTRingOriginalForwardBodyPrivateHoleSource,reduceCtorEq,ite_true,ite_false]
  · exact election_network_PA_compose_ENTIRE_BOTH_literal_BARE_SOURCE_dictionary_PROPERTIES true bound
  · exact election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨10,by simp⟩ true bound
  · exact election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨14,by simp⟩ true bound

/-- The ALL-WORD original private-hole BODY source is derived from the
complete physical graph coefficient theorem, not supplied as a derivative
assumption. Source alphabets supply every overflow/default/empty key. -/
theorem election_ring_pointed_ENTIRE_ALL_genuine_original_BARE_BODY_HOLE_sources_ARE_FULL_fixed_UNIT_derivative_at_ALL_WORDS
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame (electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)
      (electionRMTRingFixedPrivateHoleSource bound (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1))) := by
  have low:=election_ring_pointed_ENTIRE_ALL_original_BARE_BODY_private_HOLE_sources_have_complete_alphabet bound letter
  have high:=election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet (bound+1) letter
  have derivative:=election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound _ high.2.2.1
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ low.1 derivative.1 low.2.1 derivative.2.1
    low.2.2.1 derivative.2.2.1 low.2.2.2 derivative.2.2.2
  intro profile within
  rw [election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient
    bound _ high.1 high.2.1 _ (ggf_profile_word_ordered profile) (by rw [unrestricted_profile_word_weight];exact within)]
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  have fits : vertices.elements.length≤bound:=by rw [numeric_cycle_profile_vertex_weight];exact within
  have inventory : (actualPermutationNumericProfile vertices permutation).multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  have physical:=election_ring_pointed_ENTIRE_ALL_genuine_original_BODY_HOLE_getters_ARE_complete_fixed_private_hole_coefficients vertices permutation bound fits letter
  rw [ggf_profile_word_inventory_equal _ _ inventory] at physical
  exact physical

/-- Actual genuine bare input at the source cutoff, using the SAME
ordinary Adams specialization as the protected raw SOURCE caller and
its independently proved original physical private-hole column. -/
noncomputable def electionRMTRingGenuinePrivateHoleBodyDual (bound : Nat) (letter : ElectionRMTRingForwardLetter) : ElectionAVSourceCycleDual :=
  (electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1)) 1,
    electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound)

theorem election_ring_pointed_ENTIRE_actual_genuine_BARE_BODY_BOTH_input_columns_have_FULL_original_fixed_HOLE_semantics
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMTRingGenuinePrivateHoleBodyDual bound letter)
      (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1)) := by
  constructor
  · intro observe
    change electionRationalCycleObservation (electionRationalCycleAdams bound _ 1) observe=_
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    simp only [Nat.mul_one,electionPowerSumAdamsKey]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    change (if word.sum≤bound then observe (word.map id) else 0)=_
    rw [List.map_id]
  · intro observe
    exact (election_ring_pointed_ENTIRE_ALL_genuine_original_BARE_BODY_HOLE_sources_ARE_FULL_fixed_UNIT_derivative_at_ALL_WORDS bound letter observe).trans
      (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound _ observe)

/-- Real XD=(p1,ONE): a boundary hole removes the boundary's actual
fixed vertex. The source caller's positive cutoff is retained explicitly. -/
theorem election_ring_pointed_ENTIRE_actual_raw_XD_BOTH_columns_have_FULL_original_boundary_HOLE_semantics
    (bound : Nat) (positive : 0<bound) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1) := by
  constructor
  · intro observe
    change 1*observe [1]+0=1*(if 1+0≤bound then observe [1] else 0)+0
    rw [ite_eq_left (show 1+0≤bound by omega)]
  · intro observe
    change 1*observe []+0=1*(if 0≤bound then (1 : Rat)*observe (sortedMassList []) else 0)+0
    simp only [ite_eq_left (Nat.zero_le bound),Rat.one_mul]
    have empty : sortedMassList []=[]:=List.Perm.eq_nil (sorted_mass_list_permutation [])
    rw [empty]

theorem election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality
    (bound : Nat) (actual : ElectionAVSourceCycleDual) (first last : ElectionRationalCycleTable)
    (model : ElectionRMTRingFixedPrivateHoleDualModels bound actual first)
    (same : ElectionAVNetworkWordSame first last) : ElectionRMTRingFixedPrivateHoleDualModels bound actual last := by
  exact ⟨fun observe=>(model.1 observe).trans (same _),fun observe=>(model.2 observe).trans (same _)⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_original_bounded_SOURCE_is_its_FULL_actual_Adams_ONE
    (bound : Nat) (table : ElectionRationalCycleTable) (bounded : ElectionRationalCycleBounded bound table) :
    ElectionAVNetworkWordSame table (electionRationalCycleAdams bound table 1) := by
  intro observe
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  simp only [Nat.mul_one,electionPowerSumAdamsKey]
  have identity (word : List Nat) : word.map (fun length=>length)=word:=by
    change word.map id=word
    exact List.map_id word
  simp only [identity]
  exact (election_rational_cycle_ENTIRE_bounded_observation bound table bounded observe).symm

noncomputable def electionRMTRingGenuinePrivateHoleBodyPromoted (bound : Nat)
    (residual : ElectionOriginalElevenResidual) : ElectionAVSourceCycleDual :=
  if residual=.c then electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardCLetter
  else if residual=.rap then electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardRALetter
  else if residual=.e then electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardELetter else ([],[])

/-- Actual E/V inputs for the genuine bare private-hole specialization.
This is not asserted to be the completed general rooted NETWORK store. -/
noncomputable def electionRMTRingGenuinePrivateHoleRawFactors (bound : Nat) : ElectionAVSourceCycleDual×ElectionAVSourceCycleDual :=
  (electionAVSourceCycleDualMul bound (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
     (electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardCLetter),
   electionAVSourceCycleDualMul bound (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
     (electionAVSourceCycleDualAdd bound (electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardRALetter)
       [electionRMTRingGenuinePrivateHoleBodyDual bound electionRMTRingForwardELetter]))

noncomputable def electionRMTRingGenuinePrivateHoleRawTransfer (bound : Nat) : ElectionAVBlockMatrix ElectionAVSourceCycleDual :=
  electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
    (electionRMTRingGenuinePrivateHoleRawFactors bound).fst (electionRMTRingGenuinePrivateHoleRawFactors bound).snd

/-- Exact REAL source factor branch, with its real XD and all original
BODY columns; no missing dictionary read or pointed default is added. -/
theorem election_ring_pointed_ENTIRE_REAL_SOURCE_K_ONE_factors_ARE_same_genuine_original_BARE_HOLE_factors
    (bound : Nat) :
    electionAVSourceBlockRingFactors bound 1 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingGenuinePrivateHoleBodyPromoted bound) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound (bound+1))=some (electionRMTRingGenuinePrivateHoleRawFactors bound) := by
  simp only [electionAVSourceBlockRingFactors,electionRMTRingGenuinePrivateHoleRawFactors,
    electionRMTRingGenuinePrivateHoleBodyPromoted,ite_true,reduceCtorEq,ite_false]

/-- BOTH actual source transfer columns have full original fixed-hole
semantics. The two product terms retain boundary versus private BODY
holes, all C/RAP/E states and the actual hard-core transfer ZERO cell. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_BOTH_columns_have_FULL_original_fixed_HOLE_semantics
    (bound : Nat) (positive : 0<bound) :
    ElectionAVBlockMatricesModels (ElectionRMTRingFixedPrivateHoleDualModels bound)
      (electionRMTRingGenuinePrivateHoleRawTransfer bound)
      (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) 1) := by
  have ops:=election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound
  have xd:=election_ring_pointed_ENTIRE_actual_raw_XD_BOTH_columns_have_FULL_original_boundary_HOLE_semantics bound positive
  let weights:=fun letter=>electionRationalCycleAdams (bound+1) (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1)) 1
  have body (letter : ElectionRMTRingForwardLetter) :
      ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMTRingGenuinePrivateHoleBodyDual bound letter) (weights letter) := by
    have canonical:=election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet (bound+1) letter
    exact election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality bound _ _ _
      (election_ring_pointed_ENTIRE_actual_genuine_BARE_BODY_BOTH_input_columns_have_FULL_original_fixed_HOLE_semantics bound letter)
      (election_ring_pointed_ENTIRE_original_bounded_SOURCE_is_its_FULL_actual_Adams_ONE (bound+1) _ canonical.2.2.2)
  have empty:=ops.mul _ _ _ _ xd (body electionRMTRingForwardCLetter)
  have occupied:=ops.mul _ _ _ _ xd
    (ops.add _ _ _ _ (body electionRMTRingForwardRALetter) (.cons (body electionRMTRingForwardELetter) .nil))
  have transfer:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ empty occupied
  intro i j
  simpa [electionRMTRingGenuinePrivateHoleRawTransfer,electionRMTRingGenuinePrivateHoleRawFactors,
    electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
    electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
    electionRMTRingBodySourceTableOps,electionAVNetworkCycleDualOps,Nat.sub_self,Nat.zero_add,weights] using transfer i j

/-- ENTIRE actual multiply-FIRST matrix loop, EVERY partial power and
EVERY complete rational weighted output, with Phi(1)/(1*m), the actual
m>=3 gate and the extra genuine period-one position retained. All input
models above were DERIVED from the original physical graph counts. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_K_ONE_INNER_ALL_powers_and_weighted_OUTPUT_have_FULL_original_fixed_HOLE_semantics
    (bound : Nat) (positive : 0<bound) :
    ∀ steps,
      ElectionAVBlockMatricesModels (ElectionRMTRingFixedPrivateHoleDualModels bound)
        (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
          (electionRMTRingGenuinePrivateHoleRawTransfer bound) 1 ([],[]) steps).fst
        (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
          (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) 1) 1 [] steps).fst ∧
      ElectionRMTRingFixedPrivateHoleDualModels bound
        (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
          (electionRMTRingGenuinePrivateHoleRawTransfer bound) 1 ([],[]) steps).snd
        (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
          (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) 1) 1 [] steps).snd := by
  exact election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound) _ _
    (election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_BOTH_columns_have_FULL_original_fixed_HOLE_semantics bound positive)
    1 ([],[]) [] ⟨fun _=>rfl,fun _=>rfl⟩

/-- ALL WORDs of the COMPLETE real period-one pointed INNER output
are exact fixed-unit removal of the original high-source loop through the SAME N+1 positions.
The source's extra m=N+1 term is included, even for its empty key. -/
theorem election_ring_pointed_ENTIRE_COMPLETE_real_K_ONE_INNER_POINTED_output_IS_FULL_original_fixed_UNIT_source_at_ALL_WORDS
    (bound : Nat) (positive : 0<bound) :
    ElectionAVNetworkWordSame
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawTransfer bound) 1 ([],[]) (electionAVBlockRingTop bound 1 1)).snd.snd
      (electionRMTRingFixedPrivateHoleSource bound
        (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
          (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) 1) 1 [] (bound+1)).snd) := by
  have complete:=election_ring_pointed_ENTIRE_actual_genuine_RAW_K_ONE_INNER_ALL_powers_and_weighted_OUTPUT_have_FULL_original_fixed_HOLE_semantics bound positive (bound+1)
  intro observe
  have top : electionAVBlockRingTop bound 1 1=bound+1:=by simp only [electionAVBlockRingTop,Nat.one_mul,Nat.div_one,ite_true]
  rw [top,election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation]
  exact complete.2.2 observe

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- No actual fixed unit occurs in ANY key of the full source. -/
def ElectionRMTRingSourceUnitFree (table : ElectionRationalCycleTable) : Prop :=
  ∀ entry,entry∈table→1∉entry.fst

theorem election_ring_pointed_ENTIRE_higher_Adams_WORD_has_NO_actual_fixed_UNIT
    (period : Nat) (higher : 1<period) (word : List Nat) : 1∉electionPowerSumAdamsKey period word := by
  intro member
  obtain ⟨length,_,same⟩:=List.mem_map.mp member
  by_cases zero : length=0
  · subst length
    simp only [Nat.zero_mul] at same
    omega
  · have positive : 0<length:=by omega
    have lower : period≤length*period:=by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right period (Nat.succ_le_of_lt positive)
    omega

theorem election_ring_pointed_ENTIRE_higher_actual_SOURCE_Adams_has_NO_fixed_UNIT_in_ANY_key
    (bound period : Nat) (higher : 1<period) (table : ElectionRationalCycleTable) :
    ElectionRMTRingSourceUnitFree (electionRationalCycleAdams bound table period) := by
  intro entry member
  obtain ⟨original,_,rfl⟩:=List.mem_map.mp (List.mem_filter.mp member).1
  exact election_ring_pointed_ENTIRE_higher_Adams_WORD_has_NO_actual_fixed_UNIT period higher original.fst

theorem election_ring_pointed_ENTIRE_complete_SOURCE_ADD_preserves_absence_of_actual_fixed_UNITS
    (bound : Nat) (tables : List ElectionRationalCycleTable)
    (free : ∀ table,table∈tables→ElectionRMTRingSourceUnitFree table) :
    ElectionRMTRingSourceUnitFree (electionRationalCycleAdd bound tables) := by
  intro entry member
  have cleaned:=election_rational_cycle_ENTIRE_clean_keys bound _ entry.fst (List.mem_map.mpr ⟨entry,member,rfl⟩)
  have origin:=election_rational_cycle_ENTIRE_accumulate_keys (tables.flatMap id) [] entry.fst cleaned
  rcases origin with added|absent
  · obtain ⟨old,present,same⟩:=List.mem_map.mp added
    obtain ⟨table,inside,oldMember⟩:=List.mem_flatMap.mp present
    rw [←same]
    exact free table inside old oldMember
  · cases absent

theorem election_ring_pointed_ENTIRE_complete_SOURCE_SCALE_preserves_absence_of_actual_fixed_UNITS
    (bound : Nat) (table : ElectionRationalCycleTable) (free : ElectionRMTRingSourceUnitFree table) (scalar : Rat) :
    ElectionRMTRingSourceUnitFree (electionRationalCycleScale bound table scalar) := by
  intro entry member
  obtain ⟨old,present,rfl⟩:=List.mem_map.mp (List.mem_filter.mp member).1
  exact free old present

theorem election_ring_pointed_ENTIRE_complete_SOURCE_CAUCHY_preserves_absence_of_actual_fixed_UNITS
    (bound : Nat) (first last : ElectionRationalCycleTable)
    (left : ElectionRMTRingSourceUnitFree first) (right : ElectionRMTRingSourceUnitFree last) :
    ElectionRMTRingSourceUnitFree (electionRationalCycleMul bound first last) := by
  intro entry member inside
  obtain ⟨p,pMember,q,qMember,key,_⟩:=election_rational_cycle_ENTIRE_mul_physical_keys bound first last entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  rw [key] at inside
  have source:=(sorted_mass_list_permutation _).mem_iff.mp inside
  rcases List.mem_append.mp source with a|b
  · exact left p pMember a
  · exact right q qMember b

theorem election_ring_pointed_ENTIRE_ALL_actual_scalar_SOURCE_operations_preserve_NO_fixed_UNIT
    (bound : Nat) :
    ElectionAVNetworkDualOpsModels (electionRMTRingBodySourceTableOps bound) (electionRMTRingBodySourceTableOps bound)
      (fun first _=>ElectionRMTRingSourceUnitFree first) := by
  refine ⟨(fun _ absent=>False.elim (List.not_mem_nil absent)),?_,?_,?_,?_⟩
  · intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    exact List.not_mem_nil
  · intro a b xs ys first related
    apply election_ring_pointed_ENTIRE_complete_SOURCE_ADD_preserves_absence_of_actual_fixed_UNITS bound (a::xs)
    have rows : ∀ item,item∈xs→ElectionRMTRingSourceUnitFree item:=by
      induction related with
      | nil=>intro _ absent;cases absent
      | cons head tail ih=>
        intro item member
        rcases List.mem_cons.mp member with rfl|inside
        · exact head
        · exact ih item inside
    intro item member
    rcases List.mem_cons.mp member with rfl|inside
    · exact first
    · exact rows item inside
  · intro a b free scalar
    exact election_ring_pointed_ENTIRE_complete_SOURCE_SCALE_preserves_absence_of_actual_fixed_UNITS bound a free scalar
  · intro a b c d first last
    exact election_ring_pointed_ENTIRE_complete_SOURCE_CAUCHY_preserves_absence_of_actual_fixed_UNITS bound a b first last

theorem election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation
    (bound : Nat) (table : ElectionRationalCycleTable) (free : ElectionRMTRingSourceUnitFree table) (observe : List Nat→Rat) :
    electionRMTRingPrivateHoleObservation bound table observe=0 := by
  unfold electionRMTRingPrivateHoleObservation electionRationalCycleObservation
  have zero : ∀ entry,entry∈table→entry.snd*electionRMTRingPrivateHoleWordObservation bound observe entry.fst=0:=by
    intro entry member
    have count : entry.fst.count 1=0:=List.count_eq_zero.mpr (free entry member)
    simp only [electionRMTRingPrivateHoleWordObservation,count,Rat.natCast_ofNat,Rat.zero_mul,ite_self,Rat.mul_zero]
  have same : table.map (fun entry=>entry.snd*electionRMTRingPrivateHoleWordObservation bound observe entry.fst)=table.map (fun _=>(0 : Rat)):=
    List.map_congr_left zero
  rw [same]
  have constant (items : List (List Nat×Rat)) : (items.map (fun _=>(0 : Rat))).sum=0:=by
    induction items with
    | nil=>rfl
    | cons entry rest ih=>simpa only [List.map_cons,List.sum_cons,Rat.zero_add] using ih
  exact constant table


/-- Complete original higher-period raw transfer contains no fixed unit;
this is an exact full-key support theorem for the genuine BODY Adams ports. -/
theorem election_ring_pointed_ENTIRE_original_higher_period_RAW_TRANSFER_has_NO_fixed_UNIT_in_ANY_cell
    (bound bodyBound period : Nat) (higher : 1<period) :
    ∀ i j,ElectionRMTRingSourceUnitFree (electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period i j) := by
  have arity : period-1+1=period:=by omega
  let weights:=fun letter=>electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) period
  have body (letter : ElectionRMTRingForwardLetter) : ElectionRMTRingSourceUnitFree (weights letter):=
    election_ring_pointed_ENTIRE_higher_actual_SOURCE_Adams_has_NO_fixed_UNIT_in_ANY_key bound period higher _
  have atom : ElectionRMTRingSourceUnitFree (electionRMTRingRawBoundaryMonomial period 1):=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    change 1∉List.replicate 1 period
    simp only [List.replicate_one,List.mem_singleton]
    omega
  have empty:=election_ring_pointed_ENTIRE_complete_SOURCE_CAUCHY_preserves_absence_of_actual_fixed_UNITS bound _ _ atom (body electionRMTRingForwardCLetter)
  have sum:=election_ring_pointed_ENTIRE_complete_SOURCE_ADD_preserves_absence_of_actual_fixed_UNITS bound
    [weights electionRMTRingForwardRALetter,weights electionRMTRingForwardELetter] (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl <;> exact body _)
  have occupied:=election_ring_pointed_ENTIRE_complete_SOURCE_CAUCHY_preserves_absence_of_actual_fixed_UNITS bound _ _ atom sum
  have transfer:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
    (election_ring_pointed_ENTIRE_ALL_actual_scalar_SOURCE_operations_preserve_NO_fixed_UNIT bound) _ _ [] [] empty occupied
  intro i j
  simpa [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
    electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
    electionRMTRingBodySourceTableOps,arity,weights] using transfer i j

/-- EVERY actual higher-period scalar power and complete weighted INNER
output has identically ZERO fixed-hole observation, at ALL WORDs. -/
theorem election_ring_pointed_ENTIRE_higher_period_ALL_scalar_INNER_outputs_have_ZERO_fixed_private_HOLE_observation
    (bound bodyBound period : Nat) (higher : 1<period) (observe : List Nat→Rat) :
    ∀ steps,electionRMTRingPrivateHoleObservation bound
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
        (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) bodyBound period) period [] steps).snd observe=0 := by
  have ops:=election_ring_pointed_ENTIRE_ALL_actual_scalar_SOURCE_operations_preserve_NO_fixed_UNIT (bound+1)
  have powers:=election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    ops _ (fun _ _=>[]) (election_ring_pointed_ENTIRE_original_higher_period_RAW_TRANSFER_has_NO_fixed_UNIT_in_ANY_cell (bound+1) bodyBound period higher)
    period [] [] (fun _ absent=>False.elim (List.not_mem_nil absent))
  intro steps
  exact election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation bound _ (powers steps).2 observe

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual ordinary Adams input at N has the complete high N+1 source
meaning, and its literal higher-period pointed ZERO is derived from ALL keys. -/
theorem election_ring_pointed_ENTIRE_higher_actual_BODY_Adams_zero_POINTED_packet_has_FULL_shifted_source_semantics
    (bound period : Nat) (higher : 1<period) (table : ElectionRationalCycleTable) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRationalCycleAdams bound table period,[])
      (electionRationalCycleAdams (bound+1) table period) := by
  constructor
  · intro observe
    simp only [election_rational_cycle_ENTIRE_Adams_observation,election_power_sum_adams_ENTIRE_key_weight]
    apply congrArg (electionRationalCycleObservation table)
    funext word
    by_cases fits : word.sum*period≤bound
    · have high : word.sum*period≤bound+1:=by omega
      simp only [ite_eq_left fits,ite_eq_left high]
    · simp only [ite_eq_right fits,ite_self]
  · intro observe
    exact (election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation bound _
      (election_ring_pointed_ENTIRE_higher_actual_SOURCE_Adams_has_NO_fixed_UNIT_in_ANY_key (bound+1) period higher table) observe).symm

theorem election_ring_pointed_ENTIRE_higher_actual_BOUNDARY_zero_POINTED_packet_has_FULL_shifted_source_semantics
    (bound period : Nat) (higher : 1<period) (within : period≤bound) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMTRingRawBoundaryMonomial period 1,[])
      (electionRMTRingRawBoundaryMonomial period 1) := by
  constructor
  · intro observe
    change 1*observe (List.replicate 1 period)+0=1*(if (List.replicate 1 period).sum≤bound then observe (List.replicate 1 period) else 0)+0
    rw [List.replicate_one,List.sum_cons,List.sum_nil,Nat.add_zero,ite_eq_left within]
  · intro observe
    have free : ElectionRMTRingSourceUnitFree (electionRMTRingRawBoundaryMonomial period 1):=by
      intro entry member
      have same:=List.mem_singleton.mp member
      subst entry
      change 1∉List.replicate 1 period
      simp only [List.replicate_one,List.mem_singleton]
      omega
    exact (election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation bound _ free observe).symm

/-- The REAL higher-period dual transfer uses pointedZERO, and its full
ordinary source is projected from the SAME original high-cutoff transfer. -/
theorem election_ring_pointed_ENTIRE_actual_higher_RAW_TRANSFER_BOTH_columns_have_FULL_shifted_fixed_HOLE_source_semantics
    (bound period : Nat) (higher : 1<period) (within : period≤bound) :
    ElectionAVBlockMatricesModels (ElectionRMTRingFixedPrivateHoleDualModels bound)
      (electionRMTRingRawVertexActualDualTransfer bound (bound+1) period [] [])
      (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) period) := by
  have arity : period-1+1=period:=by omega
  have ops:=election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound
  let low:=fun letter=>(electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1)) period,([] : ElectionRationalCycleTable))
  let high:=fun letter=>electionRationalCycleAdams (bound+1) (electionRMTRingOriginalForwardBodyCharacterSource letter (bound+1)) period
  have body (letter : ElectionRMTRingForwardLetter) : ElectionRMTRingFixedPrivateHoleDualModels bound (low letter) (high letter):=
    election_ring_pointed_ENTIRE_higher_actual_BODY_Adams_zero_POINTED_packet_has_FULL_shifted_source_semantics bound period higher _
  have atom:=election_ring_pointed_ENTIRE_higher_actual_BOUNDARY_zero_POINTED_packet_has_FULL_shifted_source_semantics bound period higher within
  have empty:=ops.mul _ _ _ _ atom (body electionRMTRingForwardCLetter)
  have occupied:=ops.mul _ _ _ _ atom (ops.add _ _ _ _ (body electionRMTRingForwardRALetter) (.cons (body electionRMTRingForwardELetter) .nil))
  have transfer:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ empty occupied
  intro i j
  constructor
  · intro observe
    by_cases row : i=0 <;> by_cases col : j=0 <;>
      simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
      electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,
      electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,electionRMTRingBodySourceTableOps,
      electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,arity,low,high,row,col] using (transfer i j).1 observe
  · intro observe
    have zero : (electionRMTRingRawVertexActualDualTransfer bound (bound+1) period [] [] i j).snd=[]:=by
      by_cases row : i=0 <;> by_cases col : j=0 <;>
        simp [electionRMTRingRawVertexActualDualTransfer,electionAVBlockRingTransfer,row,col,electionAVNetworkCycleDualOps]
    rw [zero]
    exact (election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation bound _
      (election_ring_pointed_ENTIRE_original_higher_period_RAW_TRANSFER_has_NO_fixed_UNIT_in_ANY_cell (bound+1) (bound+1) period higher i j) observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingGenuinePrivateHoleRawPeriodTransfer (bound period : Nat) : ElectionAVBlockMatrix ElectionAVSourceCycleDual :=
  if period=1 then electionRMTRingGenuinePrivateHoleRawTransfer bound
  else electionRMTRingRawVertexActualDualTransfer bound (bound+1) period [] []

theorem election_ring_pointed_ENTIRE_genuine_RAW_K_ONE_TRANSFER_ordinary_column_IS_same_protected_raw_source
    (bound : Nat) : ∀ i j,(electionRMTRingGenuinePrivateHoleRawTransfer bound i j).fst=
      (electionRMTRingRawVertexActualDualTransfer bound (bound+1) 1 [] [] i j).fst := by
  intro i j
  by_cases row : i=0 <;> by_cases col : j=0 <;>
    simp [electionRMTRingGenuinePrivateHoleRawTransfer,electionRMTRingGenuinePrivateHoleRawFactors,
      electionRMTRingGenuinePrivateHoleBodyDual,electionRMTRingRawVertexActualDualTransfer,
      electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,row,col]

/-- The true low transfer costs one ordinary boundary at k1; its hole
costs zero. Higher periods cost period in BOTH columns because pointedZERO
is the literal source branch. These are derived bounds, not supplied grammar. -/
theorem election_ring_pointed_ENTIRE_genuine_RAW_period_TRANSFER_has_actual_BOTH_column_MINIMUM
    (bound period : Nat) :
    (period=1→∀ i j,ElectionAVRingDualMinimum 1 0 (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j)) ∧
    (period≠1→∀ i j,ElectionAVRingDualMinimum period period (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j)) := by
  constructor
  · intro one i j
    subst period
    simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_true]
    constructor
    · rw [election_ring_pointed_ENTIRE_genuine_RAW_K_ONE_TRANSFER_ordinary_column_IS_same_protected_raw_source]
      exact (election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_TRANSFER_ordinary_MINIMUM bound (bound+1) 1 [] [] i j).1
    · exact fun _ _=>Nat.zero_le _
  · intro different i j
    simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_right different]
    constructor
    · exact (election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_TRANSFER_ordinary_MINIMUM bound (bound+1) period [] [] i j).1
    · have zero : (electionRMTRingRawVertexActualDualTransfer bound (bound+1) period [] [] i j).snd=[]:=by
        by_cases row : i=0 <;> by_cases col : j=0 <;>
          simp [electionRMTRingRawVertexActualDualTransfer,electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,row,col]
      rw [zero]
      exact fun _ absent=>False.elim (List.not_mem_nil absent)

theorem election_ring_pointed_ENTIRE_genuine_RAW_ALL_omitted_powers_ARE_EMPTY_in_BOTH_columns
    (bound period : Nat) (positive : 0<period) (initial : ElectionAVSourceCycleDual) (steps : Nat)
    (beyond : electionAVBlockRingTop bound 1 period<steps) : ∀ i j,
    (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period initial steps).fst i j=([],[]) := by
  let transfer:=electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period
  have bounds:=election_AV_ring_cutoff_ENTIRE_actual_power_BOUNDED_BOTH_columns bound transfer period initial steps
  have lower:=election_ring_pointed_ENTIRE_genuine_RAW_period_TRANSFER_has_actual_BOTH_column_MINIMUM bound period
  intro i j
  by_cases one : period=1
  · have minimum:=election_AV_ring_cutoff_ENTIRE_actual_K_ONE_power_MINIMUM_BOTH_columns bound 1 transfer (lower.1 one) period initial steps i j
    have cutoff : bound+1<steps:=by simpa only [electionAVBlockRingTop,one,Nat.one_mul,Nat.div_one,ite_true] using beyond
    apply Prod.ext
    · exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (steps*1) _ (bounds i j).1 minimum.1 (by omega)
    · exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound ((steps-1)*1) _ (bounds i j).2 minimum.2 (by omega)
  · have minimum:=election_AV_ring_cutoff_ENTIRE_actual_higher_K_power_MINIMUM_BOTH_columns bound period transfer (lower.2 one) period initial steps i j
    have cutoff : bound/period<steps:=by simpa only [electionAVBlockRingTop,Nat.one_mul,ite_eq_right one,Nat.add_zero] using beyond
    have above : bound<steps*period:=(Nat.div_lt_iff_lt_mul positive).mp cutoff
    apply Prod.ext
    · exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (steps*period) _ (bounds i j).1 minimum.1 above
    · exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (steps*period) _ (bounds i j).2 minimum.2 above

/-- Exact complete low loop can be extended to ANY higher source top
without changing ANY WORD in either column. Its extra k1 position remains. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_INNER_is_STABLE_after_its_true_top_in_BOTH_columns
    (bound period : Nat) (positive : 0<period) (initial : ElectionAVSourceCycleDual)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ∀ extra,ElectionAVNetworkWordDualSame
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period initial (electionAVBlockRingTop bound 1 period+extra)).snd
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period initial (electionAVBlockRingTop bound 1 period)).snd := by
  let transfer:=electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period
  let top:=electionAVBlockRingTop bound 1 period
  have bounds:=election_AV_ring_cutoff_ENTIRE_actual_trace_accumulator_BOUNDED_BOTH_columns bound transfer period initial ordinary pointed
  have stepSame (steps : Nat) (beyond : top<steps+1) : ElectionAVNetworkWordDualSame
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial (steps+1)).snd
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd:=by
    have empty:=election_ring_pointed_ENTIRE_genuine_RAW_ALL_omitted_powers_ARE_EMPTY_in_BOTH_columns bound period positive initial (steps+1) beyond
    have cells : ∀ i j,electionAVBlockDualMatMul (electionAVNetworkCycleDualOps bound)
        (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).fst transfer i j=([],[]):=by
      intro i j
      simpa only [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor,electionAVBlockRingInnerStep] using empty i j
    rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    change ElectionAVNetworkWordDualSame (if 3≤period*(steps+1) then _ else _) _
    by_cases accepted : 3≤period*(steps+1)
    · rw [ite_eq_left accepted,cells 0 0,cells 1 1]
      exact election_AV_ring_cutoff_ENTIRE_actual_dual_ADD_EMPTY_preserves_ALL_WORDS bound _ (bounds steps).1 (bounds steps).2
    · rw [ite_eq_right accepted]
      exact ⟨fun _=>rfl,fun _=>rfl⟩
  intro extra
  induction extra with
  | zero=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | succ extra ih=>
    have next:=stepSame (top+extra) (by omega)
    exact ⟨fun observe=>(next.1 observe).trans (ih.1 observe),fun observe=>(next.2 observe).trans (ih.2 observe)⟩

theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_ALL_reached_periods_have_FULL_original_fixed_HOLE_semantics
    (bound period : Nat) (positive : 0<period) (within : period≤bound) :
    ElectionAVBlockMatricesModels (ElectionRMTRingFixedPrivateHoleDualModels bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period)
      (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) period) := by
  by_cases one : period=1
  · subst period
    simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_true]
    exact election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_BOTH_columns_have_FULL_original_fixed_HOLE_semantics bound (by omega)
  · simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_right one]
    exact election_ring_pointed_ENTIRE_actual_higher_RAW_TRANSFER_BOTH_columns_have_FULL_shifted_fixed_HOLE_source_semantics bound period (by omega) within

/-- COMPLETE actual INNER at EVERY reached period joins the full original
high-source INNER at its OWN full top. No cutoff is silently identified;
BOTH-column omitted-power zeros supply the exact schedule reconciliation. -/
theorem election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_INNER_EVERY_reached_period_has_FULL_original_high_SOURCE_semantics
    (bound period : Nat) (positive : 0<period) (within : period≤bound)
    (initial : ElectionAVSourceCycleDual) (source : ElectionRationalCycleTable)
    (model : ElectionRMTRingFixedPrivateHoleDualModels bound initial source)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ElectionRMTRingFixedPrivateHoleDualModels bound
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period initial (electionAVBlockRingTop bound 1 period)).snd
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
        (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) period) period source (electionAVBlockRingTop (bound+1) 1 period)).snd := by
  let lowTop:=electionAVBlockRingTop bound 1 period
  let highTop:=electionAVBlockRingTop (bound+1) 1 period
  have monotone : lowTop≤highTop:=by
    have quotient:=Nat.div_le_div_right (c:=period) (Nat.le_succ bound)
    change bound/period≤(bound+1)/period at quotient
    simp only [lowTop,highTop,electionAVBlockRingTop,Nat.one_mul]
    omega
  have arity : lowTop+(highTop-lowTop)=highTop:=by omega
  have stable:=election_ring_pointed_ENTIRE_actual_genuine_RAW_INNER_is_STABLE_after_its_true_top_in_BOTH_columns bound period positive initial ordinary pointed (highTop-lowTop)
  rw [arity] at stable
  have high:=election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound) _ _
    (election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_ALL_reached_periods_have_FULL_original_fixed_HOLE_semantics bound period positive within)
    period initial source model highTop
  exact ⟨fun observe=>(stable.1 observe).symm.trans (high.2.1 observe),fun observe=>(stable.2 observe).symm.trans (high.2.2 observe)⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_ordinary_N_projection_above_true_minimum_IS_ZERO
    (bound minimum : Nat) (table : ElectionRationalCycleTable)
    (lower : ElectionRationalCycleMinimumDegree minimum table) (above : bound<minimum) (observe : List Nat→Rat) :
    electionRationalCycleObservation table (fun word=>if word.sum≤bound then observe word else 0)=0 := by
  have cleaned : ElectionRationalCycleMinimumDegree minimum (electionRationalCycleClean bound table):=
    fun entry member=>lower entry (List.mem_filter.mp member).1
  have empty:=election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound minimum _
    (election_rational_cycle_ENTIRE_clean_bounded bound table) cleaned above
  rw [←election_rational_cycle_ENTIRE_clean_observation,empty]
  rfl

theorem election_ring_pointed_ENTIRE_genuine_RAW_TRANSFER_has_BOTH_actual_dictionary_bounds
    (bound period : Nat) : ∀ i j,
    ElectionRationalCycleBounded bound (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j).fst ∧
    ElectionRationalCycleBounded bound (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j).snd := by
  intro i j
  by_cases one : period=1
  · simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_left one,
      electionRMTRingGenuinePrivateHoleRawTransfer]
    have factor (first last : ElectionAVSourceCycleDual) :
        ElectionRationalCycleBounded bound (electionAVSourceCycleDualMul bound first last).fst ∧
        ElectionRationalCycleBounded bound (electionAVSourceCycleDualMul bound first last).snd:=
      ⟨election_rational_cycle_ENTIRE_clean_bounded bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
    by_cases row : i=0 <;> by_cases col : j=0
    all_goals simp only [electionAVBlockRingTransfer,electionRMTRingGenuinePrivateHoleRawFactors,
      electionAVNetworkCycleDualOps,row,col,ite_true,ite_false]
    all_goals first | exact factor _ _ | exact ⟨fun _ absent=>False.elim (List.not_mem_nil absent),fun _ absent=>False.elim (List.not_mem_nil absent)⟩
  · simp only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_right one]
    by_cases row : i=0 <;> by_cases col : j=0
    all_goals simp [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
      electionRMTRingBoundaryFactoredLiteralTransfer,electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,
      electionRMTRingBodySourceTableOps,row,col]
    all_goals first
      | exact ⟨election_rational_cycle_ENTIRE_clean_bounded bound _,fun _ absent=>False.elim (List.not_mem_nil absent)⟩
      | exact ⟨fun _ absent=>False.elim (List.not_mem_nil absent),fun _ absent=>False.elim (List.not_mem_nil absent)⟩
      | exact fun _ absent=>False.elim (List.not_mem_nil absent)

/-- Semantic transfer relation extends beyond actual low source reads.
Outside low cutoff the entire low transfer is truly empty, while both
high projected and fixed-hole observations are truly ZERO at ALL WORDs. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_ALL_positive_periods_have_FULL_original_fixed_HOLE_semantics
    (bound period : Nat) (boundPositive : 0<bound) (positive : 0<period) :
    ElectionAVBlockMatricesModels (ElectionRMTRingFixedPrivateHoleDualModels bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period)
      (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) period) := by
  by_cases within : period≤bound
  · exact election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_ALL_reached_periods_have_FULL_original_fixed_HOLE_semantics bound period positive within
  · have outside : bound<period:=by omega
    have higher : 1<period:=by omega
    have different : period≠1:=by omega
    have lower:=(election_ring_pointed_ENTIRE_genuine_RAW_period_TRANSFER_has_actual_BOTH_column_MINIMUM bound period).2 different
    have bounds:=election_ring_pointed_ENTIRE_genuine_RAW_TRANSFER_has_BOTH_actual_dictionary_bounds bound period
    intro i j
    have empty : electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j=([],[]):=Prod.ext
      (election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound period _ (bounds i j).1 (lower i j).1 outside)
      (election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound period _ (bounds i j).2 (lower i j).2 outside)
    rw [empty]
    constructor
    · intro observe
      exact (election_ring_pointed_ENTIRE_ordinary_N_projection_above_true_minimum_IS_ZERO bound period _
        (election_ring_production_ENTIRE_actual_raw_TRANSFER_EVERY_scalar_cell_minimum_degree_period (bound+1) period i j) outside observe).symm
    · intro observe
      exact (election_ring_pointed_ENTIRE_complete_UNIT_FREE_source_has_ZERO_fixed_private_HOLE_observation bound _
        (election_ring_pointed_ENTIRE_original_higher_period_RAW_TRANSFER_has_NO_fixed_UNIT_in_ANY_cell (bound+1) (bound+1) period higher i j) observe).symm

/-- Full INNER semantics for ALL positive periods, including semantic
zero tails. No extra NETWORK dictionary read is asserted or inserted. -/
theorem election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_INNER_ALL_positive_periods_has_FULL_original_high_SOURCE_semantics
    (bound period : Nat) (boundPositive : 0<bound) (positive : 0<period)
    (initial : ElectionAVSourceCycleDual) (source : ElectionRationalCycleTable)
    (model : ElectionRMTRingFixedPrivateHoleDualModels bound initial source)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ElectionRMTRingFixedPrivateHoleDualModels bound
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period initial (electionAVBlockRingTop bound 1 period)).snd
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps (bound+1))
        (electionRMTRingRawVertexLiteralSourceTransfer (bound+1) (bound+1) period) period source (electionAVBlockRingTop (bound+1) 1 period)).snd := by
  let lowTop:=electionAVBlockRingTop bound 1 period
  let highTop:=electionAVBlockRingTop (bound+1) 1 period
  have monotone : lowTop≤highTop:=by
    have quotient:=Nat.div_le_div_right (c:=period) (Nat.le_succ bound)
    change bound/period≤(bound+1)/period at quotient
    simp only [lowTop,highTop,electionAVBlockRingTop,Nat.one_mul]
    omega
  have arity : lowTop+(highTop-lowTop)=highTop:=by omega
  have stable:=election_ring_pointed_ENTIRE_actual_genuine_RAW_INNER_is_STABLE_after_its_true_top_in_BOTH_columns bound period positive initial ordinary pointed (highTop-lowTop)
  rw [arity] at stable
  have high:=election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound) _ _
    (election_ring_pointed_ENTIRE_actual_genuine_RAW_TRANSFER_ALL_positive_periods_have_FULL_original_fixed_HOLE_semantics bound period boundPositive positive)
    period initial source model highTop
  exact ⟨fun observe=>(stable.1 observe).symm.trans (high.2.1 observe),fun observe=>(stable.2 observe).symm.trans (high.2.2 observe)⟩

/-- Actual low arithmetic schedule before binding its real source reads. -/
noncomputable def electionRMTRingGenuinePrivateHoleRawTraceRun (bound : Nat) : Nat→ElectionAVSourceCycleDual→ElectionAVSourceCycleDual
  | 0,initial=>initial
  | steps+1,initial=>(electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound (steps+1)) (steps+1)
      (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial) (electionAVBlockRingTop bound 1 (steps+1))).snd

/-- Original high scalar arithmetic schedule, with its OWN source cutoff. -/
noncomputable def electionRMTRingOriginalRawScalarTraceRun (bound : Nat) : Nat→ElectionRationalCycleTable→ElectionRationalCycleTable
  | 0,initial=>initial
  | steps+1,initial=>(electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound (steps+1)) (steps+1)
      (electionRMTRingOriginalRawScalarTraceRun bound steps initial) (electionAVBlockRingTop bound 1 (steps+1))).snd

theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_preserves_BOTH_dictionary_bounds
    (bound : Nat) (initial : ElectionAVSourceCycleDual)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ∀ steps,ElectionRationalCycleBounded bound (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial).fst ∧
      ElectionRationalCycleBounded bound (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial).snd := by
  intro steps
  induction steps with
  | zero=>exact ⟨ordinary,pointed⟩
  | succ steps ih=>exact election_AV_ring_cutoff_ENTIRE_actual_trace_accumulator_BOUNDED_BOTH_columns bound _ (steps+1) _ ih.1 ih.2 _

/-- ENTIRE nested arithmetic schedule, EVERY prefix, with exact different
source cutoffs and complete weighted INNER tops in BOTH columns. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_ALL_prefixes_have_FULL_original_high_SOURCE_semantics
    (bound : Nat) (positive : 0<bound) (initial : ElectionAVSourceCycleDual) (source : ElectionRationalCycleTable)
    (model : ElectionRMTRingFixedPrivateHoleDualModels bound initial source)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd) :
    ∀ steps,ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial)
      (electionRMTRingOriginalRawScalarTraceRun (bound+1) steps source) := by
  have bounds:=election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_preserves_BOTH_dictionary_bounds bound initial ordinary pointed
  intro steps
  induction steps with
  | zero=>exact model
  | succ steps ih=>
      exact election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_INNER_ALL_positive_periods_has_FULL_original_high_SOURCE_semantics
        bound (steps+1) positive (Nat.zero_lt_succ _) _ _ ih (bounds steps).1 (bounds steps).2

/-- Pure arithmetic beyond the complete low period schedule has topZERO.
This equality introduces no new source read and no missing-key default. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_is_EXACTLY_stable_after_complete_period_schedule
    (bound : Nat) (positive : 0<bound) (initial : ElectionAVSourceCycleDual) :
    ∀ extra,electionRMTRingGenuinePrivateHoleRawTraceRun bound (bound+extra) initial=
      electionRMTRingGenuinePrivateHoleRawTraceRun bound bound initial := by
  intro extra
  induction extra with
  | zero=>rfl
  | succ extra ih=>
    have different : bound+extra+1≠1:=by omega
    have outside : bound<bound+extra+1:=by omega
    have top : electionAVBlockRingTop bound 1 (bound+extra+1)=0:=by
      simp only [electionAVBlockRingTop,Nat.one_mul,ite_eq_right different,Nat.add_zero,Nat.div_eq_of_lt outside]
    exact (congrArg (fun count : Nat=>(electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound (bound+extra+1)) (bound+extra+1)
      (electionRMTRingGenuinePrivateHoleRawTraceRun bound (bound+extra) initial) count).snd) top).trans ih

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Separate genuine bare fixed-hole specialization; protected ordinary-
only fields/store remain unchanged. Higher periods use EXACT old fields. -/
noncomputable def electionRMTRingGenuinePrivateHoleRawBodyFields (bound period : Nat) : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual :=
  if period=1 then {electionRMTRingRawBodySourceFields bound (bound+1) period with
    promoted:=electionRMTRingGenuinePrivateHoleBodyPromoted bound}
  else electionRMTRingRawBodySourceFields bound (bound+1) period

noncomputable def electionRMTRingGenuinePrivateHoleRawBodyStore (bound : Nat) : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual :=
  fun period=>if 0<period ∧ period≤bound then some (electionRMTRingGenuinePrivateHoleRawBodyFields bound period) else none

/-- EVERY reached source factor read succeeds and returns the EXACT
proved low period transfer. No field outside the actual domain is read. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_SOURCE_factor_reads_succeed_with_SAME_full_period_TRANSFER
    (bound period : Nat) (positive : 0<period) (within : period≤bound) :
    ∃ factors,electionAVSourceBlockRingFactors bound 1 period (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingGenuinePrivateHoleBodyPromoted bound) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some factors ∧
      electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd=
        electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period := by
  have legal : 0<period ∧ period≤bound:=⟨positive,within⟩
  by_cases one : period=1
  · subst period
    refine ⟨electionRMTRingGenuinePrivateHoleRawFactors bound,?_,rfl⟩
    simp only [electionAVSourceBlockRingFactors,electionRMTRingGenuinePrivateHoleBodyPromoted,
      electionRMTRingGenuinePrivateHoleRawFactors,ite_true,reduceCtorEq,ite_false]
  · obtain ⟨factors,read,empty,occupied⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries bound (bound+1) period positive within
    have equal : electionAVSourceBlockRingFactors bound 1 period (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
        (electionRMTRingGenuinePrivateHoleBodyPromoted bound) (electionRMTRingRawVertexSourceStock bound)
        (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=
      electionAVSourceBlockRingFactors bound 1 period (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
        (electionRMTRingRawBodySourcePromoted bound (bound+1) 1) (electionRMTRingRawVertexSourceStock bound)
        (electionRMTRingRawBodySourceStore bound (bound+1)) := by
      simp only [electionAVSourceBlockRingFactors,ite_eq_right one,Nat.one_mul,
        electionRMTRingGenuinePrivateHoleRawBodyStore,electionRMTRingRawBodySourceStore,ite_eq_left legal,
        electionRMTRingGenuinePrivateHoleRawBodyFields]
    have columns : factors.fst.snd=[] ∧ factors.snd.snd=[]:=by
      have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound (bound+1) period
      simp only [ite_eq_left legal] at reads
      have r:=read
      rw [electionAVSourceBlockRingFactors,ite_eq_right one,Nat.one_mul,reads.1,reads.2] at r
      exact (Option.some.inj r) ▸ And.intro rfl rfl
    refine ⟨factors,equal.trans read,?_⟩
    have actual:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_TRANSFER_IS_same_RAW_VERTEX_transfer bound (bound+1) period factors empty occupied
    simpa only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_right one,columns.1,columns.2] using actual

/-- REAL source OUTER prefix equals its full arithmetic trace, with every
actual read, period reset, retained BR and extra pointed position present. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_SOURCE_OUTER_EVERY_legal_prefix_IS_same_COMPLETE_arithmetic_TRACE
    (bound : Nat) (initial : ElectionAVSourceCycleDual) : ∀ steps,steps≤bound→
    electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingGenuinePrivateHoleBodyPromoted bound) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound) steps initial=
      some (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial) := by
  intro steps
  induction steps with
  | zero=>intro _;rfl
  | succ steps ih=>
    intro within
    have previous:=ih (by omega)
    obtain ⟨factors,read,same⟩:=election_ring_pointed_ENTIRE_actual_genuine_RAW_SOURCE_factor_reads_succeed_with_SAME_full_period_TRANSFER bound (steps+1) (Nat.zero_lt_succ _) within
    rw [electionAVSourceBlockRingOuterRun,previous,read]
    change some (electionAVBlockRingInnerRun _ _ _ _ _).snd=_
    rw [same]
    rfl

/-- ENTIRE REAL low source caller, retaining its positive source domain. -/
theorem election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE
    (bound : Nat) (positive : 0<bound) :
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=
      some (electionRMTRingGenuinePrivateHoleRawTraceRun bound bound ([],[])) := by
  have legal : 0<1 ∧ 1≤bound:=by omega
  have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound (bound+1) 1
  simp only [ite_eq_left legal] at reads
  rw [electionAVSourceBlockRingCaller,reads.1,electionRMTRingGenuinePrivateHoleRawBodyStore,ite_eq_left legal,
    electionRMTRingGenuinePrivateHoleRawBodyFields,ite_eq_left (rfl : (1 : Nat)=1),Nat.div_one]
  exact election_ring_pointed_ENTIRE_actual_genuine_RAW_SOURCE_OUTER_EVERY_legal_prefix_IS_same_COMPLETE_arithmetic_TRACE bound ([],[]) bound (Nat.le_refl _)

/-- Exact ordinary transfer projection for the protected original raw
caller, with its actual pointed input columns left arbitrary. -/
theorem election_ring_pointed_ENTIRE_protected_RAW_SOURCE_factor_transfer_ordinary_matrix_IS_original_scalar_TRANSFER
    (bound period : Nat) (factors : ElectionAVSourceCycleDual×ElectionAVSourceCycleDual)
    (empty : factors.fst.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 0)
    (occupied : factors.snd.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 1) :
    (fun i j=>(electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd i j).fst)=
      electionRMTRingRawVertexLiteralSourceTransfer bound bound period := by
  have actual:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_TRANSFER_IS_same_RAW_VERTEX_transfer bound bound period factors empty occupied
  rw [actual]
  funext i j
  by_cases row : i=0 <;> by_cases col : j=0 <;>
    simp [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
      electionRMTRingBoundaryFactoredLiteralTransfer,electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,
      electionRMTRingBodySourceTableOps,row,col]

/-- Complete REAL high caller arithmetic projection, EVERY legal prefix.
Its pointed inputs are not replaced by zero or interpreted by analogy. -/
theorem election_ring_pointed_ENTIRE_protected_actual_RAW_SOURCE_OUTER_ordinary_EVERY_legal_prefix_IS_same_original_scalar_TRACE
    (bound : Nat) (initial : ElectionAVSourceCycleDual) : ∀ steps,steps≤bound→∃ result,
    electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBodySourcePromoted bound bound 1) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bound) steps initial=some result ∧
      result.fst=electionRMTRingOriginalRawScalarTraceRun bound steps initial.fst := by
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨initial,rfl,rfl⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,same⟩:=ih (by omega)
    obtain ⟨factors,read,empty,occupied⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries bound bound (steps+1) (Nat.zero_lt_succ _) within
    have matrix:=election_ring_pointed_ENTIRE_protected_RAW_SOURCE_factor_transfer_ordinary_matrix_IS_original_scalar_TRANSFER bound (steps+1) factors empty occupied
    have projection:=(election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_run_projects_EVERY_partial_POWER_AND_trace_output bound
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd) (steps+1) previous (electionAVBlockRingTop bound 1 (steps+1))).2
    rw [matrix,same] at projection
    refine ⟨_,?_,projection⟩
    rw [electionAVSourceBlockRingOuterRun,done,read]
    rfl

theorem election_ring_pointed_ENTIRE_complete_protected_actual_RAW_SOURCE_CALLER_ordinary_IS_same_FULL_original_scalar_TRACE
    (bound : Nat) (positive : 0<bound) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bound)=some result ∧
      result.fst=electionRMTRingOriginalRawScalarTraceRun bound bound [] := by
  obtain ⟨result,done,same⟩:=election_ring_pointed_ENTIRE_protected_actual_RAW_SOURCE_OUTER_ordinary_EVERY_legal_prefix_IS_same_original_scalar_TRACE bound ([],[]) bound (Nat.le_refl _)
  have legal : 0<1 ∧ 1≤bound:=by omega
  have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bound 1
  simp only [ite_eq_left legal] at reads
  refine ⟨result,?_,same⟩
  rw [electionAVSourceBlockRingCaller,reads.1,reads.2,Nat.div_one]
  exact done

/-- BOTH real complete callers are joined across their actual cutoffs:
low genuine pointed source versus FULL original high ordinary source.
The extra high period is an exact arithmetic zero tail; no low read is added. -/
theorem election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_has_FULL_original_high_CALLER_fixed_HOLE_semantics
    (bound : Nat) (positive : 0<bound) : ∃ low high,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some low ∧
    electionAVSourceBlockRingCaller (bound+1) 1 (electionRMTRingRawVertexSourceStock (bound+1))
      (electionRMTRingRawBodySourceStore (bound+1) (bound+1))=some high ∧
    ElectionRMTRingFixedPrivateHoleDualModels bound low high.fst := by
  obtain ⟨high,done,same⟩:=election_ring_pointed_ENTIRE_complete_protected_actual_RAW_SOURCE_CALLER_ordinary_IS_same_FULL_original_scalar_TRACE (bound+1) (Nat.zero_lt_succ _)
  have empty : ElectionRationalCycleBounded bound []:=fun _ absent=>False.elim (List.not_mem_nil absent)
  have model:=election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_ALL_prefixes_have_FULL_original_high_SOURCE_semantics bound positive ([],[]) [] ⟨fun _=>rfl,fun _=>rfl⟩ empty empty (bound+1)
  have tail:=election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_is_EXACTLY_stable_after_complete_period_schedule bound positive ([],[]) 1
  rw [tail] at model
  refine ⟨_,high,election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound positive,done,?_⟩
  rw [same]
  exact model

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_pointed_ENTIRE_actual_SOURCE_INNER_pointed_output_preserves_dictionary_UNIQUENESS
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.snd) (steps : Nat) :
    electionRationalCycleUnique (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd.snd := by
  induction steps with
  | zero=>exact unique
  | succ steps ih=>
    rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    by_cases eligible : 3≤period*(steps+1)
    · simp only [electionAVBlockRingInnerStep,ite_eq_left eligible]
      exact election_rational_cycle_ENTIRE_add_unique _ _
    · simpa only [electionAVBlockRingInnerStep,ite_eq_right eligible] using ih

theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_preserves_pointed_dictionary_UNIQUENESS
    (bound : Nat) (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.snd) :
    ∀ steps,electionRationalCycleUnique (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial).snd := by
  intro steps
  induction steps with
  | zero=>exact unique
  | succ steps ih=>exact election_ring_pointed_ENTIRE_actual_SOURCE_INNER_pointed_output_preserves_dictionary_UNIQUENESS bound _ (steps+1) _ ih _

/-- ENTIRE REAL pointed caller has the original fixed-hole R specification
at ALL WORDs, including empty/default/overflow keys. Its complete period
schedule, both hole placements and actual source domain were proved above. -/
theorem election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_POINTED_IS_FULL_original_fixed_HOLE_R_SPECIFICATION_ALL_WORDS
    (bound : Nat) (positive : 0<bound) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some result ∧
    electionRationalCycleUnique result.snd ∧
    ElectionAVNetworkWordSame result.snd (electionRMTRingFixedPrivateHoleSource bound
      (electionRMTRootedMarkedRBaseSpecificationDictionary (bound+1))) := by
  obtain ⟨low,high,lowDone,highDone,model⟩:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_has_FULL_original_high_CALLER_fixed_HOLE_semantics bound positive
  obtain ⟨original,originalDone,_,originalSame⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS (bound+1) (bound+1) (Nat.zero_lt_succ _) (Nat.le_refl _)
  have sameHigh : high=original:=Option.some.inj (highDone.symm.trans originalDone)
  rw [←sameHigh] at originalSame
  have originalModel:=election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality bound low _ _ model originalSame
  have actual:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound positive
  have sameLow : electionRMTRingGenuinePrivateHoleRawTraceRun bound bound ([],[])=low:=Option.some.inj (actual.symm.trans lowDone)
  refine ⟨low,lowDone,?_,?_⟩
  · rw [←sameLow]
    exact election_ring_pointed_ENTIRE_actual_genuine_RAW_TRACE_preserves_pointed_dictionary_UNIQUENESS bound ([],[]) List.nodup_nil bound
  · intro observe
    exact (originalModel.2 observe).trans (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound _ observe).symm

/-- The genuine bare pointed caller's success domain is EXACTLY its
original positive cutoff. A missing zero-cutoff read remains an error. -/
theorem election_ring_pointed_ENTIRE_actual_genuine_RAW_SOURCE_CALLER_success_IFF_original_positive_cutoff
    (bound : Nat) :
    (∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some result) ↔ 0<bound := by
  constructor
  · intro success
    by_cases positive : 0<bound
    · exact positive
    · have zero : bound=0:=by omega
      subst bound
      obtain ⟨result,done⟩:=success
      have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain 0 1 1
      have absent : ¬(0<1 ∧ 1≤0):=by omega
      simp only [ite_eq_right absent] at reads
      rw [electionAVSourceBlockRingCaller,reads.1] at done
      cases done
  · intro positive
    exact ⟨_,election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound positive⟩

/-- ALL orders/physical actions/containing cutoffs: COMPLETE real raw
pointed source getter counts the ENTIRE independent original graph/block/R
on the SAME protected Option population. No partial Phi trace is rounded. -/
theorem election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_SOURCE_CALLER_POINTED_getter_IS_FULL_normalized_original_fixed_HOLE_GRAPH_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some result ∧
    electionRationalCycleUnique result.snd ∧
    electionRationalCycleGet result.snd (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalFixedPrivateHoleGlobalRListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨low,high,lowDone,highDone,model⟩:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_has_FULL_original_high_CALLER_fixed_HOLE_semantics bound positive
  obtain ⟨actualLow,actualDone,unique,_⟩:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_POINTED_IS_FULL_original_fixed_HOLE_R_SPECIFICATION_ALL_WORDS bound positive
  have sameLow : actualLow=low:=Option.some.inj (actualDone.symm.trans lowDone)
  rw [sameLow] at unique
  obtain ⟨canonicalHigh,canonicalDone,canonical⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_has_BOTH_complete_source_alphabets (bound+1) (bound+1) (Nat.zero_lt_succ _)
  have sameHigh : canonicalHigh=high:=Option.some.inj (canonicalDone.symm.trans highDone)
  rw [sameHigh] at canonical
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have wordSame : ElectionAVNetworkWordSame low.snd (electionRMTRingFixedPrivateHoleSource bound high.fst):=
    fun observe=>(model.2 observe).trans (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound high.fst observe).symm
  have derivativeUnique : electionRationalCycleUnique (electionRMTRingFixedPrivateHoleSource bound high.fst):=election_rational_cycle_ENTIRE_add_unique bound _
  have getter:=wordSame (fun word=>if word=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,
    election_rational_cycle_ENTIRE_observation_actual_get _ derivativeUnique] at getter
  rw [election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient bound high.fst
    canonical.1.1 canonical.1.2.1 key (ggf_profile_word_ordered _) (by rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within)] at getter
  obtain ⟨counted,countedDone,count⟩:=election_ring_pointed_ENTIRE_actual_RAW_SOURCE_CALLER_fixed_private_HOLE_coefficient_IS_FULL_original_GRAPH_R_hole_count vertices permutation bound (bound+1) within (Nat.le_refl _)
  have sameCount : high=counted:=Option.some.inj (highDone.symm.trans countedDone)
  rw [←sameCount] at count
  exact ⟨low,lowDone,unique,getter.trans count⟩

/-- One FINAL exact Counter/native extraction after the ENTIRE real
pointed period sum gives the whole original fixed-hole graph/R count. -/
theorem election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_SOURCE_CALLER_POINTED_native_INTEGER_IS_ENTIRE_original_fixed_HOLE_GRAPH_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some result ∧
    (electionRationalCycleGet result.snd (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTOriginalFixedPrivateHoleGlobalRListing vertices permutation⟩ := by
  obtain ⟨result,done,_,count⟩:=election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_SOURCE_CALLER_POINTED_getter_IS_FULL_normalized_original_fixed_HOLE_GRAPH_R_count vertices permutation bound positive within
  refine ⟨result,done,?_⟩
  rw [count,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original whole graph/actual block/actual internal R, with the SAME
graph-intrinsic protected boundary predicate already used by original
pointed BODY ports. No source image or grammar predicate enters here. -/
abbrev ElectionRMTRootedOriginalProtectedGraphR {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionRMTRootedOriginalFixedMarkedGraphR (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation data.fst}

abbrev ElectionRMTRootedIndependentProtectedGraphRSource {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionRMTRootedIndependentFixedMarkedRSource (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkProtectedFrameDomain data.fst.fst.physical}

/-- Independent physical compiler: same original graft, actual block and
independently supplied fixed internal R. The canonical reverse is unused. -/
noncomputable def electionRMTRootedIndependentProtectedGraphRCompile {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation) :
    ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation :=
  ⟨⟨electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst,
    (electionRMTRootedGraftFixedBlockRLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst).forward source.val.snd⟩,by
    change ElectionNetworkProtectedFrameDomain
      (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
        (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst)).fst.physical
    exact Eq.mpr (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
      ElectionNetworkProtectedFrameDomain value.fst.physical)
      ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.val.fst)) source.property⟩

/-- BOTH global protected physical graph/R maps, restricting only the
literal original block/owner predicate, with no desired grammar premise. -/
noncomputable def electionRMTRootedProtectedWholeOriginalGraphRSourceLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation)
      (ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation) :=
  markedSubtypeLabels (electionRMTRootedWholeOriginalFixedMarkedRSourceLabels (sumListing guards vertices)
    (electionNetworkProtectedAction permutation))
    (fun source=>ElectionNetworkProtectedFrameDomain source.fst.fst.physical)
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst) (by
      intro source
      change ElectionNetworkProtectedFrameDomain
        (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
          (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.fst)).fst.physical↔
        ElectionNetworkProtectedFrameDomain source.fst.fst.physical
      exact Iff.of_eq (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
        ElectionNetworkProtectedFrameDomain value.fst.physical)
        ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.fst)))

theorem election_ring_rooted_HOLE_ENTIRE_forward_map_IS_actual_independent_physical_GRAPH_R_compile
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation) :
    (electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).forward source=
      electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source := rfl

theorem election_ring_rooted_HOLE_ENTIRE_original_GRAPH_R_extract_independent_compile_IS_same_WHOLE_graph_and_R
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation) :
    electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation
      ((electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).backward graph)=graph :=
  (electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).right_inverse graph

theorem election_ring_rooted_HOLE_ENTIRE_independent_physical_GRAPH_R_compile_extract_IS_same_ALL_source_data
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation) :
    (electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).backward
      (electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source)=source :=
  (electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).left_inverse source

theorem election_ring_rooted_HOLE_ENTIRE_independent_compile_preserves_literal_WHOLE_GRAPH_actual_BLOCK_and_EVERY_R_member
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation) :
    (electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source).val.fst.val.fst.val=
      electionBlockTreePhysicalGraftGraph source.val.fst.fst.physical source.val.fst.snd.val ∧
    (electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source).val.fst.val.snd.val=
      source.val.fst.fst.physical.base ∧
    ∀ v : {v : Sum P U // source.val.fst.fst.physical.base v},
      ElectionRMTActualRingHasVertex
        (electionRMTIntrinsicPortGraph (electionRMTRootedOriginalInducedBaseFixedGraph (sumListing guards vertices)
          (electionNetworkProtectedAction permutation) (electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source).val.fst).val.val)
        (electionRMTRootedIndependentProtectedGraphRCompile guards vertices permutation source).val.snd.val v ↔
      ElectionRMTActualRingHasVertex
        (electionRMTIntrinsicPortGraph (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
          (electionNetworkProtectedAction permutation) source.val.fst).val.val) source.val.snd.val v := by
  refine ⟨rfl,rfl,?_⟩
  exact election_ring_rooted_graft_ENTIRE_original_FORWARD_preserves_SAME_physical_R_membership
    (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val

/-- Literal original graph condition: each protected hole is in the
actual marked block, and no ordinary vertex belongs to its owner fibre. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_domain_IS_actual_BLOCK_membership_and_NO_ordinary_guard_owner
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalFixedMarkedGraphR (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)) :
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst ↔
      (∀ p,graph.fst.val.snd.val (Sum.inl p)) ∧ ∀ u p,
        (electionOriginalBlockOwner graph.fst.val.fst.property.2.1 graph.fst.val.snd.property.1 (Sum.inr u)).val≠Sum.inl p :=
  election_network_reverse_ENTIRE_intrinsic_GRAPH_domain_IS_literal_original_BLOCK_and_BOUNDARY_owner guards vertices permutation graph.fst

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_HOLE_ENTIRE_graph_isomorphisms_equal_from_BOTH_actual_vertex_coordinates
    {V W : Type} {G : V→V→Prop} {H : W→W→Prop} (first last : GraphIso G H)
    (forward : first.forward=last.forward) (backward : first.backward=last.backward) : first=last := by
  cases first
  cases last
  cases forward
  cases backward
  rfl

/-- Literal induced protected base and actual original BODY are the same
physical graph under the exact protected-base coordinates. -/
noncomputable def electionRMTRootedProtectedGraftBaseBodyGraphIso {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    GraphIso (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices) (electionNetworkProtectedAction permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩).val.val
      (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data).val.val where
  forward:=(electionNetworkProtectedBaseLabels frame.physical).forward
  backward:=(electionNetworkProtectedBaseLabels frame.physical).backward
  left_inverse:=(electionNetworkProtectedBaseLabels frame.physical).left_inverse
  right_inverse:=(electionNetworkProtectedBaseLabels frame.physical).right_inverse
  edge_iff:=by
    intro a b
    change data.val.base a b↔data.val.base
      ((electionNetworkProtectedBaseLabels frame.physical).backward ((electionNetworkProtectedBaseLabels frame.physical).forward a))
      ((electionNetworkProtectedBaseLabels frame.physical).backward ((electionNetworkProtectedBaseLabels frame.physical).forward b))
    have first:=(electionNetworkProtectedBaseLabels frame.physical).left_inverse a
    have last:=(electionNetworkProtectedBaseLabels frame.physical).left_inverse b
    exact Iff.of_eq ((congrArg (fun v=>data.val.base v
      ((electionNetworkProtectedBaseLabels frame.physical).backward ((electionNetworkProtectedBaseLabels frame.physical).forward b))) first).trans
      (congrArg (fun v=>data.val.base a v) last)).symm

/-- BOTH action directions are the actual original return on SAME labels.
This identifies the complete fixed-R fibre, not only the unmarked graph. -/
theorem election_ring_rooted_HOLE_ENTIRE_protected_BASE_BODY_graph_conjugacy_IS_same_actual_return_action
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    (electionRMTRootedProtectedGraftBaseBodyGraphIso guards vertices permutation frame data).symm.trans
      ((electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
        (electionNetworkProtectedAction permutation) ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)).trans
        (electionRMTRootedProtectedGraftBaseBodyGraphIso guards vertices permutation frame data))=
      electionRMTOriginalPhysicalFixedGraphIso _ (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data) := by
  apply election_ring_rooted_HOLE_ENTIRE_graph_isomorphisms_equal_from_BOTH_actual_vertex_coordinates
  · funext v
    cases v <;> rfl
  · funext v
    cases v <;> rfl

/-- The independently supplied actual fixed R survives protected-base
relabeling in BOTH directions, through its complete original graph action. -/
noncomputable def electionRMTRootedProtectedGraftActualRBodyLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    LabelIso (ElectionRMTRootedIndependentFixedBlockR (sumListing guards vertices) (electionNetworkProtectedAction permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
      (ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _
        (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data))) :=
  (electionRMTActualFixedRConjugacyLabels (electionRMTRootedProtectedGraftBaseBodyGraphIso guards vertices permutation frame data)
    (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
      (electionNetworkProtectedAction permutation) ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩))).trans
    (fiberEqualityLabels (fun action=>ElectionRMTActualFixedR action)
      (election_ring_rooted_HOLE_ENTIRE_protected_BASE_BODY_graph_conjugacy_IS_same_actual_return_action guards vertices permutation frame data))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EACH protected physical graft/R becomes the complete original BODY/R
and independent complete WHOLE child section on ordinary labels. -/
noncomputable def electionRMTRootedProtectedFixedFrameRBodyChildLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionRMTRootedFixedFrameGraftR (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      (electionNetworkProtectedFixedFrame permutation frame))
      (ElectionRMTOriginalGlobalFixedMarkedR (sumListing guards (subtypeListing vertices frame.physical.base))
        (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame) :=
  (sigmaFiberwiseLabels
    (fun data=>ElectionRMTRootedIndependentFixedBlockR (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
    (fun data=>ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _
      ((electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame).forward data).fst))
    (electionRMTRootedProtectedGraftActualRBodyLabels guards vertices permutation frame)).trans
    ((dependentSigmaReindexLabels (electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame)
      (fun pair=>ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      ((electionRMTRootedGraphRChildPairLabels _).trans (productTransportLabels
        (electionRMTOriginalGlobalFixedRByGraphLabels (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))).symm
        (LabelIso.identity (ElectionBlockTreeFixedWholeChildSection vertices permutation frame)))))

def electionRMTRootedProtectedRSourceFixedFrameLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation)
      (Sigma (fun frame : {frame : ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation) //
        ElectionNetworkProtectedFrameDomain frame.physical}=>
        ElectionRMTRootedFixedFrameGraftR (sumListing guards vertices) (electionNetworkProtectedAction permutation) frame.val)) where
  forward source:=⟨⟨source.val.fst.fst,source.property⟩,⟨source.val.fst.snd,source.val.snd⟩⟩
  backward data:=⟨⟨⟨data.fst.val,data.snd.fst⟩,data.snd.snd⟩,data.fst.property⟩
  left_inverse source:=by rcases source with ⟨⟨⟨_,_⟩,_⟩,_⟩;rfl
  right_inverse data:=by rcases data with ⟨⟨_,_⟩,⟨_,_⟩⟩;rfl

/-- ALL original physical protected frames are recovered as the complete
independent ordinary-frame BODY/R and WHOLE-child populations. -/
noncomputable def electionRMTRootedProtectedRSourceOrdinaryBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRSource guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedMarkedR (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionRMTRootedProtectedRSourceFixedFrameLabels guards vertices permutation).trans
    (((dependentSigmaReindexLabels (electionNetworkIntrinsicProtectedFrameLabels (P:=P) permutation).symm
      (fun frame=>ElectionRMTRootedFixedFrameGraftR (sumListing guards vertices)
        (electionNetworkProtectedAction (P:=P) permutation) frame.val)).symm).trans
      (fiberwiseLabelIso (electionRMTRootedProtectedFixedFrameRBodyChildLabels guards vertices permutation)))

/-- ENTIRE original guarded whole-graph/actual-block/internal-R stock,
with BOTH independent BODY/R ×WHOLE-child maps and no source grammar. -/
noncomputable def electionRMTRootedOriginalProtectedGraphRBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedMarkedR (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionRMTRootedProtectedWholeOriginalGraphRSourceLabels guards vertices permutation).symm.trans
    (electionRMTRootedProtectedRSourceOrdinaryBodyChildLabels guards vertices permutation)

noncomputable def electionRMTRootedOriginalProtectedGraphRListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation) :=
  subtypeListing (electionRMTRootedOriginalFixedMarkedGraphRListing (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation))
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst)

noncomputable def electionRMTRootedProtectedRBodyChildPopulationListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
      ElectionRMTOriginalGlobalFixedMarkedR (sumListing guards (subtypeListing vertices frame.physical.base))
        (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  sigmaListing (electionBlockTreeFixedPhysicalFrameListing vertices permutation) (fun frame=>
    productListing (electionRMTOriginalGlobalFixedMarkedRListing (sumListing guards (subtypeListing vertices frame.physical.base))
      (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))
      (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame))

/-- ALL original protected whole graphs occur exactly once, with the
entire genuine BODY/R stock and every actual returned WHOLE child factor. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_R_count_IS_FULL_independent_physical_frame_SUM
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing guards vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile
          (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let labels:=electionRMTRootedOriginalProtectedGraphRBodyChildLabels guards vertices permutation
  have count:=cardinality_bijection ⟨electionRMTRootedOriginalProtectedGraphRListing guards vertices permutation⟩
    ⟨electionRMTRootedProtectedRBodyChildPopulationListing guards vertices permutation⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases:=fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>electionRMTOriginalGlobalFixedMarkedRListing
    (sumListing guards (subtypeListing vertices frame.physical.base))
    (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation
  have grouped:=cardinality_sigma frames (fun frame=>⟨productListing (bases frame) (children frame)⟩)
    ⟨electionRMTRootedProtectedRBodyChildPopulationListing guards vertices permutation⟩
  refine count.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  refine (cardinality_product ⟨bases frame⟩ ⟨children frame⟩ ⟨productListing (bases frame) (children frame)⟩).trans ?_
  rw [election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator,
    election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRootedSingleGuardOptionLabels (U : Type) : LabelIso (Sum Unit U) (Option U) where
  forward v:=match v with | .inl _=>none | .inr u=>some u
  backward v:=match v with | none=>.inl () | some u=>.inr u
  left_inverse v:=by cases v with | inl p=>cases p;rfl | inr u=>rfl
  right_inverse v:=by cases v <;> rfl

/-- One actual protected guard IS the SAME original fixed none, with
all ordinary labels, cycle lengths and the complete return preserved. -/
theorem election_ring_rooted_HOLE_ENTIRE_single_guard_PROFILE_is_original_fixed_NONE_inventory
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (actualPermutationNumericProfile (sumListing unitListing vertices) (electionNetworkProtectedAction (P:=Unit) permutation)).multiplicity=
      (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity := by
  exact permutation_orbit_inventory_relabel (sumListing unitListing vertices) (optionListing vertices)
    (electionRMTRootedSingleGuardOptionLabels U) (electionNetworkProtectedAction permutation) (protectedOptionLabels permutation)
    (fun v=>by cases v <;> rfl)

/-- Genuine original BODY/R count with one physical fixed private none.
Its source denominator will be the ordinary profile centralizer. -/
noncomputable def electionRMTRootedPrivateHoleBodyNumericCount (profile : NumericCycleProfile) : Nat :=
  electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile
    (optionListing (numericCycleProfileVertexListing profile)) (protectedOptionLabels (numericCycleProfilePermutation profile)))

theorem election_ring_rooted_HOLE_ENTIRE_private_BODY_R_numeric_count_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) :
    electionRMTRootedPrivateHoleBodyNumericCount first=electionRMTRootedPrivateHoleBodyNumericCount last := by
  apply election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant
  exact election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) last
    ((numeric_cycle_profile_permutation_inventory first).trans same)

theorem election_ring_rooted_HOLE_ENTIRE_single_guard_BODY_R_count_IS_genuine_original_fixed_NONE_numeric_count
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile
      (sumListing unitListing vertices) (electionNetworkProtectedAction (P:=Unit) permutation))=
      electionRMTRootedPrivateHoleBodyNumericCount (actualPermutationNumericProfile vertices permutation) := by
  apply election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant
  exact (election_ring_rooted_HOLE_ENTIRE_single_guard_PROFILE_is_original_fixed_NONE_inventory vertices permutation).trans
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)

/-- Original protected whole graph/block/R count at ALL physical orders,
now with its exact genuine fixed-hole BODY coefficient on ordinary labels. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_R_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTRootedPrivateHoleBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  rw [election_ring_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_R_count_IS_FULL_independent_physical_frame_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  rw [election_ring_rooted_HOLE_ENTIRE_single_guard_BODY_R_count_IS_genuine_original_fixed_NONE_numeric_count]

/-- The exact graph-count input for real pointed raw sources, at EVERY
ordinary numeric profile. This bridges physical none and the BODY counter. -/
theorem election_ring_rooted_HOLE_ENTIRE_numeric_fixed_NONE_BODY_R_stock_count_IS_genuine_BODY_counter
    (profile : NumericCycleProfile) :
    finiteCardinality ⟨electionRMTOriginalFixedPrivateHoleGlobalRListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)⟩=electionRMTRootedPrivateHoleBodyNumericCount profile := by
  exact election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator
    (optionListing (numericCycleProfileVertexListing profile)) (protectedOptionLabels (numericCycleProfilePermutation profile))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTRootedPrivateHoleBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionRMTRootedPrivateHoleMarkedRPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionRMTRootedPrivateHoleMarkedRNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTRootedPrivateHoleBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_ring_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩=
      electionRMTRootedPrivateHoleMarkedRPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTRootedPrivateHoleBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_ring_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_R_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns vertices permutation).trans
    (moved.trans grouped)

theorem election_ring_rooted_HOLE_graft_ENTIRE_ALL_actual_R_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRMTRootedPrivateHoleMarkedRPrivateHistogramSourceCount vertices permutation=
      electionRMTRootedPrivateHoleMarkedRNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTRootedPrivateHoleBodyNumericCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_ring_rooted_HOLE_ENTIRE_private_BODY_R_numeric_count_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTRootedPrivateHoleBodyNumericCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionRMTRootedPrivateHoleMarkedRPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionRMTRootedPrivateHoleMarkedRSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionRMTRootedPrivateHoleMarkedRNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_ring_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩=
      electionRMTRootedPrivateHoleMarkedRNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_ring_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_ring_rooted_HOLE_graft_ENTIRE_ALL_actual_R_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRMTRootedPrivateHoleBodyNumericCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionRMTRootedPrivateHoleMarkedRNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_ring_rooted_HOLE_graft_ENTIRE_R_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTRootedPrivateHoleBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTRootedPrivateHoleBodyNumericCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_ring_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_R_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedPrivateHoleMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionRMTRootedPrivateHoleMarkedRNormalizedSourceConvolution profile := by
  unfold electionRMTRootedPrivateHoleMarkedRNumericSourceCount electionRMTRootedPrivateHoleMarkedRNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_ring_rooted_HOLE_graft_ENTIRE_R_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_ring_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_R_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedPrivateHoleMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_ring_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_R_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_ring_rooted_HOLE_graft_ENTIRE_original_R_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient first=electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient second := by
  unfold electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient
  rw [election_ring_rooted_HOLE_ENTIRE_private_BODY_R_numeric_count_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_ring_rooted_HOLE_graft_ENTIRE_original_R_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient profile := by
  unfold electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_ring_rooted_HOLE_graft_ENTIRE_original_R_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word)))

theorem election_ring_rooted_HOLE_graft_ENTIRE_actual_R_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_ring_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_R_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedPrivateHoleMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_ring_rooted_HOLE_graft_ENTIRE_actual_R_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_ring_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_R_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_ring_rooted_HOLE_graft_ENTIRE_original_R_BLOCK_word_coefficient]
  rfl

/-- GENUINE articulation substitution counts the ENTIRE original whole
all-valid graph with its actual support block and fixed internal R, on every
physical permutation. BOTH independent graft inverses justify this count. -/
theorem election_ring_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_ring_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_ring_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_R_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_ring_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ := by
  rw [election_ring_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_R_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionRMTRootedPrivateHoleMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_ring_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_R_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionRMTRootedPrivateHoleMarkedRBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_ring_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedPrivateHoleMarkedRNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_ring_rooted_HOLE_graft_ENTIRE_actual_R_SOURCE_COMPOSE_all_outer_keys bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_ring_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedPrivateHoleMarkedRBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_ring_rooted_HOLE_graft_ENTIRE_original_R_BLOCK_word_coefficient]
  rfl


/-- Every containing global cutoff counts the SAME entire protected
original WHOLE graph/block/R population, with full ordinary centralizer. -/
theorem election_ring_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_R_count_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_ring_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_R_count_IS_complete_numeric_cycle_SOURCE_operator]
  exact election_ring_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    bound (actualPermutationNumericProfile vertices permutation) (by rw [actual_permutation_numeric_profile_weight];exact within)

/-- Complete source alphabet is derived from the genuine BODY counter. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_BODY_R_specification_has_FULL_canonical_source_alphabet
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  change ElectionAVNetworkCycleTableCanonical bound (electionRMTNativeIndexComponent bound electionRMTRootedPrivateHoleBodyNumericCount)
  exact ⟨election_rmt_sparse_ENTIRE_native_component_unique _ _,election_rmt_sparse_ENTIRE_native_component_ordered _ _,
    election_rmt_sparse_ENTIRE_native_component_positive_keys _ _,election_rational_cycle_ENTIRE_clean_bounded _ _⟩

theorem election_ring_rooted_HOLE_ENTIRE_original_BODY_R_specification_ALL_numeric_getters
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then mkRat (electionRMTRootedPrivateHoleBodyNumericCount profile : Int)
        (numericCycleCentralizerFactor profile) else 0 := by
  exact election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionRMTRootedPrivateHoleBodyNumericCount
    election_ring_rooted_HOLE_ENTIRE_private_BODY_R_numeric_count_inventory_invariant profile

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A protected owner's entire physical fibre consists of that guard.
This follows from the original block/owner condition, before any compiler. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_protected_owner_fibre_IS_singleton
    {P U : Type} (frame : ElectionBlockTreePhysicalFrame (Sum P U))
    (domain : ElectionNetworkProtectedFrameDomain frame) (p : P) (v : Sum P U)
    (owner : (frame.owner v).val=Sum.inl p) : v=Sum.inl p := by
  cases v with
  | inl q=>
    have pin:=congrArg Subtype.val (frame.pins ⟨Sum.inl q,domain.1 q⟩)
    exact pin.symm.trans owner
  | inr u=>exact False.elim (domain.2 u p owner)

/-- No child edge exists at the protected hole in ANY original guarded
whole graph/R object. Its entire original graph and central block remain. -/
theorem election_ring_rooted_HOLE_ENTIRE_original_graph_has_NO_child_edge_at_protected_guard
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalProtectedGraphR guards vertices permutation) (p : P) (a b : Sum P U)
    (first : ((electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation) graph.val.fst).fst.physical.owner a).val=Sum.inl p)
    (last : ((electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation) graph.val.fst).fst.physical.owner b).val=Sum.inl p) :
    ¬graph.val.fst.val.fst.val a b := by
  have aa:=election_ring_rooted_HOLE_ENTIRE_original_protected_owner_fibre_IS_singleton _ graph.property p a first
  have bb:=election_ring_rooted_HOLE_ENTIRE_original_protected_owner_fibre_IS_singleton _ graph.property p b last
  intro edge
  rw [aa,bb] at edge
  exact graph.val.fst.val.fst.property.1 _ edge

/-- ALL WORDs of the actual complete bare pointed CALLER are the genuine
fixed-hole BODY/R source. The input counter is independently counted above. -/
theorem election_ring_rooted_HOLE_ENTIRE_complete_actual_POINTED_RAW_CALLER_IS_original_BODY_R_specification_ALL_WORDS
    (bound : Nat) (positive : 0<bound) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some result ∧
    electionRationalCycleUnique result.snd ∧
    ElectionAVNetworkWordSame result.snd (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨result,done,unique,pointed⟩:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_POINTED_IS_FULL_original_fixed_HOLE_R_SPECIFICATION_ALL_WORDS bound positive
  have old:=election_ring_rooted_trace_ENTIRE_independent_original_R_BASE_specification_has_complete_source_alphabet (bound+1)
  have derivative:=election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound _ old.2.2.1
  have specification:=election_ring_rooted_HOLE_ENTIRE_original_BODY_R_specification_has_FULL_canonical_source_alphabet bound
  have same : ElectionAVNetworkWordSame
      (electionRMTRingFixedPrivateHoleSource bound (electionRMTRootedMarkedRBaseSpecificationDictionary (bound+1)))
      (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
    apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ derivative.1 specification.1
      derivative.2.1 specification.2.1 derivative.2.2.1 specification.2.2.1 derivative.2.2.2 specification.2.2.2
    intro profile within
    let vertices:=numericCycleProfileVertexListing profile
    let permutation:=numericCycleProfilePermutation profile
    have fits : vertices.elements.length≤bound:=by rw [numeric_cycle_profile_vertex_weight];exact within
    obtain ⟨counted,countedDone,_,count⟩:=election_ring_pointed_ENTIRE_COMPLETE_actual_genuine_RAW_SOURCE_CALLER_POINTED_getter_IS_FULL_normalized_original_fixed_HOLE_GRAPH_R_count vertices permutation bound positive fits
    have chosen : counted=result:=Option.some.inj (countedDone.symm.trans done)
    rw [chosen] at count
    have inventory : (actualPermutationNumericProfile vertices permutation).multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
    rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory,
      election_ring_rooted_HOLE_ENTIRE_numeric_fixed_NONE_BODY_R_stock_count_IS_genuine_BODY_counter] at count
    have basis:=pointed (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
    rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,
      election_rational_cycle_ENTIRE_observation_actual_get _ derivative.1] at basis
    rw [election_ring_rooted_HOLE_ENTIRE_original_BODY_R_specification_ALL_numeric_getters,ite_eq_left within]
    exact basis.symm.trans count
  exact ⟨result,done,unique,fun observe=>(pointed observe).trans (same observe)⟩

/-- ACTUAL complete pointed raw caller + literal articulation Compose
counts the ENTIRE original protected-hole WHOLE graph/actual block/internal-R
population, at EVERY action/order/containing global cutoff. No child is
attached at the protected hole; only ordinary BODY labels receive X. -/
theorem election_ring_rooted_HOLE_ENTIRE_actual_POINTED_RAW_CALLER_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_R_count_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) : ∃ body,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some body ∧
    electionRationalCycleGet (electionRationalCycleCompose bound body.snd (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨body,done,_,same⟩:=election_ring_rooted_HOLE_ENTIRE_complete_actual_POINTED_RAW_CALLER_IS_original_BODY_R_specification_ALL_WORDS bound positive
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have compose : ElectionAVNetworkWordSame
      (electionRationalCycleCompose bound body.snd (electionBlockTreeActualRootedArticulationSource bound))
      (electionRationalCycleCompose bound (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)
        (electionBlockTreeActualRootedArticulationSource bound)) := by
    intro observe
    rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
    exact same _
  have getter:=compose (fun word=>if word=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at getter
  exact ⟨body,done,getter.trans (election_ring_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_R_count_ALL_global_N vertices permutation bound within)⟩

/-- One FINAL exact native extraction of the complete real pointed
BODY caller/whole-articulation source gives the SAME entire original
protected-hole whole graph/block/R count, for ALL containing cutoffs. -/
theorem election_ring_rooted_HOLE_ENTIRE_actual_POINTED_RAW_CALLER_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_R_count_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) : ∃ body,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some body ∧
    (electionRationalCycleGet (electionRationalCycleCompose bound body.snd (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ := by
  obtain ⟨body,done,count⟩:=election_ring_rooted_HOLE_ENTIRE_actual_POINTED_RAW_CALLER_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_R_count_ALL_global_N vertices permutation bound positive within
  refine ⟨body,done,?_⟩
  rw [count,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original physical BODY graph counts make the ordinary source getter
independent of every containing cutoff, including all promotion seeds. -/
theorem election_ring_production_POINTED_ENTIRE_genuine_BODY_ordinary_numeric_getter_independent_of_containing_cutoffs
    (letter : ElectionRMTRingForwardLetter) (profile : NumericCycleProfile) (first last : Nat)
    (firstFits : numericCycleProfileWeight profile≤first) (lastFits : numericCycleProfileWeight profile≤last) :
    electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter first) (unrestrictedCycleProfileWord profile)=
    electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter last) (unrestrictedCycleProfileWord profile) := by
  let vertices:=numericCycleProfileVertexListing profile
  let labels:=numericCycleProfilePermutation profile
  have firstWithin : vertices.elements.length≤first:=by rw [numeric_cycle_profile_vertex_weight];exact firstFits
  have lastWithin : vertices.elements.length≤last:=by rw [numeric_cycle_profile_vertex_weight];exact lastFits
  have inventory : (actualPermutationNumericProfile vertices labels).multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  have cde (tag : ElectionOriginalCDEParallelTag) :
      electionRationalCycleGet (electionRationalCycleAdd first [electionNetworkOriginalCDEBareSourceIndex tag false first,electionRationalCycleOne]) (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRationalCycleAdd last [electionNetworkOriginalCDEBareSourceIndex tag false last,electionRationalCycleOne]) (unrestrictedCycleProfileWord profile) := by
    have unique (bound : Nat) : ∀ table,table∈[electionNetworkOriginalCDEBareSourceIndex tag false bound,electionRationalCycleOne]→electionRationalCycleUnique table := by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded tag false bound).1
      · exact election_rational_cycle_ENTIRE_one_unique
    rw [election_rational_cycle_ENTIRE_add_get first _ (unique first),election_rational_cycle_ENTIRE_add_get last _ (unique last),
      ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤first by rw [unrestricted_profile_word_weight];exact firstFits),
      ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤last by rw [unrestricted_profile_word_weight];exact lastFits)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    have f:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter tag false vertices labels first firstWithin
    have l:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter tag false vertices labels last lastWithin
    rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at f l
    rw [f,l]
  rcases letter with ⟨letter,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  · have f:=election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter vertices labels first firstWithin
    have l:=election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter vertices labels last lastWithin
    rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at f l
    simpa only [electionRMTRingOriginalForwardBodyCharacterSource,ite_true,electionNetworkOriginalPABareSourceIndex] using f.symm.trans l
  · simpa only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using cde ⟨10,by simp⟩
  · simpa only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using cde ⟨14,by simp⟩

/-- The complete N ordinary BODY dictionary equals the actual truncation
of its containing source. The equality is derived from original counts. -/
theorem election_ring_production_POINTED_ENTIRE_ordinary_BODY_low_cutoff_IS_actual_Adams_ONE_of_containing_source_ALL_WORDS
    (bound high : Nat) (contains : bound≤high) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame (electionRMTRingOriginalForwardBodyCharacterSource letter bound)
      (electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter high) 1) := by
  have low:=election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet bound letter
  have upper:=election_ring_rooted_trace_ENTIRE_original_BARE_BODY_RAP_C_E_sources_have_complete_alphabet high letter
  have truncated:=election_ring_rooted_trace_ENTIRE_actual_BARE_BODY_Adams_source_alphabet bound high 1 (by omega) letter
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ low.1 truncated.1 low.2.1 truncated.2.1
    low.2.2.1 truncated.2.2.1 low.2.2.2 truncated.2.2.2
  intro profile within
  rw [election_rational_cycle_ENTIRE_Adams_FULL_get bound _ upper.1 1 (by omega) _ (ggf_profile_word_ordered _),
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound ∧ (∀ length,length∈unrestrictedCycleProfileWord profile→1∣length) from
      ⟨by rw [unrestricted_profile_word_weight];exact within,fun length _=>⟨length,by simp⟩⟩)]
  have quotient : standaloneUnlabeledQuotientWord 1 (unrestrictedCycleProfileWord profile)=unrestrictedCycleProfileWord profile:=by
    simp only [standaloneUnlabeledQuotientWord,Nat.div_one]
    change sortedMassList ((unrestrictedCycleProfileWord profile).map id)=unrestrictedCycleProfileWord profile
    rw [List.map_id]
    apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (ggf_profile_word_ordered _)
    funext length
    exact (sorted_mass_list_permutation _).count_eq length
  rw [quotient]
  exact election_ring_production_POINTED_ENTIRE_genuine_BODY_ordinary_numeric_getter_independent_of_containing_cutoffs letter profile bound high within (Nat.le_trans within contains)

/-- The exact ordinary N/N+1 field of the genuine pointed raw source is
joined to the N source used by production, in both complete input columns. -/
theorem election_ring_production_POINTED_ENTIRE_genuine_RAW_BODY_BOTH_columns_ARE_same_original_production_BODY
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordDualSame (electionRMTRingGenuinePrivateHoleBodyDual bound letter)
      (electionRMTRingOriginalForwardBodyCharacterSource letter bound,electionRMTRingOriginalForwardBodyPrivateHoleSource letter bound) := by
  exact ⟨fun observe=>(election_ring_production_POINTED_ENTIRE_ordinary_BODY_low_cutoff_IS_actual_Adams_ONE_of_containing_source_ALL_WORDS
    bound (bound+1) (by omega) letter observe).symm,fun _=>rfl⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Both source columns undergo the SAME original substitution, holding
the articulation stock fixed, followed by Adams and the literal p1 mask. -/
def ElectionRMTRingRootedLevelDualModels (bound level : Nat) (actual raw : ElectionAVSourceCycleDual) : Prop :=
  ElectionAVNetworkWordSame actual.fst (electionRMTRingGenuineRootedLevelSource bound level raw.fst) ∧
  ElectionAVNetworkWordSame actual.snd (electionRMTRingGenuineRootedLevelSource bound level raw.snd)

theorem election_ring_production_POINTED_ENTIRE_actual_BOTH_DUAL_ops_preserve_genuine_LEVEL_SOURCE
    (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound) (electionAVNetworkCycleDualOps bound)
      (ElectionRMTRingRootedLevelDualModels bound level) := by
  have zero:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level
  have one:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ONE bound level
  refine ⟨⟨fun o=>(zero o).symm,fun o=>(zero o).symm⟩,⟨fun o=>(one o).symm,fun o=>(zero o).symm⟩,?_,?_,?_⟩
  · intro a b xs ys first related
    have rows (pointed : Bool) : ElectionAVNetworkRelatedLists ElectionAVNetworkWordSame
        (xs.map (electionAVSourceDualColumn pointed))
        (ys.map (fun raw=>electionRMTRingGenuineRootedLevelSource bound level (electionAVSourceDualColumn pointed raw))) := by
      induction related with
      | nil=>exact .nil
      | cons head rest ih=>cases pointed <;> exact .cons (by first | exact head.1 | exact head.2) ih
    constructor
    · have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons first.1 (rows false))
      intro observe
      exact (added observe).trans (by
        simpa only [List.map_cons,List.map_map,Function.comp_def,electionAVSourceDualColumn,electionAVNetworkCycleDualOps,electionAVSourceCycleDualAdd] using
          (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD bound level positive (b.fst::ys.map Prod.fst) observe).symm)
    · have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons first.2 (rows true))
      intro observe
      exact (added observe).trans (by
        simpa only [List.map_cons,List.map_map,Function.comp_def,electionAVSourceDualColumn,electionAVNetworkCycleDualOps,electionAVSourceCycleDualAdd] using
          (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD bound level positive (b.snd::ys.map Prod.snd) observe).symm)
  · intro a b same scalar
    constructor
    · intro observe
      exact (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same.1 scalar observe).trans
        (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_SCALE bound level positive b.fst scalar observe).symm
    · intro observe
      exact (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same.2 scalar observe).trans
        (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_SCALE bound level positive b.snd scalar observe).symm
  · intro a b c d first second
    constructor
    · intro observe
      exact (election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.1 second.1 observe).trans
        (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL bound level positive c.fst d.fst observe).symm
    · have firstTerm:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.2 second.1
      have secondTerm:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.1 second.2
      have actualSum:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons firstTerm (.cons secondTerm .nil))
      have transformSum:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD bound level positive
        [electionRationalCycleMul bound c.snd d.fst,electionRationalCycleMul bound c.fst d.snd]
      have transformTerms:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL bound level positive c.snd d.fst)
          (.cons (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL bound level positive c.fst d.snd) .nil))
      intro observe
      exact (actualSum observe).trans ((transformSum observe).trans (transformTerms observe)).symm

/-- Actual original projected whole-network ports retain BOTH original
BODY stocks under Compose, Adams, then p1 restriction. -/
theorem election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_BODY_BOTH_columns_ARE_genuine_ROOTED_LEVEL_SOURCE
    (bound level : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionRMTRingRootedLevelDualModels bound level
      ((electionAVNetworkOriginalProjectedDerived bound level).promoted letter.val)
      (electionRMTRingGenuinePrivateHoleBodyDual bound letter) := by
  have ports:=election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_BOTH_SOURCE_columns_ARE_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter
  have cutoff:=election_ring_production_POINTED_ENTIRE_genuine_RAW_BODY_BOTH_columns_ARE_same_original_production_BODY bound letter
  constructor
  · have input:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _ cutoff.1
    intro observe
    have actual : electionRationalCycleObservation ((electionAVNetworkOriginalProjectedDerived bound level).promoted letter.val).fst observe=
        electionRationalCycleObservation (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingOriginalForwardBodyCharacterSource letter bound)) observe := by
      change electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
        ((electionAVNetworkGenuineDerived bound).promoted letter.val).fst level)) observe=_
      simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
        election_rational_cycle_ENTIRE_Adams_observation]
      exact ports.1 _
    exact actual.trans (input observe).symm
  · intro observe
    change electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
      ((electionAVNetworkGenuineDerived bound).promoted letter.val).snd level)) observe=_
    simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
      election_rational_cycle_ENTIRE_Adams_observation,electionRMTRingGenuinePrivateHoleBodyDual]
    exact ports.2 _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_POINTED_ENTIRE_actual_BODY_Adams_ALL_positive_periods_independent_of_containing_cutoffs
    (bound high period : Nat) (contains : bound≤high) (positive : 0<period) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter high) period)
      (electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period) := by
  have cutoff:=election_ring_production_POINTED_ENTIRE_ordinary_BODY_low_cutoff_IS_actual_Adams_ONE_of_containing_source_ALL_WORDS bound high contains letter
  intro observe
  have same:=cutoff (fun word=>if word.sum*period≤bound then observe (electionPowerSumAdamsKey period word) else 0)
  rw [←election_rational_cycle_ENTIRE_Adams_observation,←election_rational_cycle_ENTIRE_Adams_observation] at same
  have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
    (electionRMTRingOriginalForwardBodyCharacterSource letter high) 1 period positive observe
  rw [Nat.one_mul] at composed
  exact composed.symm.trans same.symm

/-- The ordinary higher-period genuine raw transfer retains exactly the
old protected scalar transfer, by the derived physical cutoff bridge. -/
theorem election_ring_production_POINTED_ENTIRE_genuine_RAW_period_TRANSFER_ordinary_IS_protected_scalar_ALL_WORDS
    (bound period : Nat) (positive : 0<period) : ∀ i j,
    ElectionAVNetworkWordSame (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j).fst
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j) := by
  have arity : period-1+1=period:=by omega
  have chars (letter : ElectionRMTRingForwardLetter) :=
    election_ring_production_POINTED_ENTIRE_actual_BODY_Adams_ALL_positive_periods_independent_of_containing_cutoffs bound (bound+1) period (by omega) positive letter
  have empty:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _
    (show ElectionAVNetworkWordSame (electionRMTRingRawBoundaryMonomial period 1) (electionRMTRingRawBoundaryMonomial period 1) from fun _=>rfl)
    (chars electionRMTRingForwardCLetter)
  have sum:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
    (.cons (chars electionRMTRingForwardRALetter) (.cons (chars electionRMTRingForwardELetter) .nil))
  have occupied:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _
    (show ElectionAVNetworkWordSame (electionRMTRingRawBoundaryMonomial period 1) (electionRMTRingRawBoundaryMonomial period 1) from fun _=>rfl) sum
  intro i j observe
  by_cases one : period=1
  · subst period
    rw [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_left (rfl : (1 : Nat)=1),
      election_ring_pointed_ENTIRE_genuine_RAW_K_ONE_TRANSFER_ordinary_column_IS_same_protected_raw_source]
    by_cases row : i=0 <;> by_cases col : j=0
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using empty observe
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using occupied observe
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using empty observe
    · simp [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionRMTRingBodySourceTableOps,row,col]
  · rw [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_eq_right one]
    by_cases row : i=0 <;> by_cases col : j=0
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using empty observe
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using occupied observe
    · simpa [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
        electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingBodySourceTableOps,arity,row,col] using empty observe
    · simp only [electionRMTRingRawVertexActualDualTransfer,electionRMTRingRawVertexLiteralSourceTransfer,
        electionRMTRingBoundaryFactoredLiteralTransfer,electionAVBlockRingTransfer,ite_eq_right row,ite_eq_right col,electionAVNetworkCycleDualOps,electionRMTRingBodySourceTableOps]


/-- XD retains its true boundary-hole ONE. Children are substituted only
at the ordinary boundary vertex, never at the deleted protected hole. -/
theorem election_ring_production_POINTED_ENTIRE_actual_XD_BOTH_columns_ARE_genuine_ROOTED_LEVEL_SOURCE
    (bound level : Nat) (positive : 0<level) :
    ElectionRMTRingRootedLevelDualModels bound level
      (electionAVSignedXOriginalSource bound level,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne) := by
  constructor
  · intro observe
    have actual:=election_AV_pone_projection_ENTIRE_actual_signed_X_models_original_Adams_AFTER_restriction bound level positive observe
    rw [election_rational_cycle_ENTIRE_Adams_observation] at actual
    rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
      election_rational_cycle_ENTIRE_Adams_observation]
    have composed:=election_rational_cycle_ENTIRE_compose_X_bounded_ordered_observation bound
      (electionBlockTreeActualRootedArticulationSource bound) (election_rational_cycle_ENTIRE_clean_bounded _ _)
      (election_rational_cycle_ENTIRE_mul_ordered _ _ _)
      (fun key=>if key.sum*level≤bound then electionAVNetworkPoneObservation observe (electionPowerSumAdamsKey level key) else 0)
    exact actual.trans composed.symm
  · intro observe
    exact (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ONE bound level observe).symm

/-- BOTH actual production transfer columns are the transformed genuine
raw source at EVERY positive period, including unreached empty tails. -/
theorem election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRANSFER_BOTH_columns_ALL_positive_periods_IS_genuine_ROOTED_LEVEL_SOURCE
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period) :
    ElectionAVBlockMatricesModels (ElectionRMTRingRootedLevelDualModels bound level)
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
        (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) := by
  by_cases one : period=1
  · subst period
    have ops:=election_ring_production_POINTED_ENTIRE_actual_BOTH_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level levelPositive
    have xd:=election_ring_production_POINTED_ENTIRE_actual_XD_BOTH_columns_ARE_genuine_ROOTED_LEVEL_SOURCE bound level levelPositive
    have body (letter : ElectionRMTRingForwardLetter):=election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_BODY_BOTH_columns_ARE_genuine_ROOTED_LEVEL_SOURCE bound level letter
    have empty:=ops.mul _ _ _ _ xd (body electionRMTRingForwardCLetter)
    have occupied:=ops.mul _ _ _ _ xd (ops.add _ _ _ _ (body electionRMTRingForwardRALetter) (.cons (body electionRMTRingForwardELetter) .nil))
    have cells:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ empty occupied
    simpa only [electionAVBlockOriginalGraphRingFactors,ite_true,electionRMTRingGenuinePrivateHoleRawPeriodTransfer,
      electionRMTRingGenuinePrivateHoleRawTransfer,electionRMTRingGenuinePrivateHoleRawFactors,electionAVNetworkCycleDualOps,
      electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter] using cells
  · have ordinary:=election_ring_production_ENTIRE_actual_original_GRAPH_TRANSFER_ALL_positive_periods_IS_genuine_LEVEL_SOURCE_raw_TRANSFER bound level period levelPositive periodPositive
    have raw:=election_ring_production_POINTED_ENTIRE_genuine_RAW_period_TRANSFER_ordinary_IS_protected_scalar_ALL_WORDS bound period periodPositive
    intro i j
    constructor
    · have shifted:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _ (raw i j)
      intro observe
      exact (ordinary i j observe).trans (shifted observe).symm
    · have actualZero : (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
          (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd i j).snd=[]:=by
        by_cases row : i=0 <;> by_cases col : j=0 <;>
          simp [electionAVBlockRingTransfer,electionAVBlockOriginalGraphRingFactors,electionAVNetworkCycleDualOps,one,row,col]
      have rawZero : (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j).snd=[]:=by
        by_cases row : i=0 <;> by_cases col : j=0 <;>
          simp [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,electionRMTRingRawVertexActualDualTransfer,
            electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,one,row,col]
      intro observe
      rw [actualZero,rawZero]
      exact (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every partial production power and BOTH weighted INNER outputs have
the complete genuine raw-source semantics. The true k1 extra position stays. -/
theorem election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_INNER_ALL_positive_periods_ALL_partial_POWERS_and_BOTH_outputs
    (bound level period : Nat) (levelPositive : 0<level) (periodPositive : 0<period)
    (initial rawInitial : ElectionAVSourceCycleDual) (same : ElectionRMTRingRootedLevelDualModels bound level initial rawInitial) :
    ∀ steps,ElectionAVBlockMatricesModels (ElectionRMTRingRootedLevelDualModels bound level)
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
          (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
        period initial steps).fst
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period rawInitial steps).fst ∧
    ElectionRMTRingRootedLevelDualModels bound level
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
          (electionAVBlockOriginalGraphRingFactors bound level period).fst (electionAVBlockOriginalGraphRingFactors bound level period).snd)
        period initial steps).snd
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) period rawInitial steps).snd :=
  election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_production_POINTED_ENTIRE_actual_BOTH_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level levelPositive) _ _
    (election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRANSFER_BOTH_columns_ALL_positive_periods_IS_genuine_ROOTED_LEVEL_SOURCE bound level period levelPositive periodPositive)
    period initial rawInitial same

/-- BOTH actual OUTER accumulators, at EVERY arithmetic prefix, equal the
transformed complete genuine raw trace. Different true tops are reconciled
using actual original-graph cutoff stability in BOTH columns. -/
theorem election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_OUTER_ALL_prefixes_BOTH_columns_IS_genuine_RAW_TRACE
    (bound level : Nat) (positive : 0<level) (initial rawInitial : ElectionAVSourceCycleDual)
    (ordinary : ElectionRationalCycleBounded bound initial.fst) (pointed : ElectionRationalCycleBounded bound initial.snd)
    (same : ElectionRMTRingRootedLevelDualModels bound level initial rawInitial) :
    ∀ steps,ElectionRMTRingRootedLevelDualModels bound level
      (electionAVBlockOriginalGraphRingTraceRun bound level steps initial)
      (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps rawInitial) := by
  intro steps
  induction steps with
  | zero=>exact same
  | succ steps ih=>
    let previous:=electionAVBlockOriginalGraphRingTraceRun bound level steps initial
    let rawPrevious:=electionRMTRingGenuinePrivateHoleRawTraceRun bound steps rawInitial
    let transfer:=electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
      (electionAVBlockOriginalGraphRingFactors bound level (steps+1)).fst (electionAVBlockOriginalGraphRingFactors bound level (steps+1)).snd
    let rawTop:=electionAVBlockRingTop bound 1 (steps+1)
    let top:=electionAVBlockRingTop bound level (steps+1)
    have transported:=(election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_INNER_ALL_positive_periods_ALL_partial_POWERS_and_BOTH_outputs
      bound level (steps+1) positive (Nat.zero_lt_succ _) previous rawPrevious ih rawTop).2
    have bounds:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_preserves_BOTH_dictionary_bounds bound level initial ordinary pointed steps
    have le : top≤rawTop:=election_ring_production_ENTIRE_actual_production_INNER_top_IS_at_most_full_raw_source_top bound level (steps+1) positive (Nat.zero_lt_succ _)
    have stable:=election_AV_ring_cutoff_ENTIRE_original_GRAPH_trace_STABLE_after_actual_top_ALL_WORDS
      bound level (steps+1) positive (Nat.zero_lt_succ _) previous bounds.1 bounds.2 (rawTop-top)
    have full : top+(rawTop-top)=rawTop:=by omega
    change ElectionAVNetworkWordDualSame
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer (steps+1) previous (top+(rawTop-top))).snd
      (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer (steps+1) previous top).snd at stable
    rw [full] at stable
    exact ⟨fun observe=>(stable.1 observe).symm.trans (transported.1 observe),
      fun observe=>(stable.2 observe).symm.trans (transported.2 observe)⟩

/-- COMPLETE production graph trace in BOTH columns is the transform of
the REAL complete genuine raw pointed caller, with its exact reached reads.
No extra period or input read is inserted into either actual execution. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_IS_genuine_RAW_SOURCE_CALLER
    (bound level : Nat) (positive : 0<level) (within : level≤bound) : ∃ raw,
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some raw ∧
    ElectionRMTRingRootedLevelDualModels bound level (electionAVBlockOriginalGraphRingTrace bound level) raw := by
  have zero : ElectionRationalCycleBounded bound []:=fun _ member=>False.elim (List.not_mem_nil member)
  have initial : ElectionRMTRingRootedLevelDualModels bound level ([],[]) ([],[]):=
    ⟨fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm,
      fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm⟩
  have same:=election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_OUTER_ALL_prefixes_BOTH_columns_IS_genuine_RAW_TRACE bound level positive ([],[]) ([],[]) zero zero initial bound
  have done:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound (by omega)
  have tail:=election_ring_production_ENTIRE_actual_original_GRAPH_TRACE_RUN_STABLE_after_complete_reached_PERIOD_schedule bound level positive within ([],[]) (bound-bound/level)
  have full : bound/level+(bound-bound/level)=bound:=Nat.add_sub_of_le (Nat.div_le_self _ _)
  rw [full] at tail
  rw [tail] at same
  exact ⟨_,done,same⟩

/-- ENTIRE production pointed trace is the genuine transformed original
protected-hole graph/block/internal-R specification, ALL WORDs/levels. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_protected_HOLE_R_SPECIFICATION_ALL_WORDS
    (bound level : Nat) (positive : 0<level) (within : level≤bound) :
    ElectionAVNetworkWordSame (electionAVBlockOriginalGraphRingTrace bound level).snd
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)) := by
  obtain ⟨raw,done,model⟩:=election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_IS_genuine_RAW_SOURCE_CALLER bound level positive within
  obtain ⟨counted,countedDone,_,spec⟩:=election_ring_rooted_HOLE_ENTIRE_complete_actual_POINTED_RAW_CALLER_IS_original_BODY_R_specification_ALL_WORDS bound (by omega)
  have equal : raw=counted:=Option.some.inj (done.symm.trans countedDone)
  rw [←equal] at spec
  have transformed:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _ spec
  exact fun observe=>(model.2 observe).trans (transformed observe)

/-- BOTH complete production columns retain their independent original
whole-graph specifications, ordinary R and protected-hole R respectively. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_ARE_genuine_original_GRAPH_SPECIFICATIONS_ALL_WORDS
    (bound level : Nat) (positive : 0<level) (within : level≤bound) :
    ElectionRMTRingRootedLevelDualModels bound level (electionAVBlockOriginalGraphRingTrace bound level)
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) :=
  ⟨election_ring_production_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_original_R_SPECIFICATION_ALL_WORDS bound level positive within,
    election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_protected_HOLE_R_SPECIFICATION_ALL_WORDS bound level positive within⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_production_ENTIRE_ANY_successful_SOURCE_OUTER_preserves_pointed_dictionary_UNIQUENESS
    (bound level : Nat) (xd : ElectionAVSourceCycleDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVSourceCycleDual)
    (stock : List (Option ElectionRationalCycleTable)) (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.snd) :
    ∀ steps result,electionAVSourceBlockRingOuterRun bound level xd currentA stock store steps initial=some result→
      electionRationalCycleUnique result.snd := by
  intro steps
  induction steps with
  | zero=>intro result done;exact Option.some.inj done ▸ unique
  | succ steps ih=>
    intro result done
    cases previousRead : electionAVSourceBlockRingOuterRun bound level xd currentA stock store steps initial with
    | none=>
      rw [electionAVSourceBlockRingOuterRun,previousRead] at done
      cases done
    | some previous=>
      have previousUnique:=ih previous previousRead
      cases factorsRead : electionAVSourceBlockRingFactors bound level (steps+1) xd currentA stock store with
      | none=>
        rw [electionAVSourceBlockRingOuterRun,previousRead,factorsRead] at done
        cases done
      | some factors=>
        rw [electionAVSourceBlockRingOuterRun,previousRead,factorsRead] at done
        have same:=Option.some.inj done
        have final:=election_ring_pointed_ENTIRE_actual_SOURCE_INNER_pointed_output_preserves_dictionary_UNIQUENESS bound
          (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd) (steps+1) previous previousUnique
          (electionAVBlockRingTop bound level (steps+1))
        exact same ▸ final

theorem election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_pointed_dictionary_is_UNIQUE
    (bound level : Nat) (stock : List (Option ElectionRationalCycleTable))
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual) (result : ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockRingCaller bound level stock store=some result) : electionRationalCycleUnique result.snd := by
  cases xRead : (stock[level]?).join with
  | none=>rw [electionAVSourceBlockRingCaller,xRead] at done;cases done
  | some x=>
    cases currentRead : store level with
    | none=>rw [electionAVSourceBlockRingCaller,xRead,currentRead] at done;cases done
    | some current=>
      rw [electionAVSourceBlockRingCaller,xRead,currentRead] at done
      exact election_ring_production_ENTIRE_ANY_successful_SOURCE_OUTER_preserves_pointed_dictionary_UNIQUENESS bound level
        (x,electionRationalCycleOne) current.promoted stock store ([],[]) List.nodup_nil (bound/level) result done

theorem election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRACE_preserves_pointed_dictionary_UNIQUENESS
    (bound level : Nat) (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.snd) :
    ∀ steps,electionRationalCycleUnique (electionAVBlockOriginalGraphRingTraceRun bound level steps initial).snd := by
  intro steps
  induction steps with
  | zero=>exact unique
  | succ steps ih=>exact election_ring_pointed_ENTIRE_actual_SOURCE_INNER_pointed_output_preserves_dictionary_UNIQUENESS bound _ (steps+1) _ ih _

/-- COMPLETE actual production caller, with its original NETWORK store
contract, has BOTH original graph/R specifications at every legal level. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_SOURCE_CALLER_BOTH_columns_ARE_genuine_original_GRAPH_SPECIFICATIONS_ALL_WORDS
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 source) : ∃ result,
    electionAVSourceBlockRingCaller bound level (electionAVSignedXSourceStock bound) source=some result ∧
    electionRationalCycleUnique result.fst ∧ electionRationalCycleUnique result.snd ∧
    ElectionRMTRingRootedLevelDualModels bound level result
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨result,done,same⟩:=election_AV_ring_graph_ENTIRE_complete_actual_source_CALLER_IS_original_GRAPH_trace bound level positive within source graph domain
  have complete:=election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_ARE_genuine_original_GRAPH_SPECIFICATIONS_ALL_WORDS bound level positive within
  exact ⟨result,done,
    election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_ordinary_dictionary_is_UNIQUE bound level _ source result done,
    election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_pointed_dictionary_is_UNIQUE bound level _ source result done,
    fun observe=>(same.1 observe).trans (complete.1 observe),fun observe=>(same.2 observe).trans (complete.2 observe)⟩

/-- ALL original physical actions/orders/containing positive cutoffs:
the complete production pointed getter is the FULL original protected-hole
WHOLE graph/block/R count with the actual literal p1 mask. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionAVBlockOriginalGraphRingTrace bound 1).snd
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  change electionRationalCycleGet (electionAVBlockOriginalGraphRingTrace bound 1).snd key=
    if 1∈key then 0 else mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))
  have unique:=election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRACE_preserves_pointed_dictionary_UNIQUENESS bound 1 ([],[]) List.nodup_nil (bound/1)
  change electionRationalCycleUnique (electionAVBlockOriginalGraphRingTrace bound 1).snd at unique
  have source:=election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_IS_genuine_protected_HOLE_R_SPECIFICATION_ALL_WORDS bound 1 (by omega) (by omega) (fun candidate=>if candidate=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique] at source
  simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at source
  rw [election_rational_cycle_ENTIRE_Adams_unit_bounded_observation bound _ (election_rational_cycle_ENTIRE_compose_bounded _ _ _)] at source
  by_cases unit : 1∈key
  · have masked : (fun word : List Nat=>if 1∈word then 0 else if word=key then (1 : Rat) else 0)=fun _=>0 := by
      funext word
      by_cases same : word=key
      · subst word;simp only [ite_eq_left unit]
      · simp only [ite_eq_right same,ite_self]
    rw [masked,election_rational_cycle_ENTIRE_observation_zero] at source
    simpa only [ite_eq_left unit] using source
  · have masked : (fun word : List Nat=>if 1∈word then 0 else if word=key then (1 : Rat) else 0)=fun word=>if word=key then 1 else 0 := by
      funext word
      by_cases same : word=key
      · subst word;simp only [ite_eq_right unit]
      · simp only [ite_eq_right same,ite_self]
    rw [masked,election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique _ _ _)] at source
    rw [election_ring_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_R_count_ALL_global_N vertices permutation bound within] at source
    simpa only [ite_eq_right unit] using source

/-- The real supplied production caller counts the same ENTIRE original
protected-hole graph/R population; no desired count is a model premise. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_SOURCE_CALLER_getter_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 source) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionAVSignedXSourceStock bound) source=some result ∧
    electionRationalCycleGet result.snd (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨result,done,same⟩:=election_AV_ring_graph_ENTIRE_complete_actual_source_CALLER_IS_original_GRAPH_trace bound 1 (by omega) (by omega) source graph domain
  have unique:=election_ring_production_ENTIRE_ANY_successful_SOURCE_CALLER_pointed_dictionary_is_UNIQUE bound 1 _ source result done
  have traceUnique:=election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRACE_preserves_pointed_dictionary_UNIQUENESS bound 1 ([],[]) List.nodup_nil (bound/1)
  change electionRationalCycleUnique (electionAVBlockOriginalGraphRingTrace bound 1).snd at traceUnique
  have counted:=same.2 (fun candidate=>if candidate=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,election_rational_cycle_ENTIRE_observation_actual_get _ traceUnique] at counted
  exact ⟨result,done,counted.trans (election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N vertices permutation bound positive within)⟩

/-- ONE final integer extraction after the COMPLETE actual production
caller gives the SAME full original graph count, with its literal mask. -/
theorem election_ring_production_POINTED_ENTIRE_complete_actual_SOURCE_CALLER_native_INTEGER_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 source) : ∃ result,
    electionAVSourceBlockRingCaller bound 1 (electionAVSignedXSourceStock bound) source=some result ∧
    (electionRationalCycleGet result.snd (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ := by
  obtain ⟨result,done,counted⟩:=election_ring_production_POINTED_ENTIRE_complete_actual_SOURCE_CALLER_getter_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N vertices permutation bound positive within source graph domain
  refine ⟨result,done,?_⟩
  rw [counted]
  by_cases unit : 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  · rw [ite_eq_left unit,ite_eq_left unit,Rat.zero_mul];rfl
  · rw [ite_eq_right unit,ite_eq_right unit,election_source_cycle_centralizer_ENTIRE_numeric_profile,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The real signed-X constructor and complete original NETWORK execution
feed the ACTUAL native ring caller, BOTH columns/ALL WORDs/ALL legal levels.
Their source meanings are the independently counted original R stocks. -/
theorem election_ring_production_POINTED_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_RING_BOTH_original_GRAPH_SPECIFICATIONS_ALL_levels_WORDS
    (bound : Nat) (positive : 0<bound) (level : Nat) (levelPositive : 0<level) (within : level≤bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockRingCaller bound level (electionAVMixedSymZeroArray bound) stock native=some result ∧
      ElectionAVMixedArrayModels bound result.fst
        (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRootedMarkedRBaseSpecificationDictionary bound)) ∧
      ElectionAVMixedArrayModels bound result.snd
        (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)) := by
  obtain ⟨stock,native,source,result,constructed,nDone,sDone,ring,ordinary,pointed⟩:=
    election_AV_ring_graph_ENTIRE_original_signed_NETWORK_TO_actual_RING_derivative_caller_ALL_N_WORDS bound positive level levelPositive within
  have graph:=election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_ARE_genuine_original_GRAPH_SPECIFICATIONS_ALL_WORDS bound level levelPositive within
  exact ⟨stock,native,source,result,constructed,nDone,sDone,ring,
    election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ ordinary graph.1,
    election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ pointed graph.2⟩

/-- Genuine native mixed/SYM coefficient slots of the COMPLETE real
production pointed ring count the ENTIRE original protected-hole graph/R
population. ALL actions/orders/containing cutoffs and the p1 mask remain. -/
theorem election_ring_production_POINTED_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_RING_WORD_getter_IS_FULL_original_HOLE_WHOLE_GRAPH_R_count_ALL_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockRingCaller bound 1 (electionAVMixedSymZeroArray bound) stock native=some result ∧
      electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead result.snd vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
          mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨stock,native,source,result,constructed,nDone,sDone,ring,_,pointed⟩:=
    election_AV_ring_graph_ENTIRE_original_signed_NETWORK_TO_actual_RING_derivative_caller_ALL_N_WORDS bound positive 1 (by omega) (by omega)
  have unique:=election_ring_production_POINTED_ENTIRE_actual_original_GRAPH_TRACE_preserves_pointed_dictionary_UNIQUENESS bound 1 ([],[]) List.nodup_nil (bound/1)
  change electionRationalCycleUnique (electionAVBlockOriginalGraphRingTrace bound 1).snd at unique
  have getter:=election_AV_mixed_array_ENTIRE_source_model_native_WORD_getter bound result.snd _ pointed unique vertices.elements.length within
    (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))
  rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight,ite_eq_left rfl] at getter
  exact ⟨stock,native,source,result,constructed,nDone,sDone,ring,getter.trans
    (election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_getter_IS_FULL_original_protected_HOLE_WHOLE_GRAPH_R_count_ALL_containing_N vertices permutation bound positive within)⟩

/-- The complete ACTUAL native pipeline's ONE final Counter extraction
has the same full original physical graph/R count, not a partial trace. -/
theorem election_ring_production_POINTED_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_RING_final_INTEGER_IS_FULL_original_HOLE_WHOLE_GRAPH_R_count_ALL_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (positive : 0<bound) (within : vertices.elements.length≤bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockRingCaller bound 1 (electionAVMixedSymZeroArray bound) stock native=some result ∧
      (electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead result.snd vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
        if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
          finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRListing unitListing vertices permutation⟩ := by
  obtain ⟨stock,native,source,result,constructed,nDone,sDone,ring,counted⟩:=
    election_ring_production_POINTED_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_RING_WORD_getter_IS_FULL_original_HOLE_WHOLE_GRAPH_R_count_ALL_N vertices permutation bound positive within
  refine ⟨stock,native,source,result,constructed,nDone,sDone,ring,?_⟩
  rw [counted]
  by_cases unit : 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  · rw [ite_eq_left unit,ite_eq_left unit,Rat.zero_mul];rfl
  · rw [ite_eq_right unit,ite_eq_right unit,election_source_cycle_centralizer_ENTIRE_numeric_profile,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The SAME complete original RM source has no exchanged-pole member.
Its full reflected R/source stock, not a factor approximation, is empty. -/
theorem election_RM_ENTIRE_original_literal_exchanged_POLE_WHOLE_SOURCE_IS_EMPTY
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (source : ElectionRMTLiteralPoleFixedRMSource vertices permutation degree true) : False := by
  let joint:=(electionRMTJointFixedRMLiteralTwoPoleLabels vertices permutation degree).backward ⟨true,source⟩
  let phase:=(electionRMTJointFixedRMSourcePhaseSigmaLabels vertices permutation degree).forward joint
  exact election_ring_reflection_ENTIRE_original_compensated_fixed_RM_SOURCE_IS_EMPTY vertices permutation phase.fst.fst phase.snd

def electionRMOriginalOrdinaryOnlyPoleLabels {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    LabelIso (Sigma (fun exchange : Bool=>ElectionRMTLiteralPoleFixedRMSource vertices permutation degree exchange))
      (ElectionRMTLiteralPoleFixedRMSource vertices permutation degree false) where
  forward source:=by
    rcases source with ⟨exchange,source⟩
    cases exchange
    · exact source
    · exact False.elim (election_RM_ENTIRE_original_literal_exchanged_POLE_WHOLE_SOURCE_IS_EMPTY vertices permutation degree source)
  backward source:=⟨false,source⟩
  left_inverse source:=by
    rcases source with ⟨exchange,source⟩
    cases exchange
    · rfl
    · exact False.elim (election_RM_ENTIRE_original_literal_exchanged_POLE_WHOLE_SOURCE_IS_EMPTY vertices permutation degree source)
  right_inverse _:=rfl

/-- BOTH original graph/incidence/orientation and ordinary physical-source
maps. The exchange mode was removed only by the full original R theorem. -/
noncomputable def electionRMOriginalActualDegreeOrdinarySourceLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool)
      (ElectionRMTLiteralPoleFixedRMSource vertices permutation degree false) :=
  (electionRMTGlobalActualRMOrientationsJointSourceLabels vertices permutation degree).trans
    ((electionRMTJointFixedRMLiteralTwoPoleLabels vertices permutation degree).trans
      (electionRMOriginalOrdinaryOnlyPoleLabels vertices permutation degree))

theorem election_RM_ENTIRE_original_actual_GRAPH_incidence_orientation_SOURCE_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (∀ original,(electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).backward
      ((electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).forward original)=original) ∧
    (∀ source,(electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).forward
      ((electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).backward source)=source) :=
  ⟨(electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).left_inverse,
    (electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).right_inverse⟩

/-- Ordinary pole-source cardinality is EXACTLY twice the entire original
fixed graph/actual RM incidence count, at EVERY genuine degree/order. -/
theorem election_RM_ENTIRE_original_actual_GRAPH_incidence_count_TWICE_IS_complete_ordinary_POLE_SOURCE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    finiteCardinality ⟨electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree false⟩=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ := by
  let original:=electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree
  let raw:=electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree false
  let labels:=electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree
  have count:=cardinality_bijection ⟨productListing original boolListing⟩ ⟨raw⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨original⟩ ⟨boolListing⟩ ⟨productListing original boolListing⟩,
    cardinality_from_listing ⟨boolListing⟩ boolListing] at count
  change finiteCardinality ⟨original⟩*2=finiteCardinality ⟨raw⟩ at count
  exact count.symm.trans (Nat.mul_comm _ _)

/-- BOTH global graph/RM/orientation maps use the COMPLETE degree range,
whose bound was derived from each original physical graph/R, not guessed. -/
noncomputable def electionRMOriginalWholeOrdinarySourceLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRM permutation)×Bool)
      (Sigma (fun degree : Fin (vertices.elements.length+1)=>ElectionRMTLiteralPoleFixedRMSource vertices permutation degree.val false)) :=
  (electionSectorProductLabels (electionRMTOriginalGlobalFixedRMDegreeSigmaLabels vertices permutation)
    (LabelIso.identity Bool)).trans
    ((show LabelIso ((Sigma (fun degree : Fin (vertices.elements.length+1)=>ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree.val))×Bool)
        (Sigma (fun degree : Fin (vertices.elements.length+1)=>(ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree.val)×Bool)) from
      ⟨fun data=>⟨data.fst.fst,(data.fst.snd,data.snd)⟩,fun data=>(⟨data.fst,data.snd.fst⟩,data.snd.snd),fun _=>rfl,fun _=>rfl⟩).trans
      (fiberwiseLabelIso (fun degree=>electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree.val)))

/-- Complete original incidence stock: every degree's ENTIRE source,
no missing reflected summands and no finite-prefix count replacement. -/
theorem election_RM_ENTIRE_original_GLOBAL_GRAPH_RM_count_TWICE_IS_FULL_ordinary_SOURCE_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    ((finListing (vertices.elements.length+1)).elements.map (fun degree=>
      finiteCardinality ⟨electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree.val false⟩)).sum=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ := by
  let degrees:=finListing (vertices.elements.length+1)
  let sources:=fun degree : Fin (vertices.elements.length+1)=>electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree.val false
  let source:=sigmaListing degrees sources
  let original:=electionRMTOriginalGlobalFixedRMListing vertices permutation
  let labels:=electionRMOriginalWholeOrdinarySourceLabels vertices permutation
  have count:=cardinality_bijection ⟨productListing original boolListing⟩ ⟨source⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨original⟩ ⟨boolListing⟩ ⟨productListing original boolListing⟩,
    cardinality_from_listing ⟨boolListing⟩ boolListing,cardinality_sigma degrees (fun degree=>⟨sources degree⟩) ⟨source⟩] at count
  change finiteCardinality ⟨original⟩*2= _ at count
  exact count.symm.trans (Nat.mul_comm _ _)

/-- The full exchanged numeric pole term vanishes because its literal
original population is empty; no bare factor is substituted for it. -/
theorem election_RM_ENTIRE_original_EXCHANGED_numeric_pole_term_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) true*
      electionRMTNativeCycleProfileConvolutionCount
        (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) true) true degree=0 := by
  have count:=election_rmt_native_profile_ENTIRE_literal_GLOBAL_RM_SOURCE_IS_exact_numeric_pole_cycle_formula vertices permutation true degree
  have empty:=cardinality_empty ⟨electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree true⟩
    (election_RM_ENTIRE_original_literal_exchanged_POLE_WHOLE_SOURCE_IS_EMPTY vertices permutation degree)
  exact count.symm.trans empty

/-- Exact physical original RM count equals the ONE ordinary pole term
with the proved TWO-orientation normalization. Original stock unchanged. -/
theorem election_RM_ENTIRE_original_GRAPH_incidence_count_IS_ordinary_native_pole_convolution_DIV_TWO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩=
      (electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) false*
        electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) false) false degree)/2 := by
  rw [election_rmt_native_profile_ENTIRE_original_GLOBAL_EULER_RM_IS_explicit_numeric_profile]
  unfold electionRMTGlobalRMExplicitPoleCycleProfileCount
  rw [election_RM_ENTIRE_original_EXCHANGED_numeric_pole_term_IS_ZERO vertices permutation degree,Nat.add_zero]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine original series graph degree, read from its canonical actual
separator spine. The native state does not supply a degree. -/
noncomputable def electionRMOriginalSeriesGraphDegree {U : Type} (vertices : FiniteListing U)
    (graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch E}) : Nat :=
  (electionSPSeriesSpineFactorWord ((electionSPActualParallelBranchSeriesLabels vertices).forward graph).val).length+1

theorem election_RM_ENTIRE_original_series_GRAPH_degree_IS_same_actual_RAW_RING_degree
    {U : Type} (vertices : FiniteListing U) (code : ElectionRMTRingCode U) :
    (electionRMTRingBoundaryWord code).length=
      electionRMOriginalSeriesGraphDegree vertices ((electionRMTWholeActualBranchGraphRingCodeLabels vertices).backward code) := by
  have spine:= (electionSPActualParallelBranchSeriesLabels vertices).right_inverse (electionRMTRingCodeSpine vertices code)
  change (electionRMTRingBoundaryWord code).length=
    (electionSPSeriesSpineFactorWord ((electionSPActualParallelBranchSeriesLabels vertices).forward
      ((electionSPActualParallelBranchSeriesLabels vertices).backward (electionRMTRingCodeSpine vertices code))).val).length+1
  rw [spine]
  exact election_rmt_open_Gamma_ENTIRE_R_degree_IS_actual_spine_slot_count vertices code

theorem election_RM_ENTIRE_original_series_GRAPH_native_IS_same_FULL_RAW_RING_native
    {U : Type} (vertices : FiniteListing U) (code : ElectionRMTRingCode U) :
    electionRMTRingCodeNative vertices code=
      electionOriginalBlockFiniteCode ((electionRMTWholeActualBranchGraphRingCodeLabels vertices).backward code).val (Sum.inl 0) (Sum.inl 1) := by
  change electionRMTRingCodeNative vertices code=
    electionOriginalBlockFiniteCode (electionSPPhysicalSeriesSpineEvaluate (electionRMTRingCodeSpine vertices code).val) (Sum.inl 0) (Sum.inl 1)
  rw [election_rmt_recursive_ENTIRE_ring_code_native_SAME_actual_spine,election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph]

abbrev ElectionRMOriginalFixedSeriesGraphNative {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :=
  {graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch E} //
    electionRMOriginalSeriesGraphDegree vertices graph=degree ∧
    transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
    electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state}

abbrev ElectionRMOriginalFixedParallelGraphNative {U : Type} (permutation : LabelIso U U)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :=
  {graph : ElectionSPTerminalIrreducibleFactor U //
    transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
    electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state}

/-- BOTH same-stock raw-ring/independent original S-graph maps preserve
actual separator degree, EVERY edge and the FULL original native state. -/
noncomputable def electionRMOriginalFixedSeriesGraphNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state)
      (ElectionRMOriginalFixedSeriesGraphNative vertices permutation exchange degree state) :=
  markedSubtypeLabels (electionRMTWholeActualBranchGraphRingCodeLabels vertices).symm
    (fun code=>(electionRMTRingBoundaryWord code).length=degree ∧ electionRMTRingCodeAction exchange permutation code=code ∧ electionRMTRingCodeNative vertices code=state)
    (fun graph=>electionRMOriginalSeriesGraphDegree vertices graph=degree ∧
      transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
      electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state) (by
      intro code
      apply and_congr
      · exact Iff.of_eq (congrArg (fun n=>n=degree) (election_RM_ENTIRE_original_series_GRAPH_degree_IS_same_actual_RAW_RING_degree vertices code).symm)
      · apply and_congr
        · exact (election_rmt_action_ENTIRE_ring_code_fixed_IFF_actual_GRAPH vertices permutation exchange code).symm
        · exact Iff.of_eq (congrArg (fun s=>s=state) (election_RM_ENTIRE_original_series_GRAPH_native_IS_same_FULL_RAW_RING_native vertices code).symm))

/-- BOTH closing-code/independent original P-graph maps preserve all
flags, branches, physical stock, fixedness and FULL native code. -/
noncomputable def electionRMOriginalFixedParallelGraphNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    LabelIso {code : ElectionRMTParallelCode U // electionRMTParallelCodeAction exchange permutation code=code ∧ electionRMTParallelCodeNative vertices code=state}
      (ElectionRMOriginalFixedParallelGraphNative permutation exchange state) :=
  markedSubtypeLabels (electionRMTWholeParallelFactorCodeLabels vertices).symm
    (fun code=>electionRMTParallelCodeAction exchange permutation code=code ∧ electionRMTParallelCodeNative vertices code=state)
    (fun graph=>transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
      electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state) (by
      intro code
      exact and_congr (election_rmt_action_ENTIRE_parallel_code_fixed_IFF_actual_GRAPH vertices permutation exchange code).symm
        (Iff.of_eq (congrArg (fun s=>s=state) (election_rmt_recursive_ENTIRE_parallel_code_native_SAME_actual_graph vertices code).symm)))

abbrev ElectionRMOriginalGraphConvolutionStock {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :=
  Sigma (fun selected : ElectionRMTCyclicInvariantMSelected permutation=>
    Sigma (fun states : ElectionRMTClosingNativeAcceptedPair=>
      (ElectionRMOriginalFixedSeriesGraphNative (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst)×
      (ElectionRMOriginalFixedParallelGraphNative (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd)))

/-- BOTH complete source-cell/original S/P graph allocation inverses.
Selected and complement populations stay separate and every original
accepted native-state pair is retained, without an assumed twelve table. -/
noncomputable def electionRMOriginalGraphConvolutionLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    LabelIso (ElectionRMTSameStockNativeConvolutionStock vertices permutation exchange degree)
      (ElectionRMOriginalGraphConvolutionStock vertices permutation exchange degree) :=
  fiberwiseLabelIso (fun selected=>fiberwiseLabelIso (fun states=>
    productTransportLabels
      (electionRMOriginalFixedSeriesGraphNativeLabels (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst)
      (electionRMOriginalFixedParallelGraphNativeLabels (subtypeListing vertices (fun v=>¬selected.val.val v))
        (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd)))

/-- The FULL native pair gate is the SAME original WHOLE parallel graph
properness predicate. No output classification or desired grammar is given. -/
theorem election_RM_ENTIRE_independent_original_S_P_GRAPH_pair_has_SAME_WHOLE_original_proper_condition
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (graphs : ElectionRMOriginalGraphConvolutionStock vertices permutation exchange degree) :
    ElectionOriginalProperBlockCondition (electionMSOParallelEdges 2 0 graphs.snd.snd.fst.val.val graphs.snd.snd.snd.val.val) := by
  have accepted:=graphs.snd.fst.property
  have left:=graphs.snd.snd.fst.property.2.2
  have right:=graphs.snd.snd.snd.property.2
  have states : (electionOriginalBlockFiniteCode graphs.snd.snd.fst.val.val (Sum.inl 0) (Sum.inl 1),
      electionOriginalBlockFiniteCode graphs.snd.snd.snd.val.val (Sum.inl 0) (Sum.inl 1))=graphs.snd.fst.val:=Prod.ext left right
  have pass:=congrArg (fun pair : ElectionOriginalBlockFiniteState×ElectionOriginalBlockFiniteState=>
    electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false pair.fst pair.snd)) states
  exact (election_ring_raw_join_ENTIRE_FULL_native_parallel_ACCEPT_IFF_same_original_WHOLE_RAW_graph_proper
    (subtypeListing vertices graphs.fst.val.val) (subtypeListing vertices (fun v=>¬graphs.fst.val.val v)) _ _).mp (pass.trans accepted)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMOriginalFixedSeriesGraph {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (exchange : Bool) (degree : Nat) :=
  {graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch E} //
    electionRMOriginalSeriesGraphDegree vertices graph=degree ∧
    transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val}

abbrev ElectionRMOriginalFixedParallelGraph {U : Type} (permutation : LabelIso U U) (exchange : Bool) :=
  {graph : ElectionSPTerminalIrreducibleFactor U //
    transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val}

/-- Independent original physical S/P graph pair. The SAME actual whole
graph properness predicate is kept, before any class or twelve-pair table. -/
abbrev ElectionRMOriginalIndependentSPGraphPair {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (selected : ElectionRMTCyclicInvariantMSelected permutation) :=
  {pair :
    (ElectionRMOriginalFixedSeriesGraph (subtypeListing vertices selected.val.val)
      (electionRMTNativeSelectedPermutation permutation selected) exchange degree)×
    (ElectionRMOriginalFixedParallelGraph (electionRMTNativeComplementPermutation permutation selected) exchange) //
    ElectionOriginalProperBlockCondition (electionMSOParallelEdges 2 0 pair.fst.val.val pair.snd.val.val)}

/-- Both native-state summation/independent original whole-graph maps.
Backward chooses the FULL actual graph states; the original properness
predicate derives their final native acceptance. Every edge is retained. -/
noncomputable def electionRMOriginalAcceptedStatePairWholeGraphLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (selected : ElectionRMTCyclicInvariantMSelected permutation) :
    LabelIso
      (Sigma (fun states : ElectionRMTClosingNativeAcceptedPair=>
        (ElectionRMOriginalFixedSeriesGraphNative (subtypeListing vertices selected.val.val)
          (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst)×
        (ElectionRMOriginalFixedParallelGraphNative (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd)))
      (ElectionRMOriginalIndependentSPGraphPair vertices permutation exchange degree selected) where
  forward data:=by
    let left : ElectionRMOriginalFixedSeriesGraph (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree:=
      ⟨data.snd.fst.val,data.snd.fst.property.1,data.snd.fst.property.2.1⟩
    let right : ElectionRMOriginalFixedParallelGraph (electionRMTNativeComplementPermutation permutation selected) exchange:=
      ⟨data.snd.snd.val,data.snd.snd.property.1⟩
    exact ⟨(left,right),election_RM_ENTIRE_independent_original_S_P_GRAPH_pair_has_SAME_WHOLE_original_proper_condition
      vertices permutation exchange degree ⟨selected,data⟩⟩
  backward data:=by
    let left:=electionOriginalBlockFiniteCode data.val.fst.val.val (Sum.inl 0) (Sum.inl 1)
    let right:=electionOriginalBlockFiniteCode data.val.snd.val.val (Sum.inl 0) (Sum.inl 1)
    have accepted : electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false left right)=true:=
      (election_ring_raw_join_ENTIRE_FULL_native_parallel_ACCEPT_IFF_same_original_WHOLE_RAW_graph_proper
        (subtypeListing vertices selected.val.val) (subtypeListing vertices (fun v=>¬selected.val.val v)) _ _).mpr data.property
    exact ⟨⟨(left,right),accepted⟩,
      ⟨data.val.fst.val,data.val.fst.property.1,data.val.fst.property.2,rfl⟩,
      ⟨data.val.snd.val,data.val.snd.property,rfl⟩⟩
  left_inverse data:=by
    rcases data with ⟨⟨⟨first,last⟩,accepted⟩,⟨⟨left,degree,lfixed,lnative⟩,⟨right,rfixed,rnative⟩⟩⟩
    cases lnative
    cases rnative
    rfl
  right_inverse _:=rfl

abbrev ElectionRMOriginalIndependentSPGraphSource {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :=
  Sigma (fun selected : ElectionRMTCyclicInvariantMSelected permutation=>
    ElectionRMOriginalIndependentSPGraphPair vertices permutation exchange degree selected)

noncomputable def electionRMOriginalIndependentSPGraphSourceLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    LabelIso (ElectionRMTSameStockNativeConvolutionStock vertices permutation exchange degree)
      (ElectionRMOriginalIndependentSPGraphSource vertices permutation exchange degree) :=
  (electionRMOriginalGraphConvolutionLabels vertices permutation exchange degree).trans
    (fiberwiseLabelIso (fun selected=>electionRMOriginalAcceptedStatePairWholeGraphLabels vertices permutation exchange degree selected))

/-- Entire original fixed graph/RM incidence × its genuine TWO choices
is the COMPLETE independent physical pole-frame and S/P whole-graph stock.
All returns, ordinary stocks and original properness are retained. -/
noncomputable def electionRMOriginalActualGraphIncidenceIndependentSPLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool)
      (Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation false=>
        ElectionRMOriginalIndependentSPGraphSource (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
          (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree)) :=
  (electionRMOriginalActualDegreeOrdinarySourceLabels vertices permutation degree).trans
    ((electionRMTLiteralRMSourcePhysicalFrameLabels vertices permutation false degree).trans
      (fiberwiseLabelIso (fun frame=>
        (electionRMTNormalizedFrameNativeConvolutionLabels vertices permutation false degree frame).trans
          ((electionRMTNativeConvolutionSameStockLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
            (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree).trans
            (electionRMOriginalIndependentSPGraphSourceLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
              (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree)))))

theorem election_RM_ENTIRE_actual_GRAPH_incidence_independent_S_P_WHOLE_GRAPH_allocation_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (∀ original,(electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).backward
      ((electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).forward original)=original) ∧
    (∀ graphs,(electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).forward
      ((electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).backward graphs)=graphs) :=
  ⟨(electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).left_inverse,
    (electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree).right_inverse⟩

/-- The all-order ORIGINAL graph/RM population is preserved in BOTH
global allocation/recovery inverses. Its degree range is derived from each
actual original graph, with no degree, pole or source chosen in advance. -/
noncomputable def electionRMOriginalWholeGraphIncidenceIndependentSPLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRM permutation)×Bool)
      (Sigma (fun degree : Fin (vertices.elements.length+1)=>
        Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation false=>
          ElectionRMOriginalIndependentSPGraphSource (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
            (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree.val))) :=
  (electionSectorProductLabels (electionRMTOriginalGlobalFixedRMDegreeSigmaLabels vertices permutation)
    (LabelIso.identity Bool)).trans
    ((show LabelIso ((Sigma (fun degree : Fin (vertices.elements.length+1)=>ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree.val))×Bool)
        (Sigma (fun degree : Fin (vertices.elements.length+1)=>(ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree.val)×Bool)) from
      ⟨fun data=>⟨data.fst.fst,(data.fst.snd,data.snd)⟩,fun data=>(⟨data.fst,data.snd.fst⟩,data.snd.snd),fun _=>rfl,fun _=>rfl⟩).trans
      (fiberwiseLabelIso (fun degree=>electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree.val)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMOriginalFixedSeriesGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    FiniteListing (ElectionRMOriginalFixedSeriesGraph vertices permutation exchange degree) :=
  let full:=sumListing (finListing 2) vertices
  subtypeListing (subtypeListing (relationListing full.elements full.complete) ElectionSPActualNonemptyParallelBranch) _

noncomputable def electionRMOriginalFixedParallelGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) : FiniteListing (ElectionRMOriginalFixedParallelGraph permutation exchange) :=
  let full:=sumListing (finListing 2) vertices
  subtypeListing (subtypeListing (relationListing full.elements full.complete)
    (fun E=>ElectionPhysicalTwoTerminalDomain E ∧ Strong (UndirectedSupport E) ∧ ∀ joint,¬ElectionPhysicalTerminalSeparator E joint)) _

/-- Intrinsic graph catalogues enumerate the independent WHOLE S/P graph
population itself. The original whole-parent test is kept in full. -/
noncomputable def electionRMOriginalIndependentSPGraphPairListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (selected : ElectionRMTCyclicInvariantMSelected permutation) :
    FiniteListing (ElectionRMOriginalIndependentSPGraphPair vertices permutation exchange degree selected) :=
  subtypeListing (productListing
    (electionRMOriginalFixedSeriesGraphListing (subtypeListing vertices selected.val.val)
      (electionRMTNativeSelectedPermutation permutation selected) exchange degree)
    (electionRMOriginalFixedParallelGraphListing (subtypeListing vertices (fun v=>¬selected.val.val v))
      (electionRMTNativeComplementPermutation permutation selected) exchange)) _

noncomputable def electionRMOriginalIndependentSPGraphSourceListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    FiniteListing (ElectionRMOriginalIndependentSPGraphSource vertices permutation exchange degree) :=
  sigmaListing (electionRMTCyclicInvariantMSelectedListing vertices permutation)
    (fun selected=>electionRMOriginalIndependentSPGraphPairListing vertices permutation exchange degree selected)

/-- EVERY independent physical stock and BOTH actual child graphs survive
state erasure. This is equality of whole graphs, not native-key agreement. -/
theorem election_RM_ENTIRE_native_SOURCE_to_independent_GRAPH_map_keeps_ALL_stock_and_BOTH_WHOLE_GRAPHS
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (data : ElectionRMTSameStockNativeConvolutionStock vertices permutation exchange degree) :
    let graphs:=(electionRMOriginalIndependentSPGraphSourceLabels vertices permutation exchange degree).forward data
    graphs.fst=data.fst ∧
    graphs.snd.val.fst.val=(electionRMTWholeActualBranchGraphRingCodeLabels (subtypeListing vertices data.fst.val.val)).backward data.snd.snd.fst.val ∧
    graphs.snd.val.snd.val=(electionRMTWholeParallelFactorCodeLabels (subtypeListing vertices (fun v=>¬data.fst.val.val v))).backward data.snd.snd.snd.val :=
  ⟨rfl,rfl,rfl⟩

/-- EXACT original actual RM graph count, at every physical degree/order:
all pole frames and ALL independently allocated S/P whole graph pairs.
The original full properness gate is derived/preserved, not assumed away. -/
theorem election_RM_ENTIRE_original_actual_GRAPH_incidence_TWICE_IS_FULL_independent_physical_S_P_GRAPH_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩=
      ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements.map (fun frame=>
        ((electionRMTCyclicInvariantMSelectedListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
          (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)).elements.map (fun selected=>
          finiteCardinality ⟨electionRMOriginalIndependentSPGraphPairListing
            (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
            (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected⟩)).sum)).sum := by
  let original:=electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree
  let frames:=electionRMTPhysicalFixedMPoleFrameListing vertices permutation false
  let source:=fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation false=>electionRMOriginalIndependentSPGraphSourceListing
    (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree
  let sources:=sigmaListing frames source
  let labels:=electionRMOriginalActualGraphIncidenceIndependentSPLabels vertices permutation degree
  have count:=cardinality_bijection ⟨productListing original boolListing⟩ ⟨sources⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨original⟩ ⟨boolListing⟩ ⟨productListing original boolListing⟩,
    cardinality_from_listing ⟨boolListing⟩ boolListing,
    cardinality_sigma frames (fun frame=>⟨source frame⟩) ⟨sources⟩] at count
  change finiteCardinality ⟨original⟩*2= _ at count
  refine (Nat.mul_comm _ _).trans (count.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact cardinality_sigma
    (electionRMTCyclicInvariantMSelectedListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame))
    (fun selected=>⟨electionRMOriginalIndependentSPGraphPairListing
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected⟩) ⟨source frame⟩

/-- ALL original graph/RM incidences: genuine all-degree/pole/stock sum,
with the TWO factor inherited from both independent original inverses. -/
theorem election_RM_ENTIRE_original_GLOBAL_GRAPH_incidence_TWICE_IS_FULL_independent_WHOLE_S_P_GRAPH_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      ((finListing (vertices.elements.length+1)).elements.map (fun degree=>
        ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements.map (fun frame=>
          finiteCardinality ⟨electionRMOriginalIndependentSPGraphSourceListing
            (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
            (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree.val⟩)).sum)).sum := by
  let degrees:=finListing (vertices.elements.length+1)
  let frames:=electionRMTPhysicalFixedMPoleFrameListing vertices permutation false
  let source:=fun degree : Fin (vertices.elements.length+1)=>sigmaListing frames (fun frame=>
    electionRMOriginalIndependentSPGraphSourceListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree.val)
  let sources:=sigmaListing degrees source
  let original:=electionRMTOriginalGlobalFixedRMListing vertices permutation
  let labels:=electionRMOriginalWholeGraphIncidenceIndependentSPLabels vertices permutation
  have count:=cardinality_bijection ⟨productListing original boolListing⟩ ⟨sources⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨original⟩ ⟨boolListing⟩ ⟨productListing original boolListing⟩,
    cardinality_from_listing ⟨boolListing⟩ boolListing,
    cardinality_sigma degrees (fun degree=>⟨source degree⟩) ⟨sources⟩] at count
  change finiteCardinality ⟨original⟩*2= _ at count
  refine (Nat.mul_comm _ _).trans (count.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro degree _
  exact cardinality_sigma frames (fun frame=>⟨electionRMOriginalIndependentSPGraphSourceListing
    (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
    (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree.val⟩) ⟨source degree⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The genuine S-side original class, from its actual separator and
actual one-way graph query, is one of the four source S possibilities. -/
theorem election_RM_TWELVE_ENTIRE_original_series_GRAPH_direction_HAS_exact_S_class
    {U : Type} (vertices : FiniteListing U) (graph : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (separates : ∃ joint,ElectionPhysicalTerminalSeparator graph joint)
    (residual : ElectionOriginalElevenResidual) (member : ElectionOriginalElevenGraphResidual graph residual)
    (forward : Bool) (direction : electionOriginalElevenResidualOneWayBit residual forward=true) :
    residual∈if forward then [.ras0,.ras1,.ra1,.c] else [.rbs0,.rbs1,.rb1,.d] := by
  have series : electionOriginalElevenGraphSeriesBit graph=true:=decide_eq_true separates
  have notA : residual≠.rap:=by
    intro same;subst residual
    have off : electionOriginalElevenGraphSeriesBit graph=false:=member.2.2.1
    rw [series] at off;cases off
  have notB : residual≠.rbp:=by
    intro same;subst residual
    have off : electionOriginalElevenGraphSeriesBit graph=false:=member.2.2.1
    rw [series] at off;cases off
  have notE : residual≠.e:=by
    intro same;subst residual
    have tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1)))=14:=by
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member
    obtain ⟨joint,separated⟩:=separates
    exact election_series_E_ENTIRE_ALL_original_E_graphs_HAVE_NO_terminal_SEPARATOR vertices graph tag joint separated
  have summary:=election_ring_open_ENTIRE_original_series_residual_determined_by_direction_and_FULL_prefix_flags residual forward direction notE notA notB
  rw [summary]
  generalize (if forward then electionOriginalElevenResidualForwardPromotionBit residual else electionOriginalElevenResidualBackwardPromotionBit residual)=promotion
  generalize electionOriginalElevenResidualFullSurvivalBit residual=survival
  cases forward <;> cases promotion <;> cases survival <;> simp [electionRMTOpenSeriesResidual]

/-- Every real terminal-irreducible graph with an original one-way proper
completion has its unique genuine primitive class; no child class is assumed. -/
theorem election_RM_TWELVE_ENTIRE_original_P_GRAPH_one_way_completion_DERIVES_unique_exact_P_class
    {U : Type} (vertices : FiniteListing U) (graph : ElectionSPTerminalIrreducibleFactor U) (forward : Bool)
    (proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure graph.val (Sum.inl 0) (Sum.inl 1) forward (!forward))) :
    ∃ residual : ElectionOriginalElevenResidual,ElectionOriginalElevenGraphResidual graph.val residual ∧
      residual∈(if forward then [.rap,.c,.e] else [.rbp,.d,.e]) ∧
      ∀ other,ElectionOriginalElevenGraphResidual graph.val other→other=residual := by
  have nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)))≠0:=by
    apply (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO (sumListing (finListing 2) vertices) graph.val _ _).mp
    exact ⟨forward,!forward,by cases forward <;> simp,proper⟩
  obtain ⟨residual,member,unique⟩:=election_eleven_residual_ENTIRE_ALL_original_connected_ACCEPTED_GRAPHS_have_UNIQUE_class vertices graph.val graph.property.2.1 nonzero
  have direction : electionOriginalElevenResidualOneWayBit residual forward=true:=by
    rw [←election_eleven_residual_ENTIRE_original_GRAPH_class_DETERMINES_SAME_native_ONE_WAY_queries vertices graph.val residual member forward]
    rw [election_mso_native_poles_ENTIRE_closure_accept_logical]
    exact (election_mso_pole_closure_ENTIRE_actual_original_block_test (sumListing (finListing 2) vertices) graph.val _ _ forward (!forward)).mpr proper
  have noSeries : electionOriginalElevenGraphSeriesBit graph.val=false:=decide_eq_false (fun ⟨joint,separated⟩=>graph.property.2.2 joint separated)
  have notA1 : residual≠.ra1:=by
    intro same;subst residual
    have tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)))=2:=by
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member.1
    have flags:=election_prefix_factor_ENTIRE_original_TERMINAL_IRREDUCIBLE_GRAPH_SOURCE_exact_P_refinements vertices graph.val graph.property.2.1 graph.property.2.2 (Or.inl tag)
    dsimp only at flags
    rw [election_sp_native_ENTIRE_actual_canonical_source_getter] at flags
    have off:=flags.1 tag
    have on:=(election_prefix_ENTIRE_ALL_ELEVEN_original_classes_DETERMINE_ALL_THREE_FULL_native_flags vertices graph.val .ra1 member).1
    rw [on] at off;cases off
  have notB1 : residual≠.rb1:=by
    intro same;subst residual
    have tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)))=4:=by
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member.1
    have flags:=election_prefix_factor_ENTIRE_original_TERMINAL_IRREDUCIBLE_GRAPH_SOURCE_exact_P_refinements vertices graph.val graph.property.2.1 graph.property.2.2 (Or.inr tag)
    dsimp only at flags
    rw [election_sp_native_ENTIRE_actual_canonical_source_getter] at flags
    have off:=flags.2.1 tag
    have on:=(election_prefix_ENTIRE_ALL_ELEVEN_original_classes_DETERMINE_ALL_THREE_FULL_native_flags vertices graph.val .rb1 member).2.1
    rw [on] at off;cases off
  refine ⟨residual,member,?_,unique⟩
  cases residual <;> cases forward <;>
    simp_all [electionOriginalElevenResidualOneWayBit,ElectionOriginalElevenGraphResidual,ElectionOriginalElevenResidualQueriesMatch]

/-- WHOLE actual open spine and closing graph: the DERIVED cyclic law
forces the exact original twelve S/P pair list, in BOTH orientations.
No final gate or pair-table premise is supplied. -/
theorem election_RM_TWELVE_ENTIRE_actual_open_SPINE_and_gauged_closing_GRAPH_DERIVE_exact_original_S_P_pair
    {L R : Type} {n : Nat} (leftVertices : FiniteListing L) (rightVertices : FiniteListing R) (positive : 0<n)
    (spine : ElectionSPPhysicalSeriesSpine L) (closing : ElectionSPTerminalIrreducibleFactor R)
    (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual)
    (actualOpen : electionRMTOpenSpineActualPrimitiveClassWord spine=(electionRMTCyclicOpenLetterWord letters).map some)
    (actualClosing : ElectionOriginalElevenGraphResidual (transportedRelation (electionSPPoleSwapLabels R) closing.val) (letters ⟨0,by omega⟩).val)
    (law : ElectionRMTCyclicOrientedHardCoreLaw letters) :
    ∃ first last : ElectionOriginalElevenResidual,
      ElectionOriginalElevenGraphResidual (electionSPPhysicalSeriesSpineEvaluate spine) first ∧
      ElectionOriginalElevenGraphResidual closing.val last ∧
      (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  have long : 2≤(electionSPSeriesSpineFactorWord spine).length:=by
    have count:=congrArg List.length actualOpen
    simp only [electionRMTOpenSpineActualPrimitiveClassWord,electionRMTCyclicOpenLetterWord,List.length_map,List.length_finRange] at count
    omega
  have separates:=(election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator spine).mp long
  have directionCase (forward : Bool) (members : ∀ cell,(letters cell).val∈electionRMTOpenPrimitiveAlphabet forward) :
      ∃ first last : ElectionOriginalElevenResidual,
        ElectionOriginalElevenGraphResidual (electionSPPhysicalSeriesSpineEvaluate spine) first ∧
        ElectionOriginalElevenGraphResidual closing.val last ∧
        (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
    have opened:=election_ring_cyclic_ENTIRE_original_cyclic_oriented_law_DERIVES_actual_ordered_OPEN_word_chain letters forward members law.2
    obtain ⟨output,_,native,accepted,openProper⟩:=election_ring_open_ENTIRE_actual_WHOLE_SPINE_oriented_hard_core_WORD_DERIVES_original_NATIVE_and_proper_completion
      leftVertices spine forward _ actualOpen opened.1 opened.2
    have graphNative:=native
    rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph] at graphNative
    have leftMember:=(election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate leftVertices _ output).mp graphNative
    have leftDirection : electionOriginalElevenResidualOneWayBit output forward=true:=by
      rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph] at accepted
      exact (election_eleven_residual_ENTIRE_original_GRAPH_class_DETERMINES_SAME_native_ONE_WAY_queries leftVertices _ output leftMember forward).symm.trans accepted
    have leftAllowed:=election_RM_TWELVE_ENTIRE_original_series_GRAPH_direction_HAS_exact_S_class leftVertices _ separates output leftMember forward leftDirection
    have closingFlags:=election_ring_open_ENTIRE_primitive_oriented_letter_original_direction_and_FULL_flags forward _ (members ⟨0,by omega⟩)
    have normalizedProper:=election_ring_raw_join_ENTIRE_original_GRAPH_class_direction_DERIVES_same_one_way_proper_completion
      rightVertices (transportedRelation (electionSPPoleSwapLabels R) closing.val) _ actualClosing forward closingFlags.1
    have closingProper:=election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_SAME_original_proper_completion rightVertices closing.val forward normalizedProper
    by_cases empty : (letters ⟨0,by omega⟩).val=electionRMTOpenEmptyResidual forward
    · have closingEmpty:=actualClosing
      rw [empty] at closingEmpty
      have originalEmpty:=election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_original_EMPTY_class rightVertices closing.val forward closingEmpty
      refine ⟨output,electionRMTOpenEmptyResidual (!forward),leftMember,originalEmpty,?_⟩
      cases forward <;> simpa [electionRMTOpenEmptyResidual,electionAVBlockLiteralIncidenceTail] using leftAllowed
    · obtain ⟨middle,endpoints⟩:=election_ring_cyclic_ENTIRE_occupied_closing_FORCES_BOTH_actual_open_endpoints_empty positive letters forward members law.2 empty
      have actual:=actualOpen
      rw [endpoints] at actual
      have endpoint:=(election_ring_cyclic_ENTIRE_actual_WHOLE_open_spine_empty_endpoints_DERIVE_original_C_D_GRAPH_class_and_FULL_native
        leftVertices spine forward middle actual (endpoints ▸ opened.1) (endpoints ▸ opened.2)).1
      obtain ⟨last,lastMember,lastAllowed,_⟩:=election_RM_TWELVE_ENTIRE_original_P_GRAPH_one_way_completion_DERIVES_unique_exact_P_class rightVertices closing (!forward) (by simpa only [Bool.not_not] using closingProper)
      refine ⟨electionRMTOpenEmptyResidual forward,last,endpoint,lastMember,?_⟩
      cases forward <;> simpa [electionRMTOpenEmptyResidual,electionAVBlockLiteralIncidenceTail] using lastAllowed
  rcases law.1 with forward|backward
  · exact directionCase true forward
  · exact directionCase false backward

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- COMPLETE original accepted physical frame: exact original S/P
classes and twelve-pair membership are conclusions of its whole graph gate. -/
theorem election_RM_TWELVE_ENTIRE_original_accepted_WHOLE_FRAME_DERIVES_actual_S_P_classes
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTIndependentPhysicalGammaAcceptedFamily frame) :
    ∃ first last : ElectionOriginalElevenResidual,
      ElectionOriginalElevenGraphResidual
        (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family.val (Sum.inr i)))) first ∧
      ElectionOriginalElevenGraphResidual (family.val (Sum.inl ())).val last ∧
      (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  have positive:=election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count frame
  let word:=electionRMTPhysicalFrameWordOwner frame
  let actual:=(electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame).forward family
  let letters:=electionRMTCyclicAcceptedGammaLetters vertices positive word actual
  have law:=election_ring_orientation_ENTIRE_original_COMPLETE_native_gate_DERIVES_oriented_hard_core_WORD vertices positive word actual
  have classes (cell : Fin ((electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2)) :
      ElectionOriginalElevenGraphResidual
        (electionRMTCyclicWordCellFactor word ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family.val) cell).val
        (letters cell).val:=
    (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings vertices positive word actual cell).1
  have opened:=election_ring_cyclic_ENTIRE_original_FRAME_WORD_class_coordinates_DERIVE_SAME_actual_OPEN_spine_word vertices frame family.val letters classes
  have closing:=(election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates vertices frame family.val (Sum.inl ()) _).mp (classes _)
  change ElectionOriginalElevenGraphResidual
    (transportedRelation (electionSPPoleSwapLabels _) (family.val (Sum.inl ())).val) (letters ⟨0,by omega⟩).val at closing
  exact election_RM_TWELVE_ENTIRE_actual_open_SPINE_and_gauged_closing_GRAPH_DERIVE_exact_original_S_P_pair
    (subtypeListing (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd.fst.val)
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd (Sum.inl ())) positive
    (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family.val (Sum.inr i))) (family.val (Sum.inl ())) letters opened closing law

/-- No unique graph/native data is lost: the original WHOLE physical
frame gate is EQUIVALENT to the exact original twelve S/P graph products. -/
theorem election_RM_TWELVE_ENTIRE_original_WHOLE_FRAME_GATE_IFF_exact_actual_S_P_GRAPH_pair
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd) :
    ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.snd family) ↔
      ∃ first last : ElectionOriginalElevenResidual,
        ElectionOriginalElevenGraphResidual
          (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family (Sum.inr i)))) first ∧
        ElectionOriginalElevenGraphResidual (family (Sum.inl ())).val last ∧
        (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  constructor
  · intro proper
    exact election_RM_TWELVE_ENTIRE_original_accepted_WHOLE_FRAME_DERIVES_actual_S_P_classes vertices frame ⟨family,proper⟩
  · rintro ⟨first,last,firstMember,lastMember,pair⟩
    let inner:=ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd
    let leftVertices:=subtypeListing inner frame.snd.fst.val
    let rightVertices:=electionRMTCyclicGammaCellListing inner frame.snd (Sum.inl ())
    let spine:=electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family (Sum.inr i))
    have gate:=(election_ring_raw_join_ENTIRE_actual_TWELVE_SOURCE_SP_GRAPH_products_DERIVE_WHOLE_RAW_proper_and_FULL_native_gate
      leftVertices rightVertices _ _ (election_sp_series_domain_ENTIRE_ALL_raw_spines_domain_and_RAW spine).2
      (family (Sum.inl ())).property.2.1 first last firstMember lastMember pair).2
    have ordered:=election_sp_spine_ENTIRE_actual_ordered_factor_word spine
    rw [election_sp_allocation_ENTIRE_actual_ALL_factor_native_word] at ordered
    change electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.snd.val).map
      (fun i=>electionOriginalBlockFiniteCode (family (Sum.inr i)).val (Sum.inl 0) (Sum.inl 1)))=some (electionSPSeriesSpineNative spine) at ordered
    let output:=electionOriginalExecutableGlueState false (electionSPSeriesSpineNative spine)
      (electionOriginalBlockFiniteCode (family (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1))
    apply (election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY inner frame.snd family).mpr
    refine ⟨output,?_,?_⟩
    · change (electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.snd.val).map
        (fun i=>electionOriginalBlockFiniteCode (family (Sum.inr i)).val (Sum.inl 0) (Sum.inl 1)))).map
        (fun state=>electionOriginalExecutableGlueState false state (electionOriginalBlockFiniteCode (family (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1)))=some output
      rw [ordered]
      rfl
    · dsimp only [output]
      rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph]
      exact gate

/-- EVERY actual pair has unique original graph classes, so the twelve
products cannot count the same original frame in two residual cells. -/
theorem election_RM_TWELVE_ENTIRE_actual_WHOLE_FRAME_original_S_P_classes_ARE_UNIQUE
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd)
    (first last otherFirst otherLast : ElectionOriginalElevenResidual)
    (left : ElectionOriginalElevenGraphResidual
      (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family (Sum.inr i)))) first)
    (right : ElectionOriginalElevenGraphResidual (family (Sum.inl ())).val last)
    (otherLeft : ElectionOriginalElevenGraphResidual
      (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family (Sum.inr i)))) otherFirst)
    (otherRight : ElectionOriginalElevenGraphResidual (family (Sum.inl ())).val otherLast) :
    first=otherFirst ∧ last=otherLast := by
  exact ⟨election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
    (subtypeListing (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd.fst.val) _ _ _ left otherLeft,
    election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
      (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd (Sum.inl ())) _ _ _ right otherRight⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual complete source decomposition keeps the original open S
WHOLE graph, not just its state; stocks and pole order are literal. -/
theorem election_RM_TWELVE_ENTIRE_complete_RAW_SOURCE_Gamma_open_GRAPH_IS_same_original_RING_GRAPH
    {U : Type} (vertices : FiniteListing U) (source : ElectionRMTClosingPortSource U) :
    let complete:=(electionRMTCompleteCyclicPortUnfoldLabels U).forward source
    let data:=(electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward complete
    ∀ residual : ElectionOriginalElevenResidual,
      ElectionOriginalElevenGraphResidual (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild data.fst.snd.val (fun i=>data.snd (Sum.inr i)))) residual ↔
      ElectionOriginalElevenGraphResidual ((electionRMTWholeActualBranchGraphRingCodeLabels (subtypeListing vertices source.fst.val)).backward source.snd.fst).val residual := by
  rcases source with ⟨selected,ring,parallel⟩
  cases ring
  dsimp only
  intro residual
  rfl

theorem election_RM_TWELVE_ENTIRE_complete_RAW_SOURCE_Gamma_closing_GRAPH_IS_same_original_PARALLEL_GRAPH
    {U : Type} (vertices : FiniteListing U) (source : ElectionRMTClosingPortSource U) :
    let complete:=(electionRMTCompleteCyclicPortUnfoldLabels U).forward source
    let data:=(electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward complete
    ∀ residual : ElectionOriginalElevenResidual,
      ElectionOriginalElevenGraphResidual (data.snd (Sum.inl ())).val residual ↔
      ElectionOriginalElevenGraphResidual ((electionRMTWholeParallelFactorCodeLabels (subtypeListing vertices (fun v=>¬source.fst.val v))).backward source.snd.snd).val residual := by
  rcases source with ⟨selected,ring,parallel⟩
  cases ring
  dsimp only
  intro residual
  rfl

/-- Original fixed-pole RM S/P graph population: every proper original
parent has actual unique child classes in the unchanged twelve products.
The parent gate derives the word law through its actual complete source. -/
theorem election_RM_TWELVE_ENTIRE_independent_original_S_P_GRAPH_source_DERIVES_exact_source_pair
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (graphs : ElectionRMOriginalIndependentSPGraphSource (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree) :
    ∃ first last : ElectionOriginalElevenResidual,
      ElectionOriginalElevenGraphResidual graphs.snd.val.fst.val.val first ∧
      ElectionOriginalElevenGraphResidual graphs.snd.val.snd.val.val last ∧
      (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  let inner:=ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd
  let leftVertices:=subtypeListing inner graphs.fst.val.val
  let rightVertices:=subtypeListing inner (fun v=>¬graphs.fst.val.val v)
  let left:=(electionRMTWholeActualBranchGraphRingCodeLabels leftVertices).forward graphs.snd.val.fst.val
  let right:=(electionRMTWholeParallelFactorCodeLabels rightVertices).forward graphs.snd.val.snd.val
  let raw : ElectionRMTClosingPortSource (OrdinaryTwoMark frame.val.val.fst frame.val.val.snd):=⟨graphs.fst.val,(left,right)⟩
  let complete:=(electionRMTCompleteCyclicPortUnfoldLabels _).forward raw
  have leftGraph : ((electionRMTWholeActualBranchGraphRingCodeLabels leftVertices).backward left).val=graphs.snd.val.fst.val.val:=
    congrArg Subtype.val ((electionRMTWholeActualBranchGraphRingCodeLabels leftVertices).left_inverse graphs.snd.val.fst.val)
  have rightGraph : ((electionRMTWholeParallelFactorCodeLabels rightVertices).backward right).val=graphs.snd.val.snd.val.val:=
    congrArg Subtype.val ((electionRMTWholeParallelFactorCodeLabels rightVertices).left_inverse graphs.snd.val.snd.val)
  have leftNative : electionRMTRingCodeNative leftVertices left=electionOriginalBlockFiniteCode graphs.snd.val.fst.val.val (Sum.inl 0) (Sum.inl 1):=
    (election_RM_ENTIRE_original_series_GRAPH_native_IS_same_FULL_RAW_RING_native leftVertices left).trans
      (congrArg (fun graph=>electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1)) leftGraph)
  have rightNative : electionRMTParallelCodeNative rightVertices right=electionOriginalBlockFiniteCode graphs.snd.val.snd.val.val (Sum.inl 0) (Sum.inl 1):=
    (election_rmt_recursive_ENTIRE_parallel_code_native_SAME_actual_graph rightVertices right).trans
      (congrArg (fun graph=>electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1)) rightGraph)
  have accepted : electionOriginalExecutableStateAccept (electionRMTCompleteCyclicPortNative inner complete)=true:=by
    rw [election_rmt_cyclic_ENTIRE_COMPLETE_native_IS_selected_R_and_FULL_closing_Gamma]
    rw [election_rmt_cyclic_ENTIRE_closing_SOURCE_native_IS_parallel_FULL_R_and_FULL_Gamma]
    change electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false (electionRMTRingCodeNative leftVertices left) (electionRMTParallelCodeNative rightVertices right))=true
    rw [leftNative,rightNative]
    exact (election_ring_raw_join_ENTIRE_FULL_native_parallel_ACCEPT_IFF_same_original_WHOLE_RAW_graph_proper leftVertices rightVertices _ _).mpr graphs.snd.property
  let physical : ElectionRMTPhysicalCyclicSource vertices:=⟨frame.val,complete,accepted⟩
  let data:=(electionRMTIndependentPhysicalGammaSourceLabels vertices).forward physical
  have pair:=election_RM_TWELVE_ENTIRE_original_accepted_WHOLE_FRAME_DERIVES_actual_S_P_classes vertices data.fst data.snd
  have openGraph:=election_RM_TWELVE_ENTIRE_complete_RAW_SOURCE_Gamma_open_GRAPH_IS_same_original_RING_GRAPH inner raw
  have closeGraph:=election_RM_TWELVE_ENTIRE_complete_RAW_SOURCE_Gamma_closing_GRAPH_IS_same_original_PARALLEL_GRAPH inner raw
  change ∃ first last : ElectionOriginalElevenResidual,
    ElectionOriginalElevenGraphResidual
      (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild
        ((electionRMTCompleteCyclicGammaGraphFamilyLabels inner).forward complete).fst.snd.val
        (fun i=>((electionRMTCompleteCyclicGammaGraphFamilyLabels inner).forward complete).snd (Sum.inr i)))) first ∧
    ElectionOriginalElevenGraphResidual (((electionRMTCompleteCyclicGammaGraphFamilyLabels inner).forward complete).snd (Sum.inl ())).val last ∧
    (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail at pair
  obtain ⟨first,last,firstMember,lastMember,inTable⟩:=pair
  have firstOriginal:=((openGraph first).mp firstMember)
  have lastOriginal:=((closeGraph last).mp lastMember)
  change ElectionOriginalElevenGraphResidual ((electionRMTWholeActualBranchGraphRingCodeLabels leftVertices).backward left).val first at firstOriginal
  change ElectionOriginalElevenGraphResidual ((electionRMTWholeParallelFactorCodeLabels rightVertices).backward right).val last at lastOriginal
  rw [leftGraph] at firstOriginal
  rw [rightGraph] at lastOriginal
  exact ⟨first,last,firstOriginal,lastOriginal,inTable⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMOriginalTwelveSourcePair :=
  {pair : ElectionOriginalElevenResidual×ElectionOriginalElevenResidual // pair∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail}

def electionRMOriginalTwelveSourcePairListing : FiniteListing ElectionRMOriginalTwelveSourcePair where
  elements:=((.ras0,.d)::electionAVBlockLiteralIncidenceTail).attach
  nodup:=by
    apply election_finite_closure_ENTIRE_nodup_of_map (fun pair : ElectionRMOriginalTwelveSourcePair=>pair.val)
    have law : ((.ras0,.d)::electionAVBlockLiteralIncidenceTail).attach.map (fun pair=>pair.val)=
        ((.ras0,.d)::electionAVBlockLiteralIncidenceTail).map id:=List.attach_map_val (f:=id)
    rw [List.map_id] at law
    rw [law]
    simp [electionAVBlockLiteralIncidenceTail]
  complete pair:=List.mem_attach _ pair

theorem election_RM_TWELVE_ENTIRE_actual_source_PAIR_listing_IS_literal_original_order :
    electionRMOriginalTwelveSourcePairListing.elements.map Subtype.val=(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  have law : ((.ras0,.d)::electionAVBlockLiteralIncidenceTail).attach.map (fun pair=>pair.val)=
      ((.ras0,.d)::electionAVBlockLiteralIncidenceTail).map id:=List.attach_map_val (f:=id)
  rw [List.map_id] at law
  exact law

theorem election_RM_TWELVE_ENTIRE_actual_source_PAIR_listing_has_exactly_TWELVE_elements :
    electionRMOriginalTwelveSourcePairListing.elements.length=12 := by
  change (((.ras0,.d)::electionAVBlockLiteralIncidenceTail).attach).length=12
  rw [List.length_attach]
  rfl

/-- Exact full original graph predicate before class selection. No
canonical graph or source image restricts either independent child stock. -/
theorem election_RM_TWELVE_ENTIRE_independent_original_S_P_GRAPH_proper_IFF_exact_source_pair
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame))
    (left : ElectionRMOriginalFixedSeriesGraph
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
      (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree)
    (right : ElectionRMOriginalFixedParallelGraph
      (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false) :
    ElectionOriginalProperBlockCondition (electionMSOParallelEdges 2 0 left.val.val right.val.val) ↔
      ∃ first last : ElectionOriginalElevenResidual,
        ElectionOriginalElevenGraphResidual left.val.val first ∧ ElectionOriginalElevenGraphResidual right.val.val last ∧
        (first,last)∈(.ras0,.d)::electionAVBlockLiteralIncidenceTail := by
  constructor
  · intro proper
    exact election_RM_TWELVE_ENTIRE_independent_original_S_P_GRAPH_source_DERIVES_exact_source_pair vertices permutation degree frame ⟨selected,⟨(left,right),proper⟩⟩
  · rintro ⟨first,last,firstMember,lastMember,pair⟩
    exact (election_ring_raw_join_ENTIRE_actual_TWELVE_SOURCE_SP_GRAPH_products_DERIVE_WHOLE_RAW_proper_and_FULL_native_gate
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v)) _ _
      (electionSPActualBranchConnectedGraph left.val).property.2 right.val.property.2.1 first last firstMember lastMember pair).1

abbrev ElectionRMOriginalTwelveClassifiedSPGraphs {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :=
  Sigma (fun pair : ElectionRMOriginalTwelveSourcePair=>
    {left : ElectionRMOriginalFixedSeriesGraph
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
      (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree //
      ElectionOriginalElevenGraphResidual left.val.val pair.val.fst}×
    {right : ElectionRMOriginalFixedParallelGraph
      (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false //
      ElectionOriginalElevenGraphResidual right.val.val pair.val.snd})

/-- Extensionality keeps equality on independent whole graphs while
transporting only their original finite class predicates. -/
theorem election_RM_TWELVE_ENTIRE_classified_GRAPH_pair_ext
    {L R : Type} (left : L→ElectionOriginalElevenResidual→Prop) (right : R→ElectionOriginalElevenResidual→Prop)
    (first last : Sigma (fun pair : ElectionRMOriginalTwelveSourcePair=>{l : L // left l pair.val.fst}×{r : R // right r pair.val.snd}))
    (pair : first.fst=last.fst) (sameLeft : first.snd.fst.val=last.snd.fst.val) (sameRight : first.snd.snd.val=last.snd.snd.val) : first=last := by
  rcases first with ⟨first,⟨l,r⟩⟩
  rcases last with ⟨last,⟨s,t⟩⟩
  cases pair
  exact congrArg (Sigma.mk first) (Prod.ext (Subtype.ext sameLeft) (Subtype.ext sameRight))

/-- Independent graph allocation from an actual twelve-pair cell. -/
noncomputable def electionRMOriginalTwelveClassGraphAllocate {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame))
    (data : ElectionRMOriginalTwelveClassifiedSPGraphs vertices permutation degree frame selected) :
    ElectionRMOriginalIndependentSPGraphPair
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected :=
  ⟨(data.snd.fst.val,data.snd.snd.val),
    (election_RM_TWELVE_ENTIRE_independent_original_S_P_GRAPH_proper_IFF_exact_source_pair
      vertices permutation degree frame selected data.snd.fst.val data.snd.snd.val).mpr
        ⟨data.fst.val.fst,data.fst.val.snd,data.snd.fst.property,data.snd.snd.property,data.fst.property⟩⟩

/-- Class extraction from the WHOLE original pair gate; existence was
proved through its actual full native/cyclic source, not supplied. -/
noncomputable def electionRMOriginalTwelveClassGraphExtract {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame))
    (graphs : ElectionRMOriginalIndependentSPGraphPair
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected) :
    ElectionRMOriginalTwelveClassifiedSPGraphs vertices permutation degree frame selected := by
  have classified:=election_RM_TWELVE_ENTIRE_independent_original_S_P_GRAPH_source_DERIVES_exact_source_pair vertices permutation degree frame ⟨selected,graphs⟩
  let first:=Classical.choose classified
  have firstSpec:=Classical.choose_spec classified
  let last:=Classical.choose firstSpec
  have lastSpec:=Classical.choose_spec firstSpec
  exact ⟨⟨(first,last),lastSpec.2.2⟩,⟨graphs.val.fst,lastSpec.1⟩,⟨graphs.val.snd,lastSpec.2.1⟩⟩

/-- BOTH independent physical graph/twelve-class product inverses.
Backward assembles the supplied original child graphs and derives the
actual whole parent gate from the unchanged literal twelve products. -/
noncomputable def electionRMOriginalIndependentTwelveGraphProductLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :
    LabelIso (ElectionRMOriginalIndependentSPGraphPair
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected)
      (ElectionRMOriginalTwelveClassifiedSPGraphs vertices permutation degree frame selected) where
  forward:=electionRMOriginalTwelveClassGraphExtract vertices permutation degree frame selected
  backward:=electionRMOriginalTwelveClassGraphAllocate vertices permutation degree frame selected
  left_inverse _:=Subtype.ext rfl
  right_inverse data:=by
    let rebuilt:=electionRMOriginalTwelveClassGraphExtract vertices permutation degree frame selected
      (electionRMOriginalTwelveClassGraphAllocate vertices permutation degree frame selected data)
    have leftMember : ElectionOriginalElevenGraphResidual data.snd.fst.val.val.val rebuilt.fst.val.fst:=rebuilt.snd.fst.property
    have rightMember : ElectionOriginalElevenGraphResidual data.snd.snd.val.val.val rebuilt.fst.val.snd:=rebuilt.snd.snd.property
    have first:=election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val) _ _ _ leftMember data.snd.fst.property
    have last:=election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v)) _ _ _ rightMember data.snd.snd.property
    exact election_RM_TWELVE_ENTIRE_classified_GRAPH_pair_ext _ _ rebuilt data (Subtype.ext (Prod.ext first last)) rfl rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMOriginalFixedSeriesClassGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (residual : ElectionOriginalElevenResidual) :=
  subtypeListing (electionRMOriginalFixedSeriesGraphListing vertices permutation exchange degree)
    (fun graph=>ElectionOriginalElevenGraphResidual graph.val.val residual)

noncomputable def electionRMOriginalFixedParallelClassGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (residual : ElectionOriginalElevenResidual) :=
  subtypeListing (electionRMOriginalFixedParallelGraphListing vertices permutation exchange)
    (fun graph=>ElectionOriginalElevenGraphResidual graph.val.val residual)

noncomputable def electionRMOriginalTwelveClassifiedSPGraphListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :
    FiniteListing (ElectionRMOriginalTwelveClassifiedSPGraphs vertices permutation degree frame selected) :=
  sigmaListing electionRMOriginalTwelveSourcePairListing (fun pair=>productListing
    (electionRMOriginalFixedSeriesClassGraphListing
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
      (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree pair.val.fst)
    (electionRMOriginalFixedParallelClassGraphListing
      (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
      (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false pair.val.snd))

/-- ENTIRE original independent S/P graph population: exact disjoint
sum over the literal twelve products, with all original graph stocks.
The whole-parent test is proved equivalent, not presumed to be a grammar. -/
theorem election_RM_TWELVE_ENTIRE_independent_original_WHOLE_S_P_GRAPH_count_IS_FULL_actual_source_TWELVE_product_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :
    finiteCardinality ⟨electionRMOriginalIndependentSPGraphPairListing
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected⟩=
      (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
        finiteCardinality ⟨electionRMOriginalFixedSeriesClassGraphListing
          (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
          (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree pair.val.fst⟩*
        finiteCardinality ⟨electionRMOriginalFixedParallelClassGraphListing
          (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
          (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false pair.val.snd⟩)).sum := by
  let labels:=electionRMOriginalIndependentTwelveGraphProductLabels vertices permutation degree frame selected
  let original:=electionRMOriginalIndependentSPGraphPairListing
    (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
    (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) false degree selected
  let first:=fun pair : ElectionRMOriginalTwelveSourcePair=>electionRMOriginalFixedSeriesClassGraphListing
    (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
    (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree pair.val.fst
  let last:=fun pair : ElectionRMOriginalTwelveSourcePair=>electionRMOriginalFixedParallelClassGraphListing
    (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
    (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false pair.val.snd
  let whole:=electionRMOriginalTwelveClassifiedSPGraphListing vertices permutation degree frame selected
  have count:=cardinality_bijection ⟨original⟩ ⟨whole⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_sigma electionRMOriginalTwelveSourcePairListing
    (fun pair=>⟨productListing (first pair) (last pair)⟩) ⟨whole⟩] at count
  refine count.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact cardinality_product ⟨first pair⟩ ⟨last pair⟩ ⟨productListing (first pair) (last pair)⟩

/-- BOTH global original graph/RM/orientation and actual twelve GRAPH
product allocation/recovery maps, across ALL physical degree/frame/stocks.
No pole pair, child graph, automaton state or class is assumed in advance. -/
noncomputable def electionRMOriginalWholeGraphIncidenceTwelveProductsLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRM permutation)×Bool)
      (Sigma (fun degree : Fin (vertices.elements.length+1)=>
        Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation false=>
          Sigma (fun selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)=>
            ElectionRMOriginalTwelveClassifiedSPGraphs vertices permutation degree.val frame selected)))) :=
  (electionRMOriginalWholeGraphIncidenceIndependentSPLabels vertices permutation).trans
    (fiberwiseLabelIso (fun degree=>fiberwiseLabelIso (fun frame=>fiberwiseLabelIso (fun selected=>
      electionRMOriginalIndependentTwelveGraphProductLabels vertices permutation degree.val frame selected))))

/-- The FULL original GLOBAL graph/RM incidence count equals the EXACT
literal twelve-product sum over ALL actual degrees, pole frames and separate
physical child stocks. TWO is the proved original orientation multiplicity. -/
theorem election_RM_TWELVE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_FULL_actual_TWELVE_SOURCE_GRAPH_product_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      ((finListing (vertices.elements.length+1)).elements.map (fun degree=>
        ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements.map (fun frame=>
          ((electionRMTCyclicInvariantMSelectedListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
            (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)).elements.map (fun selected=>
            (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
              finiteCardinality ⟨electionRMOriginalFixedSeriesClassGraphListing
                (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
                (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree.val pair.val.fst⟩*
              finiteCardinality ⟨electionRMOriginalFixedParallelClassGraphListing
                (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
                (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false pair.val.snd⟩)).sum)).sum)).sum)).sum := by
  have whole:=election_RM_ENTIRE_original_GLOBAL_GRAPH_incidence_TWICE_IS_FULL_independent_WHOLE_S_P_GRAPH_SUM vertices permutation
  refine whole.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro degree _
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  let inner:=ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd
  let action:=electionRMTPhysicalFixedMSurvivorPermutation permutation false frame
  let source:=electionRMOriginalIndependentSPGraphSourceListing inner action false degree.val
  have split:=cardinality_sigma (electionRMTCyclicInvariantMSelectedListing inner action)
    (fun selected=>⟨electionRMOriginalIndependentSPGraphPairListing inner action false degree.val selected⟩) ⟨source⟩
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_RM_TWELVE_ENTIRE_independent_original_WHOLE_S_P_GRAPH_count_IS_FULL_actual_source_TWELVE_product_SUM vertices permutation degree.val frame selected

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine open-ring degree is bounded by the SAME physical private
population plus its TWO poles, even before any parent gate or class. -/
theorem election_RM_SOURCE_ENTIRE_RAW_RING_actual_degree_IS_bounded_by_private_stock_PLUS_TWO
    {U : Type} (vertices : FiniteListing U) (code : ElectionRMTRingCode U) :
    (electionRMTRingBoundaryWord code).length≤vertices.elements.length+2 := by
  cases code with
  | node allocation positive children=>
    have bound:=election_sp_allocation_ENTIRE_joint_word_finite_bound vertices allocation
    change (electionRMTSeriesBoundaryWord allocation).length≤vertices.elements.length+2
    rw [election_rmt_port_ENTIRE_boundary_word_exact_original_joint_word]
    simp only [List.length_append,List.length_singleton,List.length_map]
    omega

theorem election_RM_SOURCE_ENTIRE_original_S_GRAPH_genuine_degree_IS_bounded_by_same_private_stock_PLUS_TWO
    {U : Type} (vertices : FiniteListing U)
    (graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch E}) :
    electionRMOriginalSeriesGraphDegree vertices graph≤vertices.elements.length+2 := by
  let code:=(electionRMTWholeActualBranchGraphRingCodeLabels vertices).forward graph
  have inverse:=(electionRMTWholeActualBranchGraphRingCodeLabels vertices).left_inverse graph
  have same:=election_RM_ENTIRE_original_series_GRAPH_degree_IS_same_actual_RAW_RING_degree vertices code
  rw [inverse] at same
  rw [←same]
  exact election_RM_SOURCE_ENTIRE_RAW_RING_actual_degree_IS_bounded_by_private_stock_PLUS_TWO vertices code

/-- BOTH complete S-class degree-erasure maps. The bound is derived
from the actual graph, so no original S graph is omitted at ANY order. -/
noncomputable def electionRMOriginalSeriesClassFullDegreeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual) (bound : Nat)
    (contains : vertices.elements.length+2≤bound) :
    LabelIso (Sigma (fun degree : Fin (bound+1)=>
      {graph : ElectionRMOriginalFixedSeriesGraph vertices permutation false degree.val // ElectionOriginalElevenGraphResidual graph.val.val residual}))
      (ElectionOriginalFixedSeriesResidualGraph permutation residual) where
  forward data:=⟨⟨data.snd.val.val,data.snd.val.property.2⟩,data.snd.property⟩
  backward graph:=
    ⟨⟨electionRMOriginalSeriesGraphDegree vertices graph.val.val,
      Nat.lt_succ_of_le (Nat.le_trans (election_RM_SOURCE_ENTIRE_original_S_GRAPH_genuine_degree_IS_bounded_by_same_private_stock_PLUS_TWO vertices graph.val.val) contains)⟩,
      ⟨⟨graph.val.val,rfl,graph.val.property⟩,graph.property⟩⟩
  left_inverse data:=by
    rcases data with ⟨⟨degree,within⟩,⟨⟨graph,actual,fixed⟩,member⟩⟩
    cases actual
    rfl
  right_inverse _:=rfl

/-- The ENTIRE genuine S degree sum is the original physical S stock,
then the same independently proved unfuelled source evaluator. -/
theorem election_RM_SOURCE_ENTIRE_ALL_genuine_S_degrees_count_IS_original_S_GRAPH_and_unfuelled_SOURCE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (residual : ElectionOriginalElevenResidual) (bound : Nat) (contains : vertices.elements.length+2≤bound) :
    ((finListing (bound+1)).elements.map (fun degree=>
      finiteCardinality ⟨electionRMOriginalFixedSeriesClassGraphListing vertices permutation false degree.val residual⟩)).sum=
      electionOriginalNumericSResidualSourceEvaluator residual (actualPermutationNumericProfile vertices permutation) := by
  let degrees:=finListing (bound+1)
  let fibres:=fun degree : Fin (bound+1)=>electionRMOriginalFixedSeriesClassGraphListing vertices permutation false degree.val residual
  let whole:=sigmaListing degrees fibres
  let original:=electionOriginalFixedSeriesResidualGraphListing vertices permutation residual
  let labels:=electionRMOriginalSeriesClassFullDegreeLabels vertices permutation residual bound contains
  have count:=cardinality_bijection ⟨whole⟩ ⟨original⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_sigma degrees (fun degree=>⟨fibres degree⟩) ⟨whole⟩,
    cardinality_from_listing ⟨original⟩ original] at count
  exact count.trans (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE vertices permutation residual)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- On a genuine terminal-irreducible P graph, the five source P classes
are exactly their FULL original closure tags. S refinements are excluded
by the actual graph's irreducibility, not by a source grammar premise. -/
theorem election_RM_SOURCE_ENTIRE_original_primitive_P_class_IFF_actual_FULL_native_TAG
    {U : Type} (vertices : FiniteListing U) (graph : ElectionSPTerminalIrreducibleFactor U)
    (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    ElectionOriginalElevenGraphResidual graph.val residual ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)))=electionOriginalElevenResidualBaseTag residual := by
  have direction (forward : Bool) (proper : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure graph.val (Sum.inl 0) (Sum.inl 1) forward (!forward)))
      (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)))=(if forward then 2 else 4)) :
      ElectionOriginalElevenGraphResidual graph.val (if forward then .rap else .rbp) := by
    obtain ⟨actual,member,possible,_⟩:=election_RM_TWELVE_ENTIRE_original_P_GRAPH_one_way_completion_DERIVES_unique_exact_P_class vertices graph forward proper
    rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)] at tag
    cases forward <;> simp only [ite_true,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at possible tag ⊢
    all_goals rcases possible with rfl|rfl|rfl
    all_goals first | exact member | exact False.elim (by dsimp only [ElectionOriginalElevenGraphResidual,ElectionOriginalElevenResidualQueriesMatch] at member;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · constructor
    · intro member
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member.1
    · intro tag
      exact direction true (election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD vertices graph.val tag) tag
  · constructor
    · intro member
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member.1
    · intro tag
      exact direction false (election_prefix_ENTIRE_actual_B_native_TAG_DERIVES_original_BACKWARD vertices graph.val tag) tag
  all_goals
    rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
    exact Iff.rfl

abbrev ElectionRMOriginalFixedPTagGraph {U : Type} (permutation : LabelIso U U) (tag : Nat) :=
  {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=tag} //
    transportedRelation (electionSPPhysicalPoleActionLabels false permutation) graph.val.val=graph.val.val}

noncomputable def electionRMOriginalPrimitiveClassTagLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    LabelIso {graph : ElectionRMOriginalFixedParallelGraph permutation false // ElectionOriginalElevenGraphResidual graph.val.val residual}
      (ElectionRMOriginalFixedPTagGraph permutation (electionOriginalElevenResidualBaseTag residual)) where
  forward graph:=⟨⟨graph.val.val,(election_RM_SOURCE_ENTIRE_original_primitive_P_class_IFF_actual_FULL_native_TAG vertices graph.val.val residual allowed).mp graph.property⟩,graph.val.property⟩
  backward graph:=⟨⟨graph.val.val,graph.property⟩,(election_RM_SOURCE_ENTIRE_original_primitive_P_class_IFF_actual_FULL_native_TAG vertices graph.val.val residual allowed).mpr graph.val.property⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- Exact original bare P bodies. Promoted ONE seeds do not occur here. -/
def ElectionRMOriginalBarePBodyGraph {U : Type} (residual : ElectionOriginalElevenResidual) (permutation : LabelIso U U) : Type :=
  match residual with
  | .rap=>ElectionNetworkOriginalPABodyGraph false permutation
  | .rbp=>ElectionNetworkOriginalPBBodyGraph false permutation
  | .c=>ElectionNetworkOriginalCDEBodyGraph ⟨10,by simp⟩ false permutation
  | .d=>ElectionNetworkOriginalCDEBodyGraph ⟨12,by simp⟩ false permutation
  | .e=>ElectionNetworkOriginalCDEBodyGraph ⟨14,by simp⟩ false permutation
  | _=>Empty

noncomputable def electionRMOriginalBarePBodyGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual) : FiniteListing (ElectionRMOriginalBarePBodyGraph residual permutation) :=
  match residual with
  | .rap=>electionNetworkOriginalPABodyGraphListing false vertices permutation
  | .rbp=>electionNetworkOriginalPBBodyGraphListing false vertices permutation
  | .c=>electionNetworkOriginalCDEBodyGraphListing ⟨10,by simp⟩ false vertices permutation
  | .d=>electionNetworkOriginalCDEBodyGraphListing ⟨12,by simp⟩ false vertices permutation
  | .e=>electionNetworkOriginalCDEBodyGraphListing ⟨14,by simp⟩ false vertices permutation
  | .ras0 | .ras1 | .ra1 | .rbs0 | .rbs1 | .rb1=>⟨[],by simp,fun e=>nomatch e⟩

/-- The actual RM complement is nonempty. Its full original class stock
is exactly the TRUE bare P body, including every pole flag/branch/return.
Nonempty branch partition is DERIVED from the same private population. -/
noncomputable def electionRMOriginalNonemptyPrimitiveClassBareBodyLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (inhabited : Nonempty U) (residual : ElectionOriginalElevenResidual)
    (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    LabelIso {graph : ElectionRMOriginalFixedParallelGraph permutation false // ElectionOriginalElevenGraphResidual graph.val.val residual}
      (ElectionRMOriginalBarePBodyGraph residual permutation) := by
  cases residual
  all_goals try exact False.elim (by simpa using allowed)
  · exact electionRMOriginalPrimitiveClassTagLabels vertices permutation .rap (by simp)
  · exact electionRMOriginalPrimitiveClassTagLabels vertices permutation .rbp (by simp)
  all_goals
    refine (electionRMOriginalPrimitiveClassTagLabels vertices permutation _ (by simp)).trans ?_
    exact {
      forward:=fun graph=>⟨graph,⟨Quotient.mk _ (Classical.choice inhabited)⟩⟩
      backward:=fun graph=>graph.val
      left_inverse:=fun _=>rfl
      right_inverse:=fun _=>rfl
    }

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal TRUE primitive P body ports, with no promoted seed term. -/
noncomputable def electionRMOriginalBarePSource (residual : ElectionOriginalElevenResidual) (bound : Nat) : ElectionRationalCycleTable :=
  match residual with
  | .rap=>electionNetworkOriginalPABareSourceIndex false bound
  | .rbp=>electionOriginalPBBareSourceIndex false bound
  | .c=>electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ false bound
  | .d=>electionNetworkOriginalCDEBareSourceIndex ⟨12,by simp⟩ false bound
  | .e=>electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ false bound
  | _=>[]

/-- Genuine independently counted original P population on its original
numeric physical stock. Neither a scalar source nor a floor defines it. -/
noncomputable def electionRMOriginalBarePBodyNumericCount (residual : ElectionOriginalElevenResidual)
    (profile : NumericCycleProfile) : Nat :=
  finiteCardinality ⟨electionRMOriginalBarePBodyGraphListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) residual⟩

/-- EVERY physical original P body count is exactly the literal bare
source getter at EVERY containing cutoff, retaining the FULL centralizer. -/
theorem election_RM_SOURCE_ENTIRE_original_P_BODY_GRAPH_count_IS_literal_BARE_P_getter_ALL_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) (residual : ElectionOriginalElevenResidual)
    (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    electionRationalCycleGet (electionRMOriginalBarePSource residual bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMOriginalBarePBodyGraphListing vertices permutation residual⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [cardinality_from_listing ⟨electionRMOriginalBarePBodyGraphListing vertices permutation residual⟩
    (electionRMOriginalBarePBodyGraphListing vertices permutation residual)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [electionRMOriginalBarePSource,electionRMOriginalBarePBodyGraphListing,
    electionNetworkOriginalPABareSourceIndex,electionNetworkOriginalPABodyGraphListing]
  · exact (election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter vertices permutation bound within).symm
  · change electionRationalCycleGet (electionOriginalPBBareSourceIndex false bound) _=
      mkRat ((electionNetworkOriginalPBBodyGraphListing false vertices permutation).elements.length : Int) _
    have getter:=election_BC_mirror_ENTIRE_BOTH_literal_P_B_SOURCE_key_getter_EQUALS_original_BARE_P_A false bound
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))
    have count:=election_BC_mirror_ENTIRE_BOTH_original_PHYSICAL_P_B_BODY_count_EQUALS_P_A false vertices permutation
    have pa:=election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter vertices permutation bound within
    exact getter.trans (pa.symm.trans (congrArg (fun n : Nat=>mkRat (n : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))) count.symm))
  · exact election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter ⟨10,by simp⟩ false vertices permutation bound within
  · exact election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter ⟨12,by simp⟩ false vertices permutation bound within
  · exact election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter ⟨14,by simp⟩ false vertices permutation bound within

theorem election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N
    (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e])
    (profile : NumericCycleProfile) (bound : Nat) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRMOriginalBarePSource residual bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMOriginalBarePBodyNumericCount residual profile : Int) (numericCycleCentralizerFactor profile) := by
  have physical:=election_RM_SOURCE_ENTIRE_original_P_BODY_GRAPH_count_IS_literal_BARE_P_getter_ALL_N
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) bound
    (by rw [numeric_cycle_profile_vertex_weight];exact within) residual allowed
  have inventory:=numeric_cycle_profile_permutation_inventory profile
  rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at physical
  exact physical

/-- Inventory invariance follows from full original P counts and exact
source getters at ALL profiles, without identifying physical populations. -/
theorem election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_inventory_invariant
    (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e])
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) :
    electionRMOriginalBarePBodyNumericCount residual first=electionRMOriginalBarePBodyNumericCount residual last := by
  let bound:=numericCycleProfileWeight first+numericCycleProfileWeight last
  have f:=election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N residual allowed first bound (by dsimp only [bound];omega)
  have l:=election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N residual allowed last bound (by dsimp only [bound];omega)
  rw [ggf_profile_word_inventory_equal _ _ same,numeric_centralizer_factor_profile_invariant _ _ same] at f
  have normalized:=congrArg (fun value : Rat=>(value*(numericCycleCentralizerFactor last : Rat)).floor.toNat) (f.symm.trans l)
  rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Rat.floor_intCast,Int.toNat_natCast,Int.toNat_natCast] at normalized
  exact normalized

/-- The physical P body stock and genuine numeric counter are equal at
EVERY order/action, including zero/empty bodies. No finite prefix is used. -/
theorem election_RM_SOURCE_ENTIRE_actual_PHYSICAL_P_BODY_GRAPH_count_IS_genuine_numeric_BODY_counter
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    finiteCardinality ⟨electionRMOriginalBarePBodyGraphListing vertices permutation residual⟩=
      electionRMOriginalBarePBodyNumericCount residual (actualPermutationNumericProfile vertices permutation) := by
  let profile:=actualPermutationNumericProfile vertices permutation
  have f:=election_RM_SOURCE_ENTIRE_original_P_BODY_GRAPH_count_IS_literal_BARE_P_getter_ALL_N vertices permutation vertices.elements.length (Nat.le_refl _) residual allowed
  have l:=election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N residual allowed profile vertices.elements.length
    (by rw [actual_permutation_numeric_profile_weight];exact Nat.le_refl _)
  have normalized:=congrArg (fun value : Rat=>(value*(numericCycleCentralizerFactor profile : Rat)).floor.toNat) (f.symm.trans l)
  rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Rat.floor_intCast,Int.toNat_natCast,Int.toNat_natCast] at normalized
  exact normalized

/-- Actual nonempty RM closing complement: full original P class count
is joined to the literal independently counted bare P source population. -/
theorem election_RM_SOURCE_ENTIRE_actual_NONEMPTY_closing_P_CLASS_GRAPH_count_IS_genuine_P_BODY_numeric_counter
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (inhabited : Nonempty U)
    (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    finiteCardinality ⟨electionRMOriginalFixedParallelClassGraphListing vertices permutation false residual⟩=
      electionRMOriginalBarePBodyNumericCount residual (actualPermutationNumericProfile vertices permutation) := by
  let labels:=electionRMOriginalNonemptyPrimitiveClassBareBodyLabels vertices permutation inhabited residual allowed
  have count:=cardinality_bijection ⟨electionRMOriginalFixedParallelClassGraphListing vertices permutation false residual⟩
    ⟨electionRMOriginalBarePBodyGraphListing vertices permutation residual⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans (election_RM_SOURCE_ENTIRE_actual_PHYSICAL_P_BODY_GRAPH_count_IS_genuine_numeric_BODY_counter vertices permutation residual allowed)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The closing side of EACH literal source pair is a true primitive P class. -/
theorem election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class
    (pair : ElectionRMOriginalTwelveSourcePair) : pair.val.snd∈[.rap,.rbp,.c,.d,.e] := by
  have member:=pair.property
  simp only [electionAVBlockLiteralIncidenceTail,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rw [h]; simp

/-- The actual selected stock and its two distinct poles fit inside the
SAME whole physical population. This derives the complete degree bound. -/
theorem election_RM_SOURCE_ENTIRE_actual_selected_stock_PLUS_TWO_IS_within_whole_population
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :
    (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val).elements.length+2≤vertices.elements.length := by
  have size:=two_header_marked_size vertices frame.val.val.fst frame.val.val.snd frame.val.property
  have bound : (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val).elements.length≤
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd).elements.length := by
    rw [subtypeListing_length]
    exact List.length_filter_le _ _
  omega

/-- Genuine original BODY source populations for the twelve products.
The S evaluator is unfuelled; P counts its original physical graph stock. -/
noncomputable def electionRMOriginalTwelveBodyProfileWeight (first last : NumericCycleProfile) : Nat :=
  (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
    electionOriginalNumericSResidualSourceEvaluator pair.val.fst first*
      electionRMOriginalBarePBodyNumericCount pair.val.snd last)).sum

/-- EVERY selected/complement stock, not a chosen representative, joins
ALL genuine degrees to the complete original S/P source counters. -/
theorem election_RM_SOURCE_ENTIRE_ALL_genuine_degrees_actual_selected_GRAPH_products_IS_full_BODY_source_weight
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false)
    (selected : ElectionRMTCyclicInvariantMSelected (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)) :
    ((finListing (vertices.elements.length+1)).elements.map (fun degree=>
      (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
        finiteCardinality ⟨electionRMOriginalFixedSeriesClassGraphListing
          (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
          (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false degree.val pair.val.fst⟩*
        finiteCardinality ⟨electionRMOriginalFixedParallelClassGraphListing
          (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
          (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected) false pair.val.snd⟩)).sum)).sum=
      electionRMOriginalTwelveBodyProfileWeight
        (actualPermutationNumericProfile (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
          (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected))
        (actualPermutationNumericProfile (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
          (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected)) := by
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  rw [sum_map_mul_right_nat,
    election_RM_SOURCE_ENTIRE_ALL_genuine_S_degrees_count_IS_original_S_GRAPH_and_unfuelled_SOURCE _ _ _ _
      (election_RM_SOURCE_ENTIRE_actual_selected_stock_PLUS_TWO_IS_within_whole_population vertices permutation frame selected),
    election_RM_SOURCE_ENTIRE_actual_NONEMPTY_closing_P_CLASS_GRAPH_count_IS_genuine_P_BODY_numeric_counter _ _ selected.property.2 _
      (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair)]

/-- Full original graph/RM incidence count at EVERY physical action.
Its complete degree sum is DERIVED and eliminated, retaining independent
nonempty S/P stocks, actual whole graphs and exact TWO orientations. -/
theorem election_RM_SOURCE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_FULL_actual_BODY_source_weight_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements.map (fun frame=>
        ((electionRMTCyclicInvariantMSelectedListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
          (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame)).elements.map (fun selected=>
          electionRMOriginalTwelveBodyProfileWeight
            (actualPermutationNumericProfile (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) selected.val.val)
              (electionRMTNativeSelectedPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected))
            (actualPermutationNumericProfile (subtypeListing (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd) (fun v=>¬selected.val.val v))
              (electionRMTNativeComplementPermutation (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) selected)))).sum)).sum := by
  rw [election_RM_TWELVE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_FULL_actual_TWELVE_SOURCE_GRAPH_product_SUM,
    sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_RM_SOURCE_ENTIRE_ALL_genuine_degrees_actual_selected_GRAPH_products_IS_full_BODY_source_weight vertices permutation frame selected

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A true original primitive P body has an actual private vertex.
For A/B this is the distinguished actual branch; C/D/E use the genuine
nonempty parallel partition. No promoted atomic seed is introduced. -/
theorem election_RM_SOURCE_ENTIRE_original_P_BODY_GRAPH_DERIVES_nonempty_private_stock
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (allowed : residual∈[.rap,.rbp,.c,.d,.e]) (body : ElectionRMOriginalBarePBodyGraph residual permutation) : Nonempty U := by
  have pa (graph : ElectionNetworkOriginalPABodyGraph false permutation) : Nonempty U := by
    let data:=(electionOriginalParallelAGraphFlagLabels vertices).forward graph.val
    obtain ⟨cell,_,_⟩:=data.fst.property.2.2
    exact Quotient.inductionOn cell (fun v=>⟨v⟩)
  cases residual with
  | rap=>exact pa body
  | rbp=>exact pa ((electionNetworkOriginalPBBodyPoleSwapPALabels false vertices permutation).forward body)
  | c | d | e=>exact Quotient.inductionOn (Classical.choice body.property) (fun v=>⟨v⟩)
  | ras0 | ras1 | ra1 | rbs0 | rbs1 | rb1=>cases body

/-- Entire source populations vanish on either empty original stock.
These are graph-domain facts, not a discarded zero-order coefficient. -/
theorem election_RM_SOURCE_ENTIRE_original_S_numeric_count_empty_IS_ZERO
    (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile=0) :
    electionOriginalNumericSResidualSourceEvaluator residual profile=0 := by
  rw [←election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE]
  have none : (numericCycleProfileVertexListing profile).elements=[] :=
    List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans empty)
  have zero:=cardinality_empty ⟨electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) residual⟩
    (by
      intro graph
      obtain ⟨v⟩:=graph.val.val.property.2.1
      have member:=(numericCycleProfileVertexListing profile).complete v
      rw [none] at member
      cases member)
  rw [cardinality_from_listing _ (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) residual)] at zero
  exact zero

theorem election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_empty_IS_ZERO
    (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e])
    (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile=0) :
    electionRMOriginalBarePBodyNumericCount residual profile=0 := by
  have none : (numericCycleProfileVertexListing profile).elements=[] :=
    List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans empty)
  apply cardinality_empty
  intro graph
  obtain ⟨v⟩:=election_RM_SOURCE_ENTIRE_original_P_BODY_GRAPH_DERIVES_nonempty_private_stock
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) residual allowed graph
  have member:=(numericCycleProfileVertexListing profile).complete v
  rw [none] at member
  cases member

theorem election_RM_SOURCE_ENTIRE_actual_TWELVE_BODY_weight_vanishes_on_EITHER_empty_stock
    (first last : NumericCycleProfile) (empty : numericCycleProfileWeight first=0 ∨ numericCycleProfileWeight last=0) :
    electionRMOriginalTwelveBodyProfileWeight first last=0 := by
  unfold electionRMOriginalTwelveBodyProfileWeight
  calc
    _=(electionRMOriginalTwelveSourcePairListing.elements.map (fun _=>(0 : Nat))).sum:=by
      apply congrArg List.sum
      apply List.map_congr_left
      intro pair _
      rcases empty with empty|empty
      · rw [election_RM_SOURCE_ENTIRE_original_S_numeric_count_empty_IS_ZERO _ _ empty,Nat.zero_mul]
      · rw [election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_empty_IS_ZERO _
          (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair) _ empty,Nat.mul_zero]
    _=0:=sum_map_zero_weights _

theorem election_RM_SOURCE_ENTIRE_actual_TWELVE_BODY_weight_TWO_inventory_invariant
    (a b c d : NumericCycleProfile) (first : a.multiplicity=b.multiplicity) (last : c.multiplicity=d.multiplicity) :
    electionRMOriginalTwelveBodyProfileWeight a c=electionRMOriginalTwelveBodyProfileWeight b d := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  rw [election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant _ _ _ first,
    election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_inventory_invariant _
      (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair) _ _ last]

noncomputable def electionRMOriginalTwelveBodyCycleConvolution (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>electionRMTSupportCycleBinomial profile selected*
    electionRMOriginalTwelveBodyProfileWeight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum

/-- ALL actual independent nonempty stocks regroup into the complete
cycle-binomial sum. Empty boundary summands vanish by original graph facts. -/
theorem election_RM_SOURCE_ENTIRE_ALL_actual_independent_stocks_IS_complete_cycle_BINOMIAL_BODY_convolution
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected=>
      electionRMOriginalTwelveBodyProfileWeight
        (actualPermutationNumericProfile (subtypeListing vertices selected.val.val) (electionRMTNativeSelectedPermutation permutation selected))
        (actualPermutationNumericProfile (subtypeListing vertices (fun v=>¬selected.val.val v)) (electionRMTNativeComplementPermutation permutation selected)))).sum=
      electionRMOriginalTwelveBodyCycleConvolution (actualPermutationNumericProfile vertices permutation) := by
  let weight:=fun selected : InvariantPredicate permutation=>electionRMOriginalTwelveBodyProfileWeight
    (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)
  have normalize : ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected=>
      electionRMOriginalTwelveBodyProfileWeight
        (actualPermutationNumericProfile (subtypeListing vertices selected.val.val) (electionRMTNativeSelectedPermutation permutation selected))
        (actualPermutationNumericProfile (subtypeListing vertices (fun v=>¬selected.val.val v)) (electionRMTNativeComplementPermutation permutation selected)))).sum=
      ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected=>weight (electionRMTNativeSelectedInvariantPredicate permutation selected))).sum:=rfl
  have reindex:=weighted_sum_relabel (electionRMTCyclicInvariantMSelectedListing vertices permutation)
    (electionRMTActualInvariantSplitSupportListing vertices permutation) (electionRMTActualInvariantSplitSupportLabels permutation)
    (fun selected=>weight (electionRMTNativeSelectedInvariantPredicate permutation selected)) (fun selected=>weight selected.val) (fun _=>rfl)
  have filtered:=weighted_subtype_sum (invariantPredicateListing vertices permutation)
    (fun selected=>Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v}) weight
  have boundary : ((invariantPredicateListing vertices permutation).elements.map (fun selected=>
      if Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v} then weight selected else 0)).sum=
      ((invariantPredicateListing vertices permutation).elements.map weight).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    by_cases filled : Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v}
    · exact ite_eq_left filled
    · rw [ite_eq_right filled]
      have missing:=mt (election_rmt_native_profile_ENTIRE_actual_support_nonempty_IFF_numeric_mass vertices permutation selected).mpr filled
      apply Eq.symm
      apply election_RM_SOURCE_ENTIRE_actual_TWELVE_BODY_weight_vanishes_on_EITHER_empty_stock
      omega
  exact normalize.trans (reindex.trans (filtered.trans (boundary.trans
    (election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation
      electionRMOriginalTwelveBodyProfileWeight election_RM_SOURCE_ENTIRE_actual_TWELVE_BODY_weight_TWO_inventory_invariant))))

theorem election_RM_SOURCE_ENTIRE_complete_TWELVE_BODY_convolution_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity)  :
    electionRMOriginalTwelveBodyCycleConvolution first=electionRMOriginalTwelveBodyCycleConvolution last := by
  let source := numericCycleProfileVertexListing first
  let target := numericCycleProfileVertexListing last
  let initial := numericCycleProfilePermutation first
  let final := numericCycleProfilePermutation last
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  let labels := numericCycleProfileSourceLabels source initial last inventory
  let commutes := numeric_cycle_profile_source_labels_commutes source initial last inventory
  let marks := invariantPredicateRelabelLabels labels initial final commutes
  let weight := fun selected remainder => electionRMOriginalTwelveBodyProfileWeight selected remainder
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d :=
    fun a b c d f l => election_RM_SOURCE_ENTIRE_actual_TWELVE_BODY_weight_TWO_inventory_invariant a b c d f l
  have moved := weighted_sum_relabel (invariantPredicateListing source initial) (invariantPredicateListing target final) marks
    (fun selected => weight (actualMarkedNumericProfile source initial selected) (actualUnmarkedNumericProfile source initial selected))
    (fun selected => weight (actualMarkedNumericProfile target final selected) (actualUnmarkedNumericProfile target final selected)) (by
      intro selected
      have compatible : ∀ v,selected.val v↔(marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v↔selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel source target labels initial final commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel source target labels initial final commutes selected (marks.forward selected) compatible))
  exact (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM first weight invariant).symm.trans
    (moved.trans (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM last weight invariant))


/-- ENTIRE original graph/RM count now has the exact physical fixed-pole
factor and complete cycle-binomial TWELVE actual source BODY product.
All original graphs, degrees, pole pins and independent stocks are retained. -/
theorem election_RM_SOURCE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_exact_POLE_factor_and_complete_TWELVE_BODY_cycle_convolution
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) false*
        electionRMOriginalTwelveBodyCycleConvolution (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) false) := by
  rw [election_RM_SOURCE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_FULL_actual_BODY_source_weight_SUM]
  have normalize:=congrArg List.sum (List.map_congr_left (fun frame _=>
    election_RM_SOURCE_ENTIRE_ALL_actual_independent_stocks_IS_complete_cycle_BINOMIAL_BODY_convolution
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame))
    (l:=(electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements))
  exact normalize.trans (election_rmt_pole_frames_ENTIRE_weighted_survivor_SUM_IS_exact_numeric_multiplicity vertices permutation false
    electionRMOriginalTwelveBodyCycleConvolution election_RM_SOURCE_ENTIRE_complete_TWELVE_BODY_convolution_inventory_invariant)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original TRUE bare P scalar dictionaries retain the literal
source alphabet and uniqueness at every cutoff. -/
theorem election_RM_SOURCE_ENTIRE_actual_BARE_P_dictionaries_unique_ordered
    (bound : Nat) (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    electionRationalCycleUnique (electionRMOriginalBarePSource residual bound) ∧
      ElectionRationalCycleOrdered (electionRMOriginalBarePSource residual bound) := by
  cases residual with
  | rap | rbp=>exact ⟨election_rational_cycle_ENTIRE_mul_unique bound _ _,election_rational_cycle_ENTIRE_mul_ordered bound _ _⟩
  | c=>
    have all:=election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨10,by simp⟩ false bound
    exact ⟨all.1,all.2.1⟩
  | d=>
    have all:=election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨12,by simp⟩ false bound
    exact ⟨all.1,all.2.1⟩
  | e=>
    have all:=election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨14,by simp⟩ false bound
    exact ⟨all.1,all.2.1⟩
  | ras0 | ras1 | ra1 | rbs0 | rbs1 | rb1=>simp at allowed

noncomputable def electionRMOriginalBareSSource (residual : ElectionOriginalElevenResidual) (bound : Nat) : ElectionRationalCycleTable :=
  electionNetworkOriginalRootedBodySpecificationDictionary (.series residual) bound

noncomputable def electionRMOriginalBareSPSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
    electionRationalCycleMul bound (electionRMOriginalBareSSource pair.val.fst bound) (electionRMOriginalBarePSource pair.val.snd bound)))

/-- This complete dictionary is EXACTLY the literal source twelve-term SP,
with actual S and true primitive P ports, in the original source order. -/
theorem election_RM_SOURCE_ENTIRE_BARE_SP_dictionary_IS_literal_original_TWELVE_products
    (bound : Nat) : electionRMOriginalBareSPSource bound=
      electionAVBlockLiteralSP (electionRMTRingBodySourceTableOps bound)
        (fun residual=>electionRMOriginalBareSSource residual bound) (fun residual=>electionRMOriginalBarePSource residual bound) := by
  change electionRationalCycleAdd bound (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
    electionRationalCycleMul bound (electionRMOriginalBareSSource pair.val.fst bound) (electionRMOriginalBarePSource pair.val.snd bound)))=
    electionRationalCycleAdd bound (((.ras0,.d)::electionAVBlockLiteralIncidenceTail).map (fun pair=>
      electionRationalCycleMul bound (electionRMOriginalBareSSource pair.fst bound) (electionRMOriginalBarePSource pair.snd bound)))
  have law:=congrArg (fun word : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual)=>
    electionRationalCycleAdd bound (word.map (fun pair=>electionRationalCycleMul bound
      (electionRMOriginalBareSSource pair.fst bound) (electionRMOriginalBarePSource pair.snd bound))))
    election_RM_TWELVE_ENTIRE_actual_source_PAIR_listing_IS_literal_original_order
  simpa only [List.map_map,Function.comp_def] using law

theorem election_RM_SOURCE_ENTIRE_actual_BARE_SP_dictionary_unique_ordered (bound : Nat) :
    electionRationalCycleUnique (electionRMOriginalBareSPSource bound) ∧ ElectionRationalCycleOrdered (electionRMOriginalBareSPSource bound) := by
  refine ⟨election_rational_cycle_ENTIRE_add_unique bound _,election_rational_cycle_ENTIRE_add_ordered bound _ ?_⟩
  intro table member
  obtain ⟨pair,_,same⟩:=List.mem_map.mp member
  subst table
  exact election_rational_cycle_ENTIRE_mul_ordered bound _ _

/-- FULL physical cycle-binomial multiplicities are absorbed by the
complete centralizers in EVERY one of the twelve genuine graph products. -/
theorem election_RM_SOURCE_ENTIRE_complete_TWELVE_BODY_cycle_convolution_FULL_normalized_CAUCHY
    (profile : NumericCycleProfile) :
    mkRat (electionRMOriginalTwelveBodyCycleConvolution profile : Int) (numericCycleCentralizerFactor profile)=
      (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
        ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
          mkRat (electionOriginalNumericSResidualSourceEvaluator pair.val.fst (numericCycleSelectedProfile profile selected) : Int)
            (numericCycleCentralizerFactor (numericCycleSelectedProfile profile selected))*
          mkRat (electionRMOriginalBarePBodyNumericCount pair.val.snd (numericCycleRemainderProfile profile selected) : Int)
            (numericCycleCentralizerFactor (numericCycleRemainderProfile profile selected)))).sum)).sum := by
  unfold electionRMOriginalTwelveBodyCycleConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  have expand : ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
      mkRat ((electionRMTSupportCycleBinomial profile selected*electionRMOriginalTwelveBodyProfileWeight
        (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected) : Nat) : Int)
        (numericCycleCentralizerFactor profile))).sum=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
        (electionRMOriginalTwelveSourcePairListing.elements.map (fun pair=>
          mkRat (electionOriginalNumericSResidualSourceEvaluator pair.val.fst (numericCycleSelectedProfile profile selected) : Int)
            (numericCycleCentralizerFactor (numericCycleSelectedProfile profile selected))*
          mkRat (electionRMOriginalBarePBodyNumericCount pair.val.snd (numericCycleRemainderProfile profile selected) : Int)
            (numericCycleCentralizerFactor (numericCycleRemainderProfile profile selected)))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    unfold electionRMOriginalTwelveBodyProfileWeight
    rw [←sum_map_mul_left_nat,←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro pair _
    have cell:=election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
      (electionOriginalNumericSResidualSourceEvaluator pair.val.fst (numericCycleSelectedProfile profile selected) : Int)
      (electionRMOriginalBarePBodyNumericCount pair.val.snd (numericCycleRemainderProfile profile selected) : Int)
    rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
    simpa only [electionRMTSupportCycleBinomial,Int.natCast_mul,Int.mul_assoc] using cell
  exact expand.trans (election_sparse_rational_ENTIRE_sum_exchange _ _ _)

/-- ENTIRE original S/P source BODY convolution equals the actual
literal twelve-product getter at EVERY profile and containing global N. -/
theorem election_RM_SOURCE_ENTIRE_literal_BARE_SP_getter_IS_complete_original_TWELVE_BODY_cycle_count_ALL_N
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRMOriginalBareSPSource bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMOriginalTwelveBodyCycleConvolution profile : Int) (numericCycleCentralizerFactor profile) := by
  unfold electionRMOriginalBareSPSource
  rw [election_rational_cycle_ENTIRE_add_get bound _ (by
    intro table member
    obtain ⟨pair,_,same⟩:=List.mem_map.mp member
    subst table
    exact election_rational_cycle_ENTIRE_mul_unique bound _ _),unrestricted_profile_word_weight,ite_eq_left within,List.map_map]
  rw [election_RM_SOURCE_ENTIRE_complete_TWELVE_BODY_cycle_convolution_FULL_normalized_CAUCHY]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  have pp:=election_RM_SOURCE_ENTIRE_actual_BARE_P_dictionaries_unique_ordered bound pair.val.snd
    (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair)
  change electionRationalCycleGet (electionRationalCycleMul bound
    (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator pair.val.fst))
    (electionRMOriginalBarePSource pair.val.snd bound)) (unrestrictedCycleProfileWord profile)=_
  rw [election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound _ _
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _) pp.2
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) pp.1 profile within]
  let coefficient:=fun selected : NumericCycleSelectionVector profile=>
    mkRat (electionOriginalNumericSResidualSourceEvaluator pair.val.fst (numericCycleSelectedProfile profile selected) : Int)
      (numericCycleCentralizerFactor (numericCycleSelectedProfile profile selected))*
    mkRat (electionRMOriginalBarePBodyNumericCount pair.val.snd (numericCycleRemainderProfile profile selected) : Int)
      (numericCycleCentralizerFactor (numericCycleRemainderProfile profile selected))
  have terms : ((numericCycleVectorArithmeticListing profile).elements.map (fun selected=>
      electionRationalCycleGet (electionRMOriginalBareSSource pair.val.fst bound) (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*
      electionRationalCycleGet (electionRMOriginalBarePSource pair.val.snd bound) (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))).sum=
      ((numericCycleVectorArithmeticListing profile).elements.map coefficient).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have smaller:=Nat.le_trans (numeric_selected_profile_weight_le profile selected) within
    have source:=election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound
      (electionOriginalNumericSResidualSourceEvaluator pair.val.fst)
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant pair.val.fst)
      (numericCycleSelectedProfile profile selected)
    rw [ite_eq_left smaller] at source
    change electionRationalCycleGet (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator pair.val.fst)) _*_=coefficient selected
    rw [source,election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N _
      (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair) _ _
      (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) within)]
  exact terms.trans (weighted_sum_relabel_rational (numericCycleVectorArithmeticListing profile) (numericCycleSelectionVectorListing profile)
    (LabelIso.identity _) coefficient coefficient (fun _=>rfl))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal ordinary bare BRM coefficient: exact two fixed physical
pole labels, the original twelve S/P products, and source normalization TWO. -/
noncomputable def electionRMOriginalBareBRMSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleScale bound (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 1 2)
    (electionRMOriginalBareSPSource bound)) (mkRat 1 2)

/-- Whole original graph/RM incidence, EVERY physical stock/action and
containing global N, is counted by the exact bare literal BRM coefficient.
The pole-factor, complete centralizers and division by TWO are derived. -/
theorem election_RM_SOURCE_ENTIRE_literal_BARE_BRM_getter_IS_FULL_original_GLOBAL_GRAPH_RM_count_ALL_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRMOriginalBareBRMSource bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let profile:=actualPermutationNumericProfile vertices permutation
  have bounded : numericCycleProfileWeight profile≤bound:=by rw [actual_permutation_numeric_profile_weight];exact within
  have stocks:=election_RM_SOURCE_ENTIRE_original_GLOBAL_GRAPH_RM_TWICE_IS_exact_POLE_factor_and_complete_TWELVE_BODY_cycle_convolution vertices permutation
  have sp:=election_RM_SOURCE_ENTIRE_actual_BARE_SP_dictionary_unique_ordered bound
  unfold electionRMOriginalBareBRMSource
  rw [election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    unrestricted_profile_word_weight,ite_eq_left bounded,
    election_ring_boundary_X_ENTIRE_actual_SOURCE_monomial_CAUCHY_getter_IS_exact_boundary_PRIVATE_coefficient
      bound profile 1 2 (by decide) _ sp.2 sp.1 bounded]
  by_cases enough : 2≤profile.multiplicity 1
  · rw [ite_eq_left enough]
    have mass:=election_ring_boundary_X_ENTIRE_full_original_mass_IS_boundary_PLUS_actual_private_mass profile 1 2 (by decide) enough
    have smaller : numericCycleProfileWeight (electionRMTRingBoundaryCycleRemainderProfile profile 1 2)≤bound:=by omega
    rw [election_RM_SOURCE_ENTIRE_literal_BARE_SP_getter_IS_complete_original_TWELVE_BODY_cycle_count_ALL_N bound _ smaller]
    have normalize:=election_ring_boundary_X_ENTIRE_complete_boundary_PRIVATE_rational_normalization_cancels_exactly profile 1 2 (by decide) enough
      (electionRMOriginalTwelveBodyCycleConvolution (electionRMTRingBoundaryCycleRemainderProfile profile 1 2) : Int)
    have factor : electionSPFallingPhysicalChoices (profile.multiplicity 1) 2*1^2=electionRMTPoleFrameMultiplicity profile false:=by
      simp only [electionSPFallingPhysicalChoices,Nat.mul_one,Nat.one_pow,electionRMTPoleFrameMultiplicity,Bool.false_eq_true,ite_false]
    rw [factor,←Int.natCast_mul] at normalize
    change mkRat ((electionRMTPoleFrameMultiplicity profile false*
      electionRMOriginalTwelveBodyCycleConvolution (electionRMTPoleRemovalProfile profile false) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=_ at normalize
    rw [←stocks] at normalize
    rw [←normalize,Int.natCast_mul,Rat.mkRat_mul_mkRat,Int.one_mul]
    exact Rat.mkRat_mul_left (by decide : (2 : Nat)≠0)
  · rw [ite_eq_right enough,Rat.mul_zero]
    have factor : electionRMTPoleFrameMultiplicity profile false=0:=by
      unfold electionRMTPoleFrameMultiplicity
      simp only [Bool.false_eq_true,ite_false]
      have small : profile.multiplicity 1≤1:=by omega
      by_cases zero : profile.multiplicity 1=0
      · rw [zero,Nat.zero_mul]
      · have one : profile.multiplicity 1=1:=by omega
        rw [one]
    change 2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      electionRMTPoleFrameMultiplicity profile false*electionRMOriginalTwelveBodyCycleConvolution (electionRMTPoleRemovalProfile profile false) at stocks
    rw [factor,Nat.zero_mul] at stocks
    have empty : finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=0:=by omega
    simp only [empty,Int.natCast_zero,Rat.zero_mkRat]

/-- EXACT native integer extraction counts the original full graph/RM
stock on EVERY global N, including genuine overflow ZERO. -/
theorem election_RM_SOURCE_ENTIRE_literal_BARE_BRM_native_INTEGER_IS_FULL_original_GLOBAL_GRAPH_RM_count_EVERY_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat) :
    (electionRationalCycleGet (electionRMOriginalBareBRMSource bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ else 0 := by
  by_cases within : vertices.elements.length≤bound
  · rw [ite_eq_left within,election_RM_SOURCE_ENTIRE_literal_BARE_BRM_getter_IS_FULL_original_GLOBAL_GRAPH_RM_count_ALL_N vertices permutation bound within,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within]
    unfold electionRMOriginalBareBRMSource
    rw [election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
      unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight,ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Multiplying the two literal unit pole monomials before the full
SP dictionary is equivalent at ALL WORD observations to their exact
physical two-pole monomial, including every small-cutoff boundary. -/
theorem election_RM_SOURCE_ENTIRE_literal_TWO_unit_pole_product_ALL_WORD_observations
    (bound : Nat) (table : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 1 1) (electionRMTRingRawBoundaryMonomial 1 1)) table) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 1 2) table) observe := by
  exact (election_rational_cycle_ENTIRE_mul_assoc_observation bound
    (electionRMTRingRawBoundaryMonomial 1 1) (electionRMTRingRawBoundaryMonomial 1 1) table observe).trans
      (election_ring_raw_transfer_ENTIRE_actual_monomial_CAUCHY_prefixes_merge_ALL_WORDS bound 1 1 1 table observe)

/-- ENTIRE literal source term BRM=(XD*XD*SP)/2, on its original bare
physical body inputs. The exact parent source order/operations are used. -/
theorem election_RM_SOURCE_ENTIRE_literal_original_BARE_BLOCK_TERM_BRM_getter_IS_FULL_original_GRAPH_RM_count_ALL_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (x2 exchange mC mD ring : ElectionRationalCycleTable) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet
      (electionAVBlockLiteralTerms (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawBoundaryMonomial 1 1) x2 exchange mC mD
        (fun residual=>electionRMOriginalBareSSource residual bound)
        (fun residual=>electionRMOriginalBarePSource residual bound) ring).incidence
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  change electionRationalCycleGet (electionRationalCycleScale bound (electionRationalCycleMul bound
    (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 1 1) (electionRMTRingRawBoundaryMonomial 1 1))
    (electionAVBlockLiteralSP (electionRMTRingBodySourceTableOps bound)
      (fun residual=>electionRMOriginalBareSSource residual bound) (fun residual=>electionRMOriginalBarePSource residual bound))) (mkRat 1 2)) _=_
  rw [←election_RM_SOURCE_ENTIRE_BARE_SP_dictionary_IS_literal_original_TWELVE_products]
  have words:=election_RM_SOURCE_ENTIRE_literal_TWO_unit_pole_product_ALL_WORD_observations bound (electionRMOriginalBareSPSource bound)
  rw [election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _)]
  have other:=election_RM_SOURCE_ENTIRE_literal_BARE_BRM_getter_IS_FULL_original_GLOBAL_GRAPH_RM_count_ALL_N vertices permutation bound within
  unfold electionRMOriginalBareBRMSource at other
  rw [election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _)] at other
  have same:=words (fun word=>if word=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _)] at same
  rw [same]
  exact other

/-- The ACTUAL literal block-term incidence output counts every
original bare graph/RM stock after full native integer extraction,
for EVERY global cutoff. Other block terms are arbitrary and retained. -/
theorem election_RM_SOURCE_ENTIRE_literal_original_BARE_BLOCK_TERM_BRM_native_INTEGER_FULL_original_GRAPH_RM_EVERY_N
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (x2 exchange mC mD ring : ElectionRationalCycleTable) :
    (electionRationalCycleGet
      (electionAVBlockLiteralTerms (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingRawBoundaryMonomial 1 1) x2 exchange mC mD
        (fun residual=>electionRMOriginalBareSSource residual bound)
        (fun residual=>electionRMOriginalBarePSource residual bound) ring).incidence
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ else 0 := by
  by_cases within : vertices.elements.length≤bound
  · rw [ite_eq_left within,
      election_RM_SOURCE_ENTIRE_literal_original_BARE_BLOCK_TERM_BRM_getter_IS_FULL_original_GRAPH_RM_count_ALL_N vertices permutation bound x2 exchange mC mD ring within,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within]
    change (electionRationalCycleGet (electionRationalCycleScale bound _ (mkRat 1 2)) _*_).floor.toNat=0
    dsimp only [electionRMTRingBodySourceTableOps]
    rw [election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
      unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight,ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Entire original WHOLE graph/support-block and actual FIXED RM incidence
are retained by independent physical graft allocation and extraction. -/
abbrev ElectionRMTRootedOriginalFixedBlockRM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :=
  ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph))


abbrev ElectionRMTRootedOriginalFixedMarkedGraphRM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionRMTRootedOriginalFixedBlockRM vertices permutation)


abbrev ElectionRMTRootedIndependentFixedBlockRM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :=
  ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source))


abbrev ElectionRMTRootedIndependentFixedMarkedRMSource {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionRMTRootedIndependentFixedBlockRM vertices permutation)


noncomputable def electionRMTRootedGraftFixedBlockRMLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    LabelIso (ElectionRMTRootedIndependentFixedBlockRM vertices permutation source)
      (ElectionRMTRootedOriginalFixedBlockRM vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source)) :=
  fiberEqualityLabels (fun graph=>ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ graph))
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source)


noncomputable def electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionRMTRootedIndependentFixedMarkedRMSource vertices permutation)
      (ElectionRMTRootedOriginalFixedMarkedGraphRM vertices permutation) :=
  (sigmaFiberwiseLabels (ElectionRMTRootedIndependentFixedBlockRM vertices permutation)
    (fun source=>ElectionRMTRootedOriginalFixedBlockRM vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source))
    (electionRMTRootedGraftFixedBlockRMLabels vertices permutation)).trans
      (dependentSigmaReindexLabels (electionBlockTreeWholeOriginalFixedMarkedSourceLabels vertices permutation)
        (ElectionRMTRootedOriginalFixedBlockRM vertices permutation))


abbrev ElectionRMTRootedFixedFrameGraftRM {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  Sigma (fun graft : {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data}=>
    ElectionRMTRootedIndependentFixedBlockRM vertices permutation ⟨frame,graft⟩)


noncomputable def electionRMTRootedFixedFrameGraftRMBaseChildLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionRMTRootedFixedFrameGraftRM vertices permutation frame)
      ((ElectionRMTOriginalGlobalFixedRM (electionBlockTreeFixedBasePermutation permutation frame))×(ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (dependentSigmaReindexLabels (electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation frame)
    (fun pair=>ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      (electionRMTRootedGraphRChildPairLabels (C:=ElectionBlockTreeFixedWholeChildSection vertices permutation frame)
        (fun graph : ElectionRMTOriginalPhysicalFixedGraph (electionBlockTreeFixedBasePermutation permutation frame)=>
          ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ graph)))


noncomputable def electionRMTRootedFixedFrameGraftRMListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    FiniteListing (ElectionRMTRootedFixedFrameGraftRM vertices permutation frame) :=
  sigmaListing (electionBlockTreeFixedGraftListing vertices permutation frame) (fun graft=>
    electionRMTActualGraphOnlyFixedRMListing (subtypeListing vertices frame.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation ⟨frame,graft⟩)))


noncomputable def electionRMTRootedOriginalFixedMarkedGraphRMListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionRMTRootedOriginalFixedMarkedGraphRM vertices permutation) :=
  sigmaListing (electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation) (fun graph=>
    electionRMTActualGraphOnlyFixedRMListing (subtypeListing vertices graph.val.snd.val)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph)))


noncomputable def electionRMTRootedIndependentFixedMarkedRMSourceListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionRMTRootedIndependentFixedMarkedRMSource vertices permutation) :=
  sigmaListing (electionBlockTreeIndependentFixedPhysicalSourceListing vertices permutation) (fun source=>
    electionRMTActualGraphOnlyFixedRMListing (subtypeListing vertices source.fst.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source)))


noncomputable def electionRMTRootedIndependentFixedMarkedRMFrameLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionRMTRootedIndependentFixedMarkedRMSource vertices permutation)
      (Sigma (ElectionRMTRootedFixedFrameGraftRM vertices permutation)) where
  forward data:=⟨data.fst.fst,⟨data.fst.snd,data.snd⟩⟩
  backward data:=⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
  left_inverse:=fun ⟨⟨_,_⟩,_⟩=>rfl
  right_inverse:=fun ⟨_,⟨_,_⟩⟩=>rfl


theorem election_RM_rooted_graft_ENTIRE_EACH_independent_frame_RM_count_IS_original_GLOBAL_RM_times_ALL_actual_child_returns
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨electionRMTRootedFixedFrameGraftRMListing vertices permutation frame⟩=
      electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
          finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let base:=electionRMTOriginalGlobalFixedRMListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation frame
  let labels:=electionRMTRootedFixedFrameGraftRMBaseChildLabels vertices permutation frame
  have count:=cardinality_bijection ⟨electionRMTRootedFixedFrameGraftRMListing vertices permutation frame⟩ ⟨productListing base children⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans ((cardinality_product ⟨base⟩ ⟨children⟩ ⟨productListing base children⟩).trans (by
    rw [election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count,
      election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]))


theorem election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_RM_count_IS_complete_physical_frame_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let original:=electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation
  let sources:=electionRMTRootedIndependentFixedMarkedRMSourceListing vertices permutation
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let stocks:=electionRMTRootedFixedFrameGraftRMListing vertices permutation
  let graphLabels:=electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation
  let frameLabels:=electionRMTRootedIndependentFixedMarkedRMFrameLabels vertices permutation
  have originalCount:=cardinality_bijection ⟨sources⟩ ⟨original⟩
    graphLabels.forward graphLabels.backward graphLabels.left_inverse graphLabels.right_inverse
  have frameCount:=cardinality_bijection ⟨sources⟩ ⟨sigmaListing frames stocks⟩
    frameLabels.forward frameLabels.backward frameLabels.left_inverse frameLabels.right_inverse
  refine originalCount.symm.trans (frameCount.trans ((cardinality_sigma frames (fun frame=>⟨stocks frame⟩) ⟨sigmaListing frames stocks⟩).trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_RM_rooted_graft_ENTIRE_EACH_independent_frame_RM_count_IS_original_GLOBAL_RM_times_ALL_actual_child_returns vertices permutation frame

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH original whole/independent protected physical graft maps retain
the entire actual RM incidence, protected labels, and complete children. -/
abbrev ElectionRMTRootedOriginalProtectedGraphRM {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionRMTRootedOriginalFixedMarkedGraphRM (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation data.fst}


abbrev ElectionRMTRootedIndependentProtectedGraphRMSource {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionRMTRootedIndependentFixedMarkedRMSource (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkProtectedFrameDomain data.fst.fst.physical}


noncomputable def electionRMTRootedIndependentProtectedGraphRMCompile {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation) :
    ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation :=
  ⟨⟨electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst,
    (electionRMTRootedGraftFixedBlockRMLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst).forward source.val.snd⟩,by
    change ElectionNetworkProtectedFrameDomain
      (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
        (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst)).fst.physical
    exact Eq.mpr (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
      ElectionNetworkProtectedFrameDomain value.fst.physical)
      ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.val.fst)) source.property⟩


noncomputable def electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation)
      (ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation) :=
  markedSubtypeLabels (electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels (sumListing guards vertices)
    (electionNetworkProtectedAction permutation))
    (fun source=>ElectionNetworkProtectedFrameDomain source.fst.fst.physical)
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst) (by
      intro source
      change ElectionNetworkProtectedFrameDomain
        (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
          (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.fst)).fst.physical↔
        ElectionNetworkProtectedFrameDomain source.fst.fst.physical
      exact Iff.of_eq (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
        ElectionNetworkProtectedFrameDomain value.fst.physical)
        ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.fst)))


theorem election_RM_rooted_HOLE_ENTIRE_forward_map_IS_actual_independent_physical_GRAPH_RM_compile
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation) :
    (electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).forward source=
      electionRMTRootedIndependentProtectedGraphRMCompile guards vertices permutation source := rfl


theorem election_RM_rooted_HOLE_ENTIRE_original_GRAPH_RM_extract_independent_compile_IS_same_WHOLE_graph_and_RM
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation) :
    electionRMTRootedIndependentProtectedGraphRMCompile guards vertices permutation
      ((electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).backward graph)=graph :=
  (electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).right_inverse graph


theorem election_RM_rooted_HOLE_ENTIRE_independent_physical_GRAPH_RM_compile_extract_IS_same_ALL_source_data
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation) :
    (electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).backward
      (electionRMTRootedIndependentProtectedGraphRMCompile guards vertices permutation source)=source :=
  (electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).left_inverse source


theorem election_RM_rooted_HOLE_ENTIRE_original_domain_IS_actual_BLOCK_membership_and_NO_ordinary_guard_owner
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalFixedMarkedGraphRM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)) :
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst ↔
      (∀ p,graph.fst.val.snd.val (Sum.inl p)) ∧ ∀ u p,
        (electionOriginalBlockOwner graph.fst.val.fst.property.2.1 graph.fst.val.snd.property.1 (Sum.inr u)).val≠Sum.inl p :=
  election_network_reverse_ENTIRE_intrinsic_GRAPH_domain_IS_literal_original_BLOCK_and_BOUNDARY_owner guards vertices permutation graph.fst


noncomputable def electionRMTRootedProtectedGraftActualRMBodyLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    LabelIso (ElectionRMTRootedIndependentFixedBlockRM (sumListing guards vertices) (electionNetworkProtectedAction permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
      (ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _
        (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data))) :=
  (electionRMTActualFixedRMConjugacyLabels (electionRMTRootedProtectedGraftBaseBodyGraphIso guards vertices permutation frame data)
    (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
      (electionNetworkProtectedAction permutation) ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩))).trans
    (fiberEqualityLabels (fun action=>ElectionRMTActualFixedRM action)
      (election_ring_rooted_HOLE_ENTIRE_protected_BASE_BODY_graph_conjugacy_IS_same_actual_return_action guards vertices permutation frame data))


noncomputable def electionRMTRootedProtectedFixedFrameRMBodyChildLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionRMTRootedFixedFrameGraftRM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      (electionNetworkProtectedFixedFrame permutation frame))
      (ElectionRMTOriginalGlobalFixedRM (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame) :=
  (sigmaFiberwiseLabels
    (fun data=>ElectionRMTRootedIndependentFixedBlockRM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
    (fun data=>ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _
      ((electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame).forward data).fst))
    (electionRMTRootedProtectedGraftActualRMBodyLabels guards vertices permutation frame)).trans
    ((dependentSigmaReindexLabels (electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame)
      (fun pair=>ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      (electionRMTRootedGraphRChildPairLabels (C:=ElectionBlockTreeFixedWholeChildSection vertices permutation frame)
        (fun graph : ElectionRMTOriginalPhysicalFixedGraph
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))=>
          ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso _ graph))))


def electionRMTRootedProtectedRMSourceFixedFrameLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation)
      (Sigma (fun frame : {frame : ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation) //
        ElectionNetworkProtectedFrameDomain frame.physical}=>
        ElectionRMTRootedFixedFrameGraftRM (sumListing guards vertices) (electionNetworkProtectedAction permutation) frame.val)) where
  forward source:=⟨⟨source.val.fst.fst,source.property⟩,⟨source.val.fst.snd,source.val.snd⟩⟩
  backward data:=⟨⟨⟨data.fst.val,data.snd.fst⟩,data.snd.snd⟩,data.fst.property⟩
  left_inverse source:=by rcases source with ⟨⟨⟨_,_⟩,_⟩,_⟩;rfl
  right_inverse data:=by rcases data with ⟨⟨_,_⟩,⟨_,_⟩⟩;rfl


noncomputable def electionRMTRootedProtectedRMSourceOrdinaryBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedRM
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionRMTRootedProtectedRMSourceFixedFrameLabels guards vertices permutation).trans
    (((dependentSigmaReindexLabels (electionNetworkIntrinsicProtectedFrameLabels (P:=P) permutation).symm
      (fun frame=>ElectionRMTRootedFixedFrameGraftRM (sumListing guards vertices)
        (electionNetworkProtectedAction (P:=P) permutation) frame.val)).symm).trans
      (fiberwiseLabelIso (electionRMTRootedProtectedFixedFrameRMBodyChildLabels guards vertices permutation)))


noncomputable def electionRMTRootedOriginalProtectedGraphRMBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedRM
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionRMTRootedProtectedWholeOriginalGraphRMSourceLabels guards vertices permutation).symm.trans
    (electionRMTRootedProtectedRMSourceOrdinaryBodyChildLabels guards vertices permutation)


noncomputable def electionRMTRootedOriginalProtectedGraphRMListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation) :=
  subtypeListing (electionRMTRootedOriginalFixedMarkedGraphRMListing (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation))
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst)


noncomputable def electionRMTRootedProtectedRMBodyChildPopulationListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
      ElectionRMTOriginalGlobalFixedRM (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  sigmaListing (electionBlockTreeFixedPhysicalFrameListing vertices permutation) (fun frame=>
    productListing (electionRMTOriginalGlobalFixedRMListing (sumListing guards (subtypeListing vertices frame.physical.base))
      (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))
      (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame))


theorem election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_RM_count_IS_FULL_independent_physical_frame_SUM
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing guards vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile
          (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let labels:=electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation
  have count:=cardinality_bijection ⟨electionRMTRootedOriginalProtectedGraphRMListing guards vertices permutation⟩
    ⟨electionRMTRootedProtectedRMBodyChildPopulationListing guards vertices permutation⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases:=fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>electionRMTOriginalGlobalFixedRMListing
    (sumListing guards (subtypeListing vertices frame.physical.base))
    (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation
  have grouped:=cardinality_sigma frames (fun frame=>⟨productListing (bases frame) (children frame)⟩)
    ⟨electionRMTRootedProtectedRMBodyChildPopulationListing guards vertices permutation⟩
  refine count.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  refine (cardinality_product ⟨bases frame⟩ ⟨children frame⟩ ⟨productListing (bases frame) (children frame)⟩).trans ?_
  rw [election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count,
    election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The full independent whole graph/actual RM allocation count is
regrouped over every original physical owner and complete child return. -/
noncomputable def electionRMTRootedMarkedRMSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionRMTRootedMarkedRMPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionRMTRootedMarkedRMNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericGlobalOriginalRMCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩=
      electionRMTRootedMarkedRMPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_RM_count_IS_complete_physical_frame_SUM vertices permutation).trans
    (moved.trans grouped)

theorem election_RM_rooted_graft_ENTIRE_ALL_actual_RM_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRMTRootedMarkedRMPrivateHistogramSourceCount vertices permutation=
      electionRMTRootedMarkedRMNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTNumericGlobalOriginalRMCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTNumericGlobalOriginalRMCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionRMTRootedMarkedRMPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionRMTRootedMarkedRMSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionRMTRootedMarkedRMNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩=
      electionRMTRootedMarkedRMNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_RM_rooted_graft_ENTIRE_ALL_actual_RM_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

noncomputable def electionRMTRootedMarkedRMBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRMTNumericGlobalOriginalRMCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionRMTRootedMarkedRMNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_RM_rooted_graft_ENTIRE_RM_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericGlobalOriginalRMCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTNumericGlobalOriginalRMCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionRMTRootedMarkedRMBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_RM_rooted_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionRMTRootedMarkedRMNormalizedSourceConvolution profile := by
  unfold electionRMTRootedMarkedRMNumericSourceCount electionRMTRootedMarkedRMNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_RM_rooted_graft_ENTIRE_RM_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_RM_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_RM_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_RM_rooted_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_RM_rooted_graft_ENTIRE_original_RM_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRootedMarkedRMBaseCycleCoefficient first=electionRMTRootedMarkedRMBaseCycleCoefficient second := by
  unfold electionRMTRootedMarkedRMBaseCycleCoefficient
  rw [election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionRMTRootedMarkedRMBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionRMTRootedMarkedRMBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_RM_rooted_graft_ENTIRE_original_RM_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionRMTRootedMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionRMTRootedMarkedRMBaseCycleCoefficient profile := by
  unfold electionRMTRootedMarkedRMBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_RM_rooted_graft_ENTIRE_original_RM_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionRMTRootedMarkedRMBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionRMTRootedMarkedRMBaseWordCoefficient word)))

theorem election_RM_rooted_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedMarkedRMBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionRMTRootedMarkedRMBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionRMTRootedMarkedRMBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionRMTRootedMarkedRMBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_RM_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_RM_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionRMTRootedMarkedRMBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionRMTRootedMarkedRMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_RM_rooted_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionRMTRootedMarkedRMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_RM_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_RM_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_RM_rooted_graft_ENTIRE_original_RM_BLOCK_word_coefficient]
  rfl




theorem election_RM_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedMarkedRMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_RM_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_RM_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_RM_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedMarkedRMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩ := by
  rw [election_RM_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_RM_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every true primitive P source port has its actual positive cycle
alphabet; this follows from the literal source operators. -/
theorem election_RM_rooted_ENTIRE_actual_BARE_P_SOURCE_positive_keys
    (bound : Nat) (residual : ElectionOriginalElevenResidual) (allowed : residual∈[.rap,.rbp,.c,.d,.e]) :
    ElectionRationalCyclePositiveKeys (electionRMOriginalBarePSource residual bound) := by
  cases residual with
  | rap=>exact (election_network_PA_compose_ENTIRE_BOTH_literal_BARE_SOURCE_dictionary_PROPERTIES false bound).2.2.1
  | rbp=>
    have bPositive : ElectionRationalCyclePositiveKeys (electionOriginalB0ScalarSourceIndex false bound) := by
      apply election_rational_cycle_ENTIRE_add_positive_keys
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      all_goals exact election_rmt_sparse_ENTIRE_native_component_positive_keys bound _
    have mcPositive : ElectionRationalCyclePositiveKeys (electionOriginalMCScalarSourceIndex bound) :=
      election_rational_cycle_ENTIRE_mset_positive_keys bound _ (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
    apply election_rational_cycle_ENTIRE_mul_positive_keys bound _ _ bPositive
    apply election_rational_cycle_ENTIRE_add_positive_keys
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact election_rational_cycle_ENTIRE_scale_positive_keys bound _ mcPositive 2
    · exact election_rational_cycle_ENTIRE_scale_positive_keys bound _ election_rational_cycle_ENTIRE_one_positive_keys (-1)
  | c=>exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨10,by simp⟩ false bound).2.2.1
  | d=>exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨12,by simp⟩ false bound).2.2.1
  | e=>exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded ⟨14,by simp⟩ false bound).2.2.1
  | ras0 | ras1 | ra1 | rbs0 | rbs1 | rb1=>simp at allowed

/-- Full literal bare BRM source support, including zero cleanup/cutoff,
is derived without a supplied source alphabet or graph model. -/
theorem election_RM_rooted_ENTIRE_actual_BARE_BRM_SOURCE_dictionary_PROPERTIES (bound : Nat) :
    electionRationalCycleUnique (electionRMOriginalBareBRMSource bound) ∧
      ElectionRationalCycleOrdered (electionRMOriginalBareBRMSource bound) ∧
      ElectionRationalCyclePositiveKeys (electionRMOriginalBareBRMSource bound) ∧
      ElectionRationalCycleBounded bound (electionRMOriginalBareBRMSource bound) := by
  have spPositive : ElectionRationalCyclePositiveKeys (electionRMOriginalBareSPSource bound) := by
    apply election_rational_cycle_ENTIRE_add_positive_keys
    intro table member
    obtain ⟨pair,_,same⟩:=List.mem_map.mp member
    subst table
    exact election_rational_cycle_ENTIRE_mul_positive_keys bound _ _
      (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
      (election_RM_rooted_ENTIRE_actual_BARE_P_SOURCE_positive_keys bound pair.val.snd
        (election_RM_SOURCE_ENTIRE_each_actual_TWELVE_pair_has_genuine_P_class pair))
  have polePositive : ElectionRationalCyclePositiveKeys (electionRMTRingRawBoundaryMonomial 1 2) := by
    intro entry member length inside
    have same:=List.mem_singleton.mp member
    subst entry
    simp only [List.replicate_succ,List.replicate_zero,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl
    all_goals decide
  exact ⟨election_rational_cycle_ENTIRE_scale_unique bound _ _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_scale_ordered bound _ (election_rational_cycle_ENTIRE_mul_ordered bound _ _) _,
    election_rational_cycle_ENTIRE_scale_positive_keys bound _
      (election_rational_cycle_ENTIRE_mul_positive_keys bound _ _ polePositive spPositive) _,
    election_rational_cycle_ENTIRE_clean_bounded bound _⟩

theorem election_RM_rooted_ENTIRE_literal_BARE_BRM_getter_IS_original_numeric_BODY_counter_ALL_profiles_N
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRMOriginalBareBRMSource bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTNumericGlobalOriginalRMCount profile : Int) (numericCycleCentralizerFactor profile) := by
  have physical:=election_RM_SOURCE_ENTIRE_literal_BARE_BRM_getter_IS_FULL_original_GLOBAL_GRAPH_RM_count_ALL_N
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) bound
    (by rw [numeric_cycle_profile_vertex_weight];exact within)
  have same:=numeric_cycle_profile_permutation_inventory profile
  rw [election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count,
    ggf_profile_word_inventory_equal _ _ same,numeric_centralizer_factor_profile_invariant _ _ same,
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant _ _ same] at physical
  exact physical

/-- The original BODY/RM dictionary equals the LITERAL bare BRM source
at ALL WORD observations, not just realized finite input profiles. -/
theorem election_RM_rooted_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_SOURCE_ALL_WORD_observations
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRootedMarkedRMBaseSpecificationDictionary bound) observe=
      electionRationalCycleObservation (electionRMOriginalBareBRMSource bound) observe := by
  change electionRationalCycleObservation (electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRMCount) observe=_
  have properties:=election_RM_rooted_ENTIRE_actual_BARE_BRM_SOURCE_dictionary_PROPERTIES bound
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) properties.1
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _) properties.2.1
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) properties.2.2.1
    (election_rational_cycle_ENTIRE_clean_bounded bound _) properties.2.2.2 _ observe
  intro profile within
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant profile,ite_eq_left within]
  exact (election_RM_rooted_ENTIRE_literal_BARE_BRM_getter_IS_original_numeric_BODY_counter_ALL_profiles_N bound profile within).symm

/-- Real articulation Compose accepts the exact literal BRM operand at
EVERY key, including defaults/overflow; it retains every original graph. -/
theorem election_RM_rooted_ENTIRE_actual_ARTICULATION_COMPOSE_original_BODY_RM_IS_literal_BARE_BRM_ALL_keys
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleCompose bound (electionRMTRootedMarkedRMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) key=
      electionRationalCycleGet (electionRationalCycleCompose bound (electionRMOriginalBareBRMSource bound)
        (electionBlockTreeActualRootedArticulationSource bound)) key := by
  have whole:=election_RM_rooted_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_SOURCE_ALL_WORD_observations bound
    (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound
      (electionBlockTreeActualRootedArticulationSource bound) word) (fun candidate=>if candidate=key then 1 else 0))
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at whole
  exact whole

/-- ENTIRE original WHOLE graph/support-block/actual RM incidence count
is the exact literal bare BRM under the actual articulation source. -/
theorem election_RM_rooted_ENTIRE_literal_BARE_BRM_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMOriginalBareBRMSource vertices.elements.length) (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [←election_RM_rooted_ENTIRE_actual_ARTICULATION_COMPOSE_original_BODY_RM_IS_literal_BARE_BRM_ALL_keys]
  exact election_RM_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_RM_count vertices permutation

theorem election_RM_rooted_ENTIRE_literal_BARE_BRM_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_FULL_original_WHOLE_GRAPH_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMOriginalBareBRMSource vertices.elements.length) (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩ := by
  rw [election_RM_rooted_ENTIRE_literal_BARE_BRM_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_RM_count,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual original protected-hole RM BODY and WHOLE graph counts use
the SAME fixed private none; the ordinary profile centralizer is retained. -/
noncomputable def electionRMTRootedPrivateHoleRMBodyNumericCount (profile : NumericCycleProfile) : Nat :=
  electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile
    (optionListing (numericCycleProfileVertexListing profile)) (protectedOptionLabels (numericCycleProfilePermutation profile)))

theorem election_RM_rooted_HOLE_ENTIRE_private_BODY_RM_numeric_count_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) :
    electionRMTRootedPrivateHoleRMBodyNumericCount first=electionRMTRootedPrivateHoleRMBodyNumericCount last := by
  apply election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant
  exact election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) last
    ((numeric_cycle_profile_permutation_inventory first).trans same)

theorem election_RM_rooted_HOLE_ENTIRE_single_guard_BODY_RM_count_IS_genuine_original_fixed_NONE_numeric_count
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile
      (sumListing unitListing vertices) (electionNetworkProtectedAction (P:=Unit) permutation))=
      electionRMTRootedPrivateHoleRMBodyNumericCount (actualPermutationNumericProfile vertices permutation) := by
  apply election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant
  exact (election_ring_rooted_HOLE_ENTIRE_single_guard_PROFILE_is_original_fixed_NONE_inventory vertices permutation).trans
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)



theorem election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_RM_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTRootedPrivateHoleRMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  rw [election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_RM_count_IS_FULL_independent_physical_frame_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  rw [election_RM_rooted_HOLE_ENTIRE_single_guard_BODY_RM_count_IS_genuine_original_fixed_NONE_numeric_count]

noncomputable def electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTRootedPrivateHoleRMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionRMTRootedPrivateHoleMarkedRMPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionRMTRootedPrivateHoleMarkedRMNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTRootedPrivateHoleRMBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩=
      electionRMTRootedPrivateHoleMarkedRMPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTRootedPrivateHoleRMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_RM_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns vertices permutation).trans
    (moved.trans grouped)

theorem election_RM_rooted_HOLE_graft_ENTIRE_ALL_actual_RM_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRMTRootedPrivateHoleMarkedRMPrivateHistogramSourceCount vertices permutation=
      electionRMTRootedPrivateHoleMarkedRMNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTRootedPrivateHoleRMBodyNumericCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_RM_rooted_HOLE_ENTIRE_private_BODY_RM_numeric_count_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTRootedPrivateHoleRMBodyNumericCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionRMTRootedPrivateHoleMarkedRMPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionRMTRootedPrivateHoleMarkedRMSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionRMTRootedPrivateHoleMarkedRMNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩=
      electionRMTRootedPrivateHoleMarkedRMNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_RM_rooted_HOLE_graft_ENTIRE_ALL_actual_RM_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

noncomputable def electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRMTRootedPrivateHoleRMBodyNumericCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionRMTRootedPrivateHoleMarkedRMNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_RM_rooted_HOLE_graft_ENTIRE_RM_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTRootedPrivateHoleRMBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTRootedPrivateHoleRMBodyNumericCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_RM_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionRMTRootedPrivateHoleMarkedRMNormalizedSourceConvolution profile := by
  unfold electionRMTRootedPrivateHoleMarkedRMNumericSourceCount electionRMTRootedPrivateHoleMarkedRMNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_RM_rooted_HOLE_graft_ENTIRE_RM_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_RM_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_RM_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_RM_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_RM_rooted_HOLE_graft_ENTIRE_original_RM_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient first=electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient second := by
  unfold electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient
  rw [election_RM_rooted_HOLE_ENTIRE_private_BODY_RM_numeric_count_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_RM_rooted_HOLE_graft_ENTIRE_original_RM_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient profile := by
  unfold electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_RM_rooted_HOLE_graft_ENTIRE_original_RM_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word)))

theorem election_RM_rooted_HOLE_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_RM_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_RM_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_RM_rooted_HOLE_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_RM_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_RM_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_RM_rooted_HOLE_graft_ENTIRE_original_RM_BLOCK_word_coefficient]
  rfl




theorem election_RM_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_RM_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_RM_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_RM_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩ := by
  rw [election_RM_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_RM_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal physical vertex membership in the original unordered M:
existence of an actual pole-pair representative with that vertex. -/
def ElectionRMGraftActualMultiedgeHasVertex {V : Type} {G : V→V→Prop}
    (M : Quotient (electionRMTActualUnorderedMultiedgeSetoid G)) (v : V) : Prop :=
  ∃ pair : ElectionRMTActualMultiedgePair G,Quotient.mk _ pair=M ∧ (v=pair.val.fst ∨ v=pair.val.snd)

/-- Exact original graph equality preserves EVERY physical member of
BOTH actual unordered marks, through the complete genuine RM fibre. -/
theorem election_RM_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_actual_R_and_M_member
    {V : Type} (permutation : LabelIso V V) {first last : ElectionRMTOriginalPhysicalFixedGraph permutation}
    (same : first=last) (marks : ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso permutation first)) :
    let moved:=(fiberEqualityLabels (fun graph=>ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso permutation graph)) same).forward marks
    (∀ v : V,ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph last.val.val) moved.val.fst v ↔
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph first.val.val) marks.val.fst v) ∧
    ∀ v : V,ElectionRMGraftActualMultiedgeHasVertex moved.val.snd v ↔ ElectionRMGraftActualMultiedgeHasVertex marks.val.snd v := by
  cases same
  exact ⟨fun _=>Iff.rfl,fun _=>Iff.rfl⟩

/-- Independent physical allocation and original whole graph extraction
have BOTH inverse identities on the ENTIRE graph/block/RM data. -/
theorem election_RM_rooted_graft_ENTIRE_independent_WHOLE_original_GRAPH_BLOCK_RM_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (∀ source,(electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).backward
      ((electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).forward source)=source) ∧
    ∀ graph,(electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).forward
      ((electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).backward graph)=graph :=
  ⟨(electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).left_inverse,
    (electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).right_inverse⟩

/-- The actual independent compiler preserves the full original graph,
actual support block, and BOTH complete physical mark populations. -/
theorem election_RM_rooted_graft_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_R_M_vertex
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionRMTRootedIndependentFixedMarkedRMSource vertices permutation) :
    let target:=(electionRMTRootedWholeOriginalFixedMarkedRMSourceLabels vertices permutation).forward source
    target.fst.val.fst.val=electionBlockTreePhysicalGraftGraph source.fst.fst.physical source.fst.snd.val ∧
    target.fst.val.snd.val=source.fst.fst.physical.base ∧
    (∀ v : {v : V // source.fst.fst.physical.base v},
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph
        (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation target.fst).val.val) target.snd.val.fst v ↔
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph
        (electionRMTRootedIndependentBaseFixedGraph vertices permutation source.fst).val.val) source.snd.val.fst v) ∧
    ∀ v : {v : V // source.fst.fst.physical.base v},
      ElectionRMGraftActualMultiedgeHasVertex target.snd.val.snd v ↔ ElectionRMGraftActualMultiedgeHasVertex source.snd.val.snd v := by
  refine ⟨rfl,rfl,?_⟩
  exact election_RM_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_actual_R_and_M_member _
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source.fst) source.snd

/-- The original protected compiler retains BOTH actual unordered marks
and all graph/block coordinates; its original intrinsic domain is kept. -/
theorem election_RM_rooted_HOLE_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_R_M_vertex
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionRMTRootedIndependentProtectedGraphRMSource guards vertices permutation) :
    let target:=electionRMTRootedIndependentProtectedGraphRMCompile guards vertices permutation source
    target.val.fst.val.fst.val=electionBlockTreePhysicalGraftGraph source.val.fst.fst.physical source.val.fst.snd.val ∧
    target.val.fst.val.snd.val=source.val.fst.fst.physical.base ∧
    (∀ v : {v : Sum P U // source.val.fst.fst.physical.base v},
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph
        (electionRMTRootedOriginalInducedBaseFixedGraph (sumListing guards vertices)
          (electionNetworkProtectedAction permutation) target.val.fst).val.val) target.val.snd.val.fst v ↔
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph
        (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
          (electionNetworkProtectedAction permutation) source.val.fst).val.val) source.val.snd.val.fst v) ∧
    ∀ v : {v : Sum P U // source.val.fst.fst.physical.base v},
      ElectionRMGraftActualMultiedgeHasVertex target.val.snd.val.snd v ↔ ElectionRMGraftActualMultiedgeHasVertex source.val.snd.val.snd v := by
  exact election_RM_rooted_graft_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_R_M_vertex
    (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val

/-- The independent BODY/RM and WHOLE-child allocation is a complete
bijection for ALL original protected whole graphs, before any count. -/
theorem election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_BODY_RM_complete_CHILD_allocation_BOTH_inverses
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (∀ graph,(electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).backward
      ((electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).forward graph)=graph) ∧
    ∀ source,(electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).forward
      ((electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).backward source)=source :=
  ⟨(electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).left_inverse,
    (electionRMTRootedOriginalProtectedGraphRMBodyChildLabels guards vertices permutation).right_inverse⟩

/-- EVERY original protected whole graph has the protected vertex in
its actual block and no ordinary vertex in that guard's owner fibre. -/
theorem election_RM_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_DERIVES_actual_guard_BLOCK_and_NO_attached_ordinary_child
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionRMTRootedOriginalProtectedGraphRM guards vertices permutation) :
    (∀ p,graph.val.fst.val.snd.val (Sum.inl p)) ∧ ∀ u p,
      (electionOriginalBlockOwner graph.val.fst.val.fst.property.2.1 graph.val.fst.val.snd.property.1 (Sum.inr u)).val≠Sum.inl p :=
  (election_RM_rooted_HOLE_ENTIRE_original_domain_IS_actual_BLOCK_membership_and_NO_ordinary_guard_owner guards vertices permutation graph.val).mp graph.property

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original physical fixed none, with the ordinary stock unchanged.
This operation is applied to independently proved original graph counters. -/
noncomputable def electionRMOriginalFixedPrivateHoleNumericCount (evaluate : NumericCycleProfile→Nat)
    (profile : NumericCycleProfile) : Nat :=
  evaluate (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
    (protectedOptionLabels (numericCycleProfilePermutation profile)))

theorem election_RM_fixed_HOLE_ENTIRE_original_numeric_counter_inventory_invariant
    (evaluate : NumericCycleProfile→Nat)
    (invariant : ∀ first last,first.multiplicity=last.multiplicity→evaluate first=evaluate last)
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) :
    electionRMOriginalFixedPrivateHoleNumericCount evaluate first=electionRMOriginalFixedPrivateHoleNumericCount evaluate last :=
  invariant _ _ (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) last
    ((numeric_cycle_profile_permutation_inventory first).trans same))

/-- Every complete numeric graph-counter dictionary on the SAME actual
Option population has the exact fixed-unit coefficient, including the
FULL original centralizer ratio. This is not a differentiation premise. -/
theorem election_RM_fixed_HOLE_ENTIRE_original_native_BODY_counter_HAS_exact_UNIT_extension_coefficient
    (evaluate : NumericCycleProfile→Nat)
    (invariant : ∀ first last,first.multiplicity=last.multiplicity→evaluate first=evaluate last)
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    mkRat (electionRMOriginalFixedPrivateHoleNumericCount evaluate profile : Int) (numericCycleCentralizerFactor profile)=
      electionRMTRingSourceFixedPrivateHoleCoefficient (electionRMTNativeIndexComponent (bound+1) evaluate) (unrestrictedCycleProfileWord profile) := by
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  let actual:=actualPermutationNumericProfile vertices permutation
  let extended:=actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)
  have same : actual.multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  have words:=election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension vertices permutation
  rw [ggf_profile_word_inventory_equal _ _ same] at words
  have size : numericCycleProfileWeight extended≤bound+1:=by
    rw [actual_permutation_numeric_profile_weight,election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE,numeric_cycle_profile_vertex_weight]
    omega
  unfold electionRMTRingSourceFixedPrivateHoleCoefficient
  rw [←words,election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _ invariant,ite_eq_left size,
    unrestricted_profile_word_multiplicity]
  have ratio:=election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation (evaluate extended)
  rw [numeric_centralizer_factor_profile_invariant _ _ same,congrFun same 1] at ratio
  exact ratio

/-- Complete canonical alphabets promote the exact original UNIT
coefficient to ALL WORD observations, retaining every default/cutoff key. -/
theorem election_RM_fixed_HOLE_ENTIRE_complete_SOURCE_UNIT_coefficients_DERIVE_ALL_WORD_observations
    (bound : Nat) (low high : ElectionRationalCycleTable)
    (lowCanonical : ElectionAVNetworkCycleTableCanonical bound low)
    (highCanonical : ElectionAVNetworkCycleTableCanonical (bound+1) high)
    (coefficients : ∀ profile,numericCycleProfileWeight profile≤bound→
      electionRationalCycleGet low (unrestrictedCycleProfileWord profile)=
        electionRMTRingSourceFixedPrivateHoleCoefficient high (unrestrictedCycleProfileWord profile))
    (observe : List Nat→Rat) : electionRationalCycleObservation low observe=electionRMTRingPrivateHoleObservation bound high observe := by
  have derivative:=election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound high highCanonical.2.2.1
  have same:=election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound low
    (electionRMTRingFixedPrivateHoleSource bound high) lowCanonical.1 derivative.1 lowCanonical.2.1 derivative.2.1
    lowCanonical.2.2.1 derivative.2.2.1 lowCanonical.2.2.2 derivative.2.2.2 (by
      intro profile within
      rw [election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient
        bound high highCanonical.1 highCanonical.2.1 _ (ggf_profile_word_ordered profile)
        (by rw [unrestricted_profile_word_weight];exact within)]
      exact coefficients profile within) observe
  exact same.trans (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound high observe)

/-- BOTH genuine native BODY columns: ordinary projection and original
fixed-private-none graph count. ALL shifted-cutoff semantics are derived. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_native_BODY_counter_BOTH_columns_model
    (evaluate : NumericCycleProfile→Nat)
    (invariant : ∀ first last,first.multiplicity=last.multiplicity→evaluate first=evaluate last) (bound : Nat) :
    ElectionRMTRingFixedPrivateHoleDualModels bound
      (electionRationalCycleAdams bound (electionRMTNativeIndexComponent (bound+1) evaluate) 1,
        electionRMTNativeIndexComponent bound (electionRMOriginalFixedPrivateHoleNumericCount evaluate))
      (electionRMTNativeIndexComponent (bound+1) evaluate) := by
  constructor
  · intro observe
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    simp only [Nat.mul_one,electionPowerSumAdamsKey]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    change (if word.sum≤bound then observe (word.map id) else 0)=_
    rw [List.map_id]
  · intro observe
    apply election_RM_fixed_HOLE_ENTIRE_complete_SOURCE_UNIT_coefficients_DERIVE_ALL_WORD_observations bound _ _
      ⟨election_rmt_sparse_ENTIRE_native_component_unique bound _,election_rmt_sparse_ENTIRE_native_component_ordered bound _,
        election_rmt_sparse_ENTIRE_native_component_positive_keys bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
      ⟨election_rmt_sparse_ENTIRE_native_component_unique (bound+1) _,election_rmt_sparse_ENTIRE_native_component_ordered (bound+1) _,
        election_rmt_sparse_ENTIRE_native_component_positive_keys (bound+1) _,election_rational_cycle_ENTIRE_clean_bounded (bound+1) _⟩ _ observe
    intro profile within
    rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
      (election_RM_fixed_HOLE_ENTIRE_original_numeric_counter_inventory_invariant evaluate invariant),ite_eq_left within]
    exact election_RM_fixed_HOLE_ENTIRE_original_native_BODY_counter_HAS_exact_UNIT_extension_coefficient evaluate invariant bound profile within

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal TRUE primitive P fixed-private-hole ports, including the
original mirror and all C/D/E cases; no promoted ONE is inserted. -/
noncomputable def electionRMOriginalBarePPrivateHoleSource (residual : ElectionOriginalElevenResidual) (bound : Nat) : ElectionRationalCycleTable :=
  match residual with
  | .rap=>electionNetworkOriginalPABareSourceIndex true bound
  | .rbp=>electionOriginalPBBareSourceIndex true bound
  | .c=>electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ true bound
  | .d=>electionNetworkOriginalCDEBareSourceIndex ⟨12,by simp⟩ true bound
  | .e=>electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ true bound
  | _=>[]

/-- The SAME original C/D/E graph stock on Option U gives the exact
fixed-unit coefficient of TRUE P, without a promoted atomic body. -/
theorem election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_HAS_exact_physical_UNIT_coefficient
    (tag : ElectionOriginalCDEParallelTag) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionNetworkOriginalCDEBareSourceIndex tag true bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      (((actualPermutationNumericProfile vertices permutation).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionNetworkOriginalCDEBareSourceIndex tag false (bound+1))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation))) := by
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  have low:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter tag true vertices permutation bound within
  have high:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter tag false
    (optionListing vertices) (protectedOptionLabels permutation) (bound+1) size
  have sameCount : (electionNetworkOriginalCDEBodyGraphListing tag true vertices permutation).elements.length=
      (electionNetworkOriginalCDEBodyGraphListing tag false (optionListing vertices) (protectedOptionLabels permutation)).elements.length:=rfl
  rw [low,high,←sameCount]
  exact election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation _

/-- ALL WORD observations of every genuine true C/D/E hole source are
DERIVED from its original physical graph count and full source alphabet. -/
theorem election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_ALL_WORD_observations
    (tag : ElectionOriginalCDEParallelTag) (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionNetworkOriginalCDEBareSourceIndex tag true bound) observe=
      electionRMTRingPrivateHoleObservation bound (electionNetworkOriginalCDEBareSourceIndex tag false (bound+1)) observe := by
  apply election_RM_fixed_HOLE_ENTIRE_complete_SOURCE_UNIT_coefficients_DERIVE_ALL_WORD_observations bound _ _
    (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded tag true bound)
    (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded tag false (bound+1)) _ observe
  intro profile within
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  have same:=numeric_cycle_profile_permutation_inventory profile
  have physical:=election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_HAS_exact_physical_UNIT_coefficient tag vertices permutation bound
    (by rw [numeric_cycle_profile_vertex_weight];exact within)
  have units : (actualPermutationNumericProfile vertices permutation).multiplicity 1=profile.multiplicity 1:=congrFun same 1
  rw [election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension,
    ggf_profile_word_inventory_equal _ _ same,units] at physical
  simpa only [electionRMTRingSourceFixedPrivateHoleCoefficient,unrestricted_profile_word_multiplicity] using physical

/-- Genuine primitive P BODY inputs at N, with the complete ordinary
N+1 source projected only after retaining its fixed-private-hole meaning. -/
noncomputable def electionRMOriginalTruePrimitiveBodyDual (bound : Nat) (residual : ElectionOriginalElevenResidual) : ElectionAVSourceCycleDual :=
  (electionRationalCycleAdams bound (electionRMOriginalBarePSource residual (bound+1)) 1,
    electionRMOriginalBarePPrivateHoleSource residual bound)

/-- EVERY original primitive P input has BOTH full fixed-hole columns.
A/B use actual original mirror graphs; C/D/E retain true nonbare bodies.
No desired grammar, derivative equation or scalar count is a premise. -/
theorem election_RM_fixed_HOLE_ENTIRE_ALL_TRUE_primitive_P_inputs_BOTH_original_SOURCE_columns_model
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMOriginalTruePrimitiveBodyDual bound residual)
      (electionRMOriginalBarePSource residual (bound+1)) := by
  constructor
  · intro observe
    change electionRationalCycleObservation (electionRationalCycleAdams bound _ 1) observe=_
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    simp only [Nat.mul_one,electionPowerSumAdamsKey]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    change (if word.sum≤bound then observe (word.map id) else 0)=_
    rw [List.map_id]
  · have pa:=election_ring_pointed_ENTIRE_actual_genuine_BARE_BODY_BOTH_input_columns_have_FULL_original_fixed_HOLE_semantics bound electionRMTRingForwardRALetter
    dsimp only [electionRMTRingGenuinePrivateHoleBodyDual,electionRMTRingOriginalForwardBodyCharacterSource,
      electionRMTRingOriginalForwardBodyPrivateHoleSource,electionRMTRingForwardRALetter] at pa
    simp only [ite_true] at pa
    change ∀ observe,electionRationalCycleObservation (electionRMOriginalBarePPrivateHoleSource residual bound) observe=
      electionRMTRingPrivateHoleObservation bound (electionRMOriginalBarePSource residual (bound+1)) observe
    cases residual
    all_goals dsimp only [electionRMOriginalBarePPrivateHoleSource,electionRMOriginalBarePSource]
    case rap=>exact pa.2
    case rbp=>
      intro observe
      have low:=election_BC_mirror_ENTIRE_BOTH_literal_original_P_B_SOURCE_columns_EQUAL_P_A_ALL_observations true bound observe
      have high:=election_BC_mirror_ENTIRE_BOTH_literal_original_P_B_SOURCE_columns_EQUAL_P_A_ALL_observations false (bound+1)
        (electionRMTRingPrivateHoleWordObservation bound observe)
      simp only [ite_true,Bool.false_eq_true,ite_false] at low high
      exact low.trans ((pa.2 observe).trans high.symm)
    case c=>exact election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_ALL_WORD_observations ⟨10,by simp⟩ bound
    case d=>exact election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_ALL_WORD_observations ⟨12,by simp⟩ bound
    case e=>exact election_RM_fixed_HOLE_ENTIRE_TRUE_CDE_BODY_source_ALL_WORD_observations ⟨14,by simp⟩ bound
    case ras0=>intro observe;rfl
    case ras1=>intro observe;rfl
    case ra1=>intro observe;rfl
    case rbs0=>intro observe;rfl
    case rbs1=>intro observe;rfl
    case rb1=>intro observe;rfl

/-- Every genuine original S output retains its independently proved
unfuelled counter and SAME original fixed-private-none graph stock. -/
noncomputable def electionRMOriginalSeriesBodyDual (bound : Nat) (residual : ElectionOriginalElevenResidual) : ElectionAVSourceCycleDual :=
  (electionRationalCycleAdams bound (electionRMOriginalBareSSource residual (bound+1)) 1,
    electionRMTNativeIndexComponent bound (electionOriginalNumericPointedSResidualSourceCount residual))

theorem election_RM_fixed_HOLE_ENTIRE_ALL_original_S_inputs_BOTH_original_SOURCE_columns_model
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMOriginalSeriesBodyDual bound residual)
      (electionRMOriginalBareSSource residual (bound+1)) :=
  election_RM_fixed_HOLE_ENTIRE_actual_native_BODY_counter_BOTH_columns_model
    (electionOriginalNumericSResidualSourceEvaluator residual)
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant residual) bound

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual literal incidence expression on genuine original S/P
BODY dual ports, including both physical pole-hole contributions. -/
noncomputable def electionRMOriginalBareBRMBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  (electionAVBlockLiteralTerms (electionAVNetworkCycleDualOps bound)
    (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
    ([],[]) ([],[]) ([],[]) ([],[])
    (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound) ([],[])).incidence

/-- The literal XD*XD*SP/2 scalar merge keeps the exact original
source order and ALL WORD observations, including every cutoff. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_scalar_merge_ALL_WORDS
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionRationalCycleScale bound (electionRationalCycleMul bound
        (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 1 1) (electionRMTRingRawBoundaryMonomial 1 1))
        (electionAVBlockLiteralSP (electionRMTRingBodySourceTableOps bound)
          (fun residual=>electionRMOriginalBareSSource residual bound) (fun residual=>electionRMOriginalBarePSource residual bound))) (mkRat 1 2))
      (electionRMOriginalBareBRMSource bound) := by
  rw [←election_RM_SOURCE_ENTIRE_BARE_SP_dictionary_IS_literal_original_TWELVE_products]
  intro observe
  exact election_BC_mirror_ENTIRE_SCALE_observation_congr bound _ _
    (election_RM_SOURCE_ENTIRE_literal_TWO_unit_pole_product_ALL_WORD_observations bound (electionRMOriginalBareSPSource bound)) (mkRat 1 2) observe

/-- The literal source graded dual is DERIVED from all original graph
input columns and actual arithmetic source operations at shifted N+1. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_BOTH_columns_have_FULL_original_graph_semantics
    (bound : Nat) (positive : 0<bound) :
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionRMOriginalBareBRMBodyDual bound)
      (electionRMOriginalBareBRMSource (bound+1)) := by
  let ops:=election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound
  have pole:=election_ring_pointed_ENTIRE_actual_raw_XD_BOTH_columns_have_FULL_original_boundary_HOLE_semantics bound positive
  have square:=ops.mul _ _ _ _ pole pole
  have pairs:=election_AV_block_ENTIRE_actual_TWELVE_SP_products_ALL_WORD_dual_models ops
    (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound)
    (fun residual=>electionRMOriginalBareSSource residual (bound+1)) (fun residual=>electionRMOriginalBarePSource residual (bound+1))
    (election_RM_fixed_HOLE_ENTIRE_ALL_original_S_inputs_BOTH_original_SOURCE_columns_model bound)
    (election_RM_fixed_HOLE_ENTIRE_ALL_TRUE_primitive_P_inputs_BOTH_original_SOURCE_columns_model bound)
  have body:=ops.scale _ _ (ops.mul _ _ _ _ square pairs) (mkRat 1 2)
  exact election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality bound
    (electionRMOriginalBareBRMBodyDual bound) _ _ body
    (election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_scalar_merge_ALL_WORDS (bound+1))

/-- The actual graded source contains no degree-zero incidence in
EITHER column. This is literal source arithmetic, not an omitted case. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ZERO_cutoff_BOTH_outputs_EMPTY :
    electionRMOriginalBareBRMBodyDual 0=([],[]) := by
  have poles : electionAVSourceCycleDualMul 0
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)=([],[]) := by rfl
  change electionAVSourceCycleDualScale 0 (electionAVSourceCycleDualMul 0
    (electionAVSourceCycleDualMul 0 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)) _) (mkRat 1 2)=([],[])
  rw [poles]
  rfl

/-- The complete scalar source at cutoff ONE has no two-pole term,
for EVERY observation, so its exact private-hole boundary is also zero. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ONE_cutoff_ALL_observations_ZERO
    (observe : List Nat→Rat) : electionRationalCycleObservation (electionRMOriginalBareBRMSource 1) observe=0 := by
  have productZero (test : List Nat→Rat) : electionRationalCycleObservation
      (electionRationalCycleMul 1 (electionRMTRingRawBoundaryMonomial 1 2) (electionRMOriginalBareSPSource 1)) test=0 := by
    rw [election_rational_cycle_ENTIRE_mul_observation,election_ring_raw_transfer_ENTIRE_actual_boundary_monomial_observation]
    have empty : (fun word : List Nat=>if (List.replicate 2 1).sum+word.sum≤1 then
        test (sortedMassList (List.replicate 2 1++word)) else 0)=(fun _=>0) := by
      funext word
      exact ite_eq_right (by change ¬2+word.sum≤1;omega)
    rw [empty,election_rational_cycle_ENTIRE_observation_zero]
  unfold electionRMOriginalBareBRMSource
  rw [election_rational_cycle_ENTIRE_scale_observation,productZero,Rat.mul_zero]

/-- Genuine original fixed-private-hole BODY/RM dictionary has the exact
private-hole observation of the literal original scalar BRM at N+1. -/
theorem election_RM_fixed_HOLE_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_private_HOLE_ALL_WORDS
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) observe=
      electionRMTRingPrivateHoleObservation bound (electionRMOriginalBareBRMSource (bound+1)) observe := by
  have original:=election_RM_fixed_HOLE_ENTIRE_actual_native_BODY_counter_BOTH_columns_model electionRMTNumericGlobalOriginalRMCount
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant bound
  have literal:=election_RM_rooted_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_SOURCE_ALL_WORD_observations (bound+1)
    (electionRMTRingPrivateHoleWordObservation bound observe)
  exact (original.2 observe).trans literal

/-- EVERY cutoff, including ZERO: the exact actual literal graded-dual
BRM hole output equals the full original fixed-private-hole BODY dictionary
at ALL WORD observations. BOTH pole and S/P body hole terms are retained. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_ALL_N_WORDS
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMOriginalBareBRMBodyDual bound).snd observe=
      electionRationalCycleObservation (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) observe := by
  by_cases positive : 0<bound
  · exact ((election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_BOTH_columns_have_FULL_original_graph_semantics bound positive).2 observe).trans
      (election_RM_fixed_HOLE_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_private_HOLE_ALL_WORDS bound observe).symm
  · have zero : bound=0:=by omega
    subst bound
    rw [election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ZERO_cutoff_BOTH_outputs_EMPTY]
    change 0=_
    exact ((election_RM_fixed_HOLE_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_private_HOLE_ALL_WORDS 0 observe).trans
      (election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ONE_cutoff_ALL_observations_ZERO
        (electionRMTRingPrivateHoleWordObservation 0 observe))).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual original WHOLE protected graph counts are stable at EVERY
containing global cutoff, with independent complete BODY/child stocks. -/
theorem election_RM_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_RM_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionRMTRootedPrivateHoleMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_RM_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_RM_rooted_HOLE_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_RM_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedPrivateHoleMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_RM_rooted_HOLE_graft_ENTIRE_original_RM_BLOCK_word_coefficient]
  rfl

theorem election_RM_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_RM_count_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator]
  exact election_RM_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    bound (actualPermutationNumericProfile vertices permutation) (by rw [actual_permutation_numeric_profile_weight];exact within)

theorem election_RM_rooted_HOLE_ENTIRE_original_BODY_RM_specification_has_FULL_canonical_source_alphabet
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) := by
  change ElectionAVNetworkCycleTableCanonical bound (electionRMTNativeIndexComponent bound electionRMTRootedPrivateHoleRMBodyNumericCount)
  exact ⟨election_rmt_sparse_ENTIRE_native_component_unique _ _,election_rmt_sparse_ENTIRE_native_component_ordered _ _,
    election_rmt_sparse_ENTIRE_native_component_positive_keys _ _,election_rational_cycle_ENTIRE_clean_bounded _ _⟩

theorem election_RM_rooted_HOLE_ENTIRE_original_BODY_RM_specification_ALL_numeric_getters
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then mkRat (electionRMTRootedPrivateHoleRMBodyNumericCount profile : Int)
        (numericCycleCentralizerFactor profile) else 0 := by
  exact election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionRMTRootedPrivateHoleRMBodyNumericCount
    election_RM_rooted_HOLE_ENTIRE_private_BODY_RM_numeric_count_inventory_invariant profile


/-- Both literal output dictionary conditions follow from the REAL
final Scale/Add/clean operations; no caller alphabet is assumed. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_unique_bounded
    (bound : Nat) : electionRationalCycleUnique (electionRMOriginalBareBRMBodyDual bound).snd ∧
      ElectionRationalCycleBounded bound (electionRMOriginalBareBRMBodyDual bound).snd := by
  change electionRationalCycleUnique (electionRationalCycleScale bound (electionRationalCycleAdd bound _) (mkRat 1 2)) ∧ _
  exact ⟨election_rational_cycle_ENTIRE_scale_unique bound _ _ (election_rational_cycle_ENTIRE_add_unique bound _),
    election_rational_cycle_ENTIRE_clean_bounded bound _⟩

/-- ALL default getters, including zero and overflow, of the ACTUAL
literal graded BRM hole output are the complete original BODY dictionary. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_EVERY_key_N
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRMOriginalBareBRMBodyDual bound).snd key=
      electionRationalCycleGet (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound) key := by
  have same:=election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_ALL_N_WORDS bound
    (fun word=>if word=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
      (election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_unique_bounded bound).1,
    election_rational_cycle_ENTIRE_observation_actual_get _
      (election_RM_rooted_HOLE_ENTIRE_original_BODY_RM_specification_has_FULL_canonical_source_alphabet bound).1] at same
  exact same

/-- SAME original graph/RM population with its actual fixed none.
Only ordinary labels enter the complete centralizer, at EVERY containing N. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_getter_IS_FULL_original_fixed_NONE_BODY_GRAPH_RM_count_ALL_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRMOriginalBareBRMBodyDual bound).snd
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing (optionListing vertices) (protectedOptionLabels permutation)⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  have fits : numericCycleProfileWeight (actualPermutationNumericProfile vertices permutation)≤bound:=by
    rw [actual_permutation_numeric_profile_weight];exact within
  rw [election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_EVERY_key_N,
    election_RM_rooted_HOLE_ENTIRE_original_BODY_RM_specification_ALL_numeric_getters,ite_eq_left fits]
  have moved:=election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant _ _
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)
  have graph:=election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count (optionListing vertices) (protectedOptionLabels permutation)
  have same : electionRMTRootedPrivateHoleRMBodyNumericCount (actualPermutationNumericProfile vertices permutation)=
      finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing (optionListing vertices) (protectedOptionLabels permutation)⟩:=moved.symm.trans graph.symm
  exact congrArg (fun n : Nat=>mkRat (n : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))) same

/-- The real literal graded-dual output gives the FULL original
fixed-private-none BODY graph/RM native count at EVERY global cutoff. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_native_INTEGER_FULL_original_fixed_NONE_BODY_GRAPH_RM_EVERY_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionRMOriginalBareBRMBodyDual bound).snd
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then
        finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing (optionListing vertices) (protectedOptionLabels permutation)⟩ else 0 := by
  by_cases within : vertices.elements.length≤bound
  · rw [ite_eq_left within,
      election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_getter_IS_FULL_original_fixed_NONE_BODY_GRAPH_RM_count_ALL_N vertices permutation bound within,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within]
    have properties:=election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_unique_bounded bound
    have above : bound<(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)).sum:=by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
      omega
    rw [election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ properties.1 properties.2 _ above,Rat.zero_mul]
    rfl

/-- Actual articulation Compose uses the exact literal graded-dual
BRM BODY output at ALL keys; child X is held fixed throughout. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ARTICULATION_COMPOSE_IS_FULL_original_protected_WHOLE_GRAPH_source_EVERY_key_N
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleCompose bound (electionRMOriginalBareBRMBodyDual bound).snd
      (electionBlockTreeActualRootedArticulationSource bound)) key=
      electionRationalCycleGet (electionRationalCycleCompose bound (electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound)
        (electionBlockTreeActualRootedArticulationSource bound)) key := by
  have same:=election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_ALL_N_WORDS bound
    (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound
      (electionBlockTreeActualRootedArticulationSource bound) word) (fun candidate=>if candidate=key then 1 else 0))
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at same
  exact same

/-- ALL original protected WHOLE graphs, actual block, fixed RM incidence
and ordinary returned children are counted by real literal BRM Compose at
EVERY action/order/containing N. The protected hole gets NO child X. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_graded_BRM_ARTICULATION_COMPOSE_getter_IS_FULL_original_protected_WHOLE_GRAPH_RM_count_ALL_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound (electionRMOriginalBareBRMBodyDual bound).snd
      (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ARTICULATION_COMPOSE_IS_FULL_original_protected_WHOLE_GRAPH_source_EVERY_key_N]
  exact election_RM_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_RM_count_ALL_global_N vertices permutation bound within

/-- ONE final exact native extraction after actual literal graded BRM
and fixed-X articulation counts the ENTIRE original protected WHOLE graph
population, EVERY containing N; original graph/RM pins remain unchanged. -/
theorem election_RM_fixed_HOLE_ENTIRE_actual_literal_graded_BRM_ARTICULATION_COMPOSE_native_INTEGER_FULL_original_protected_WHOLE_GRAPH_RM_count_ALL_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    (electionRationalCycleGet (electionRationalCycleCompose bound (electionRMOriginalBareBRMBodyDual bound).snd
      (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩ := by
  rw [election_RM_fixed_HOLE_ENTIRE_actual_literal_graded_BRM_ARTICULATION_COMPOSE_getter_IS_FULL_original_protected_WHOLE_GRAPH_RM_count_ALL_N vertices permutation bound within,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete original numeric dictionaries have exact N/N+1 projection
at ALL WORD observations; no finite-prefix count model is assumed. -/
theorem election_RM_source_ENTIRE_original_native_BODY_N_projection_from_N_plus_ONE_ALL_WORDS
    (evaluate : NumericCycleProfile→Nat)
    (invariant : ∀ first last,first.multiplicity=last.multiplicity→evaluate first=evaluate last)
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTNativeIndexComponent bound evaluate) observe=
      electionRationalCycleObservation (electionRMTNativeIndexComponent (bound+1) evaluate)
        (fun word=>if word.sum≤bound then observe word else 0) := by
  let high:=electionRMTNativeIndexComponent (bound+1) evaluate
  have unique:=election_rmt_sparse_ENTIRE_native_component_unique (bound+1) evaluate
  have same:=election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound
    (electionRMTNativeIndexComponent bound evaluate) (electionRationalCycleAdams bound high 1)
    (election_rmt_sparse_ENTIRE_native_component_unique bound evaluate)
    (election_rational_cycle_ENTIRE_Adams_unique bound high unique 1 (by decide))
    (election_rmt_sparse_ENTIRE_native_component_ordered bound evaluate)
    (election_rational_cycle_ENTIRE_Adams_ordered bound high (election_rmt_sparse_ENTIRE_native_component_ordered (bound+1) evaluate) 1)
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound evaluate)
    (election_rational_cycle_ENTIRE_Adams_positive_keys bound high (election_rmt_sparse_ENTIRE_native_component_positive_keys (bound+1) evaluate) 1 (by decide))
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) (by
      intro profile within
      have fits : (unrestrictedCycleProfileWord profile).sum≤bound:=by rw [unrestricted_profile_word_weight];exact within
      have divisible : ∀ length,length∈unrestrictedCycleProfileWord profile→1∣length:=by intro length _;exact Nat.one_dvd length
      have sorted : sortedMassList (unrestrictedCycleProfileWord profile)=unrestrictedCycleProfileWord profile:=by
        apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (ggf_profile_word_ordered profile)
        funext length
        exact (sorted_mass_list_permutation _).count_eq length
      rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound evaluate invariant,ite_eq_left within,
        election_rational_cycle_ENTIRE_Adams_FULL_get bound high unique 1 (by decide) _ (ggf_profile_word_ordered profile),ite_eq_left ⟨fits,divisible⟩]
      have identity : (unrestrictedCycleProfileWord profile).map (fun length=>length)=unrestrictedCycleProfileWord profile:=by
        change (unrestrictedCycleProfileWord profile).map id=_
        exact List.map_id _
      simp only [standaloneUnlabeledQuotientWord,Nat.div_one]
      rw [identity,sorted]
      have highFit : numericCycleProfileWeight profile≤bound+1:=by omega
      exact (election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter (bound+1) evaluate invariant profile).trans (ite_eq_left highFit) |>.symm) observe
  refine same.trans ?_
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  simp only [Nat.mul_one,electionPowerSumAdamsKey]
  apply congrArg (electionRationalCycleObservation high)
  funext word
  change (if word.sum≤bound then observe (word.map id) else 0)=_
  rw [List.map_id]

/-- EVERY cutoff, including ZERO: the actual ordinary literal dual
output equals the complete original BODY/RM graph dictionary. -/
theorem election_RM_source_ENTIRE_actual_literal_BARE_BRM_ordinary_output_IS_FULL_original_BODY_dictionary_ALL_N_WORDS
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMOriginalBareBRMBodyDual bound).fst observe=
      electionRationalCycleObservation (electionRMTRootedMarkedRMBaseSpecificationDictionary bound) observe := by
  have projection:=election_RM_source_ENTIRE_original_native_BODY_N_projection_from_N_plus_ONE_ALL_WORDS electionRMTNumericGlobalOriginalRMCount
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant bound observe
  have literal:=election_RM_rooted_ENTIRE_original_BODY_RM_dictionary_IS_literal_BARE_BRM_SOURCE_ALL_WORD_observations (bound+1)
    (fun word=>if word.sum≤bound then observe word else 0)
  have projected : electionRationalCycleObservation (electionRMTRootedMarkedRMBaseSpecificationDictionary bound) observe=
      electionRationalCycleObservation (electionRMOriginalBareBRMSource (bound+1)) (fun word=>if word.sum≤bound then observe word else 0):=
    projection.trans literal
  by_cases positive : 0<bound
  · exact ((election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_BOTH_columns_have_FULL_original_graph_semantics bound positive).1 observe).trans projected.symm
  · have zero : bound=0:=by omega
    subst bound
    rw [election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ZERO_cutoff_BOTH_outputs_EMPTY]
    exact (projected.trans (election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_ONE_cutoff_ALL_observations_ZERO _)).symm

theorem election_RM_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionRMTRootedMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_RM_rooted_graft_ENTIRE_WHOLE_BLOCK_RM_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionRMTRootedMarkedRMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_RM_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionRMTRootedMarkedRMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRootedMarkedRMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionRMTRootedMarkedRMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_RM_rooted_graft_ENTIRE_actual_RM_SOURCE_COMPOSE_all_outer_keys bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionRMTRootedMarkedRMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_RM_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionRMTRootedMarkedRMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_RM_rooted_graft_ENTIRE_original_RM_BLOCK_word_coefficient]
  rfl


/-- BOTH literal source columns under the actual articulation input.
The derivative acts on BODY only; ordinary returned children stay fixed. -/
noncomputable def electionRMOriginalWholeBRMSource (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionAVSourceDualColumn pointed (electionRMOriginalBareBRMBodyDual bound))
    (electionBlockTreeActualRootedArticulationSource bound)

noncomputable def electionRMOriginalBodyBRMDictionary (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  if pointed then electionRMTRootedPrivateHoleMarkedRMBaseSpecificationDictionary bound
  else electionRMTRootedMarkedRMBaseSpecificationDictionary bound

/-- Independently counted ENTIRE original WHOLE graph/RM populations,
ordinary or protected-hole, in complete original cycle coordinates. -/
noncomputable def electionRMOriginalWholeBRMNumericSourceCount (pointed : Bool) (profile : NumericCycleProfile) : Nat :=
  if pointed then electionRMTRootedPrivateHoleMarkedRMNumericSourceCount profile
  else electionRMTRootedMarkedRMNumericSourceCount profile

/-- BOTH complete literal BODY columns equal the independently counted
original BODY/RM dictionaries at ALL WORDS/EVERY global cutoff. -/
theorem election_RM_source_ENTIRE_actual_literal_BARE_BRM_BOTH_columns_IS_original_BODY_dictionary_ALL_N_WORDS
    (pointed : Bool) (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionAVSourceDualColumn pointed (electionRMOriginalBareBRMBodyDual bound)) observe=
      electionRationalCycleObservation (electionRMOriginalBodyBRMDictionary pointed bound) observe := by
  cases pointed
  · exact election_RM_source_ENTIRE_actual_literal_BARE_BRM_ordinary_output_IS_FULL_original_BODY_dictionary_ALL_N_WORDS bound observe
  · exact election_RM_fixed_HOLE_ENTIRE_actual_literal_BARE_BRM_pointed_output_IS_FULL_original_BODY_RM_dictionary_ALL_N_WORDS bound observe

/-- EVERY source key of BOTH literal whole incidence columns is actual
articulation Compose of the SAME independent original BODY population. -/
theorem election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_IS_original_BODY_COMPOSE_ALL_keys_N
    (pointed : Bool) (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRMOriginalWholeBRMSource pointed bound) key=
      electionRationalCycleGet (electionRationalCycleCompose bound (electionRMOriginalBodyBRMDictionary pointed bound)
        (electionBlockTreeActualRootedArticulationSource bound)) key := by
  have same:=election_RM_source_ENTIRE_actual_literal_BARE_BRM_BOTH_columns_IS_original_BODY_dictionary_ALL_N_WORDS pointed bound
    (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound
      (electionBlockTreeActualRootedArticulationSource bound) word) (fun candidate=>if candidate=key then 1 else 0))
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at same
  exact same

/-- COMPLETE ALL-order/ALL-N original WHOLE graph/RM count in BOTH
literal ordinary/protected-hole source columns, including overflow ZERO. -/
theorem election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N
    (pointed : Bool) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMOriginalWholeBRMSource pointed bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionRMOriginalWholeBRMNumericSourceCount pointed profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_IS_original_BODY_COMPOSE_ALL_keys_N]
    cases pointed
    · exact election_RM_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N bound profile within
    · exact election_RM_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N bound profile within
  · rw [ite_eq_right within]
    have above : bound<(unrestrictedCycleProfileWord profile).sum:=by rw [unrestricted_profile_word_weight];omega
    exact election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _
      (election_rational_cycle_ENTIRE_compose_unique bound _ _) (election_rational_cycle_ENTIRE_clean_bounded bound _) _ above

/-- BOTH source counters count the actual original WHOLE graph/block/RM
stock, with independent complete physical child allocations and pins. -/
theorem election_RM_source_ENTIRE_BOTH_original_WHOLE_BRM_numeric_counters_ARE_FULL_original_PHYSICAL_GRAPH_counts
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRMOriginalWholeBRMNumericSourceCount pointed (actualPermutationNumericProfile vertices permutation)=
      if pointed then finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩
      else finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩ := by
  cases pointed
  · exact (election_RM_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator vertices permutation).symm
  · exact (election_RM_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_RM_count_IS_complete_numeric_cycle_SOURCE_operator vertices permutation).symm

/-- Actual literal WHOLE BRM and ONE final native extraction count BOTH
ENTIRE original ordinary/protected-hole graph/RM populations for EVERY N,
including zero/overflow. Original graph domains and hole pins stay intact. -/
theorem election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_native_INTEGER_FULL_original_GRAPH_counts_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionRMOriginalWholeBRMSource pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then
        (if pointed then finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩
         else finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩) else 0 := by
  rw [election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N,
    actual_permutation_numeric_profile_weight]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
    exact election_RM_source_ENTIRE_BOTH_original_WHOLE_BRM_numeric_counters_ARE_FULL_original_PHYSICAL_GRAPH_counts pointed vertices permutation
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original literal execution order: BODY column, fixed-X
articulation Compose, positive Adams, THEN p1 restriction. -/
noncomputable def electionRMOriginalBRMLevelSource (pointed : Bool) (bound level : Nat) : ElectionRationalCycleTable :=
  electionRMTRingGenuineRootedLevelSource bound level (electionAVSourceDualColumn pointed (electionRMOriginalBareBRMBodyDual bound))

/-- The exact p1 mask tests the ACTUAL output key, after Adams; it does
not discard unit cycles in the quotient population before substitution. -/
theorem election_RM_level_ENTIRE_literal_FIRST_input_ZERO_getter_ALL_keys
    (table : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRMTLiteralFirstInputZero table) key=
      if 1∈key then 0 else electionRationalCycleGet table key := by
  rw [electionRMTLiteralFirstInputZero]
  rw [election_rational_cycle_ENTIRE_filter_key_get table (fun word=>1∉word) key]
  by_cases unit : 1∈key
  · simp only [unit,not_true_eq_false,ite_false,ite_true]
  · simp only [unit,not_false_eq_true,ite_false,ite_true]

/-- The actual literal level output remains a genuine unique bounded
source dictionary in BOTH ordinary/protected columns, at EVERY level. -/
theorem election_RM_level_ENTIRE_actual_literal_BRM_BOTH_output_dictionaries_unique_bounded
    (pointed : Bool) (bound level : Nat) (positive : 0<level) :
    electionRationalCycleUnique (electionRMOriginalBRMLevelSource pointed bound level) ∧
      ElectionRationalCycleBounded bound (electionRMOriginalBRMLevelSource pointed bound level) := by
  have unique:=election_rational_cycle_ENTIRE_Adams_unique bound (electionRMOriginalWholeBRMSource pointed bound)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) level positive
  constructor
  · change ((List.filter _ (electionRationalCycleAdams bound (electionRMOriginalWholeBRMSource pointed bound) level)).map Prod.fst).Nodup
    exact List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique))
  · intro entry member
    have inside:=(List.mem_filter.mp member).1
    exact election_rational_cycle_ENTIRE_clean_bounded bound _ entry inside

/-- ALL positive levels and complete original cycle inventories: the real
Adams-THEN-p1 source getter is the normalized original WHOLE graph/RM
count on the exact quotient inventory, or genuine mask/divisibility/overflow
ZERO. Both independent populations and ordinary centralizers are retained. -/
theorem election_RM_level_ENTIRE_actual_literal_BRM_BOTH_columns_ALL_positive_Adams_THEN_p1_getters_ARE_FULL_original_GRAPH_counts
    (pointed : Bool) (bound level : Nat) (positive : 0<level) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMOriginalBRMLevelSource pointed bound level) (unrestrictedCycleProfileWord profile)=
      if 1∈unrestrictedCycleProfileWord profile then 0 else
        if numericCycleProfileWeight profile≤bound ∧ NumericCycleProfileDivisible profile level then
          mkRat (electionRMOriginalWholeBRMNumericSourceCount pointed (numericCycleProfileQuotient profile level positive) : Int)
            (numericCycleCentralizerFactor (numericCycleProfileQuotient profile level positive)) else 0 := by
  have sourceUnique : electionRationalCycleUnique (electionRMOriginalWholeBRMSource pointed bound):=
    election_rational_cycle_ENTIRE_compose_unique bound _ _
  change electionRationalCycleGet (electionRMTLiteralFirstInputZero
    (electionRationalCycleAdams bound (electionRMOriginalWholeBRMSource pointed bound) level)) _=_
  rw [election_RM_level_ENTIRE_literal_FIRST_input_ZERO_getter_ALL_keys]
  by_cases unit : 1∈unrestrictedCycleProfileWord profile
  · rw [ite_eq_left unit,ite_eq_left unit]
  · simp only [ite_eq_right unit]
    rw [election_rational_cycle_ENTIRE_Adams_FULL_get bound (electionRMOriginalWholeBRMSource pointed bound) sourceUnique level positive _ (ggf_profile_word_ordered profile)]
    have wordDivisible : (∀ length,length∈unrestrictedCycleProfileWord profile→level∣length) ↔ NumericCycleProfileDivisible profile level:=by
      constructor
      · intro divides length occupied
        apply divides length.val
        apply List.count_pos_iff.mp
        rw [unrestricted_profile_word_multiplicity]
        exact occupied
      · exact standalone_unlabeled_profile_word_divisible profile level
    rw [unrestricted_profile_word_weight]
    by_cases fits : numericCycleProfileWeight profile≤bound ∧ NumericCycleProfileDivisible profile level
    · have wordFits : numericCycleProfileWeight profile≤bound ∧ (∀ length,length∈unrestrictedCycleProfileWord profile→level∣length):=⟨fits.1,wordDivisible.mpr fits.2⟩
      rw [ite_eq_left wordFits,ite_eq_left fits,standalone_unlabeled_quotient_word_native profile level positive fits.2,
        election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N]
      have mass:=congrArg List.sum (election_power_sum_adams_ENTIRE_sorted_quotient_inverse level (unrestrictedCycleProfileWord profile)
        (ggf_profile_word_ordered profile) (standalone_unlabeled_profile_word_divisible profile level fits.2))
      rw [election_power_sum_adams_ENTIRE_key_weight,standalone_unlabeled_quotient_word_native profile level positive fits.2,
        unrestricted_profile_word_weight,unrestricted_profile_word_weight] at mass
      have quotientSmall : numericCycleProfileWeight (numericCycleProfileQuotient profile level positive)≤numericCycleProfileWeight profile:=by
        calc
          _=numericCycleProfileWeight (numericCycleProfileQuotient profile level positive)*1:=(Nat.mul_one _).symm
          _≤numericCycleProfileWeight (numericCycleProfileQuotient profile level positive)*level:=Nat.mul_le_mul_left _ positive
          _=numericCycleProfileWeight profile:=mass
      exact ite_eq_left (Nat.le_trans quotientSmall fits.1)
    · have wordMissing : ¬(numericCycleProfileWeight profile≤bound ∧ (∀ length,length∈unrestrictedCycleProfileWord profile→level∣length)):=by
        intro hit
        exact fits ⟨hit.1,wordDivisible.mp hit.2⟩
      rw [ite_eq_right wordMissing,ite_eq_right fits]

/-- At the actual level ONE, native extraction counts the ENTIRE original
physical graph/RM populations with the literal final p1 mask and every
cutoff/overflow case. The protected hole remains fixed and unfilled. -/
theorem election_RM_level_ENTIRE_actual_literal_BRM_BOTH_columns_level_ONE_native_INTEGER_FULL_original_PHYSICAL_GRAPH_counts_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionRMOriginalBRMLevelSource pointed bound 1)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
        if vertices.elements.length≤bound then
          (if pointed then finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩
           else finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩) else 0 := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have sourceUnique : electionRationalCycleUnique (electionRMOriginalWholeBRMSource pointed bound):=
    election_rational_cycle_ENTIRE_compose_unique bound _ _
  have sourceBounded : ElectionRationalCycleBounded bound (electionRMOriginalWholeBRMSource pointed bound):=
    election_rational_cycle_ENTIRE_compose_bounded bound _ _
  change (electionRationalCycleGet (electionRMTLiteralFirstInputZero
    (electionRationalCycleAdams bound (electionRMOriginalWholeBRMSource pointed bound) 1)) key*_).floor.toNat=
    if 1∈key then 0 else if vertices.elements.length≤bound then
      (if pointed then finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩
       else finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩) else 0
  rw [election_RM_level_ENTIRE_literal_FIRST_input_ZERO_getter_ALL_keys]
  by_cases unit : 1∈key
  · simp only [ite_eq_left unit,Rat.zero_mul]
    rfl
  · simp only [ite_eq_right unit]
    have adams:=election_rational_cycle_ENTIRE_Adams_unit_bounded_observation bound
      (electionRMOriginalWholeBRMSource pointed bound) sourceBounded
      (fun word=>if word=key then 1 else 0)
    rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_Adams_unique bound (electionRMOriginalWholeBRMSource pointed bound) sourceUnique 1 (by decide)),
      election_rational_cycle_ENTIRE_observation_actual_get _ sourceUnique] at adams
    rw [adams]
    exact election_RM_source_ENTIRE_actual_literal_WHOLE_BRM_BOTH_columns_native_INTEGER_FULL_original_GRAPH_counts_EVERY_N pointed vertices permutation bound

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- True primitive source projection follows from the same full original
physical graph count at both containing cutoffs. -/
theorem election_RM_production_ENTIRE_TRUE_P_BODY_N_plus_ONE_projection_ALL_WORDS
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionRMOriginalBarePSource residual bound)
      (electionRMOriginalTruePrimitiveBodyDual bound residual).fst := by
  by_cases allowed : residual∈[.rap,.rbp,.c,.d,.e]
  · have props (n : Nat) := election_RM_SOURCE_ENTIRE_actual_BARE_P_dictionaries_unique_ordered n residual allowed
    have positive (n : Nat) := election_RM_rooted_ENTIRE_actual_BARE_P_SOURCE_positive_keys n residual allowed
    have bounded (n : Nat) : ElectionRationalCycleBounded n (electionRMOriginalBarePSource residual n) := by
      cases residual
      all_goals first | exact election_rational_cycle_ENTIRE_clean_bounded n _ | simp at allowed
    apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
      (props bound).1 (election_rational_cycle_ENTIRE_Adams_unique bound _ (props (bound+1)).1 1 (by decide))
      (props bound).2 (election_rational_cycle_ENTIRE_Adams_ordered bound _ (props (bound+1)).2 1)
      (positive bound) (election_rational_cycle_ENTIRE_Adams_positive_keys bound _ (positive (bound+1)) 1 (by decide))
      (bounded bound) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    intro profile within
    change electionRationalCycleGet _ _=electionRationalCycleGet (electionRationalCycleAdams bound _ 1) _
    rw [election_rational_cycle_ENTIRE_Adams_FULL_get bound _ (props (bound+1)).1 1 (by decide) _ (ggf_profile_word_ordered profile),
      ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound ∧ (∀ l,l∈unrestrictedCycleProfileWord profile→1∣l) from
        ⟨by rw [unrestricted_profile_word_weight];exact within,fun l _=>Nat.one_dvd l⟩)]
    have quotient : standaloneUnlabeledQuotientWord 1 (unrestrictedCycleProfileWord profile)=unrestrictedCycleProfileWord profile := by
      simp only [standaloneUnlabeledQuotientWord,Nat.div_one]
      change sortedMassList ((unrestrictedCycleProfileWord profile).map id)=_
      rw [List.map_id]
      apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (ggf_profile_word_ordered _)
      funext l
      exact (sorted_mass_list_permutation _).count_eq l
    rw [quotient,election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N residual allowed profile bound within,
      election_RM_SOURCE_ENTIRE_original_P_BODY_numeric_count_IS_literal_BARE_P_getter_ALL_profiles_N residual allowed profile (bound+1) (by omega)]
  · cases residual
    all_goals solve | simp at allowed | intro observe;rfl

/-- Both actual whole S ports are the fixed-X articulation substitution
of their complete original body columns at the production width. -/
theorem election_RM_production_ENTIRE_ALL_S_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordDualSame (electionAVSourceGenuineSeriesDualPort bound residual)
      (electionRationalCycleCompose bound (electionRMOriginalSeriesBodyDual bound residual).fst (electionBlockTreeActualRootedArticulationSource bound),
       electionRationalCycleCompose bound (electionRMOriginalSeriesBodyDual bound residual).snd (electionBlockTreeActualRootedArticulationSource bound)) := by
  constructor
  · intro observe
    rw [electionAVSourceGenuineSeriesDualPort,electionOriginalRootedNetworkBodySourceIndex,
      election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
    have same:=election_RM_source_ENTIRE_original_native_BODY_N_projection_from_N_plus_ONE_ALL_WORDS
      (electionOriginalNumericSResidualSourceEvaluator residual)
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant residual) bound
    change electionRationalCycleObservation (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator residual)) _=_
    rw [same,electionRMOriginalSeriesBodyDual,election_rational_cycle_ENTIRE_Adams_observation]
    simp only [electionRMOriginalBareSSource,electionNetworkOriginalRootedBodySpecificationDictionary,
      Nat.mul_one,electionPowerSumAdamsKey]
    apply congrArg (electionRationalCycleObservation (electionRMTNativeIndexComponent (bound+1) (electionOriginalNumericSResidualSourceEvaluator residual)))
    funext word
    change (if word.sum≤bound then _ else 0)=(if word.sum≤bound then _ else 0)
    congr 1
    change electionRationalCycleObservation _ observe=electionRationalCycleObservation _ observe
    rw [show word.map (fun l=>l)=word by exact List.map_id word]
  · intro observe;rfl

/-- Literal snapshot primitive P is exactly the original true P source,
retaining both columns and all five nonempty residual stocks. -/
theorem election_RM_production_ENTIRE_actual_snapshot_TRUE_P_WHOLE_ports_literal_original_AST
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    (electionAVNetworkGenuineDerived bound).primitive residual=
      match residual with
      | .rap=>electionAVSourceOriginalPACycleDualCell bound
      | .rbp=>electionAVSourceOriginalPBCycleDualCell bound
      | .c=>electionAVSourceOriginalCDECycleDualCell ⟨10,by simp⟩ bound
      | .d=>electionAVSourceOriginalCDECycleDualCell ⟨12,by simp⟩ bound
      | .e=>electionAVSourceOriginalCDECycleDualCell ⟨14,by simp⟩ bound
      | _=>([],[]) := by
  have mc:=(election_AV_network_genuine_ENTIRE_rooted_MC_MD_ARE_same_genuine_MSET_marked_products bound).1
  have md:=(election_AV_network_genuine_ENTIRE_rooted_MC_MD_ARE_same_genuine_MSET_marked_products bound).2
  cases residual <;> simp [electionAVNetworkGenuineDerived,electionAVNetworkSnapshotDerived,
    electionAVNetworkSnapshotPrimitive,electionAVNetworkCycleDualOps,electionAVSourceOriginalPACycleDualCell,
    electionAVSourceOriginalPBCycleDualCell,electionAVSourceOriginalCDECycleDualCell,mc,md,
    election_AV_network_genuine_ENTIRE_rooted_C_D_series_ARE_same_genuine_stock_ports]

end ReducibleFlow.Formal
