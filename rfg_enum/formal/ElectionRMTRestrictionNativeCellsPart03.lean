module
public import EquivariantElectionSCCAssembly
public import ElectionRMTRestrictionNativeCellsPart02
import all ElectionRMTRestrictionNativeCellsPart02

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
namespace ReducibleFlow.Formal
open Classical

/-- ENTIRE all-matrix kernel on TWO independent target stocks is the exact
convolution over ALL actual invariant private selections. Both whole owner
maps, all original labels/periods/phases and the SAME rooted query bound
are retained. No product grammar or matrix-realization premise occurs. -/
theorem election_block_kernel_split_ENTIRE_WHOLE_independent_TARGETS_guarded_SOURCE_kernel_CONVOLUTION {U I J : Type}
    (vertices : FiniteListing U) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J) (bound : Nat) :
    electionBlockTreeHistogramSourceOperator vertices (sumListing firsts seconds) source (first.sum second) bound=
      ((invariantPredicateListing vertices source).elements.map (fun selected =>
        electionBlockTreeHistogramSourceOperator (subtypeListing vertices selected.val) firsts (invariantSubsetPermutation source selected) first bound*
          electionBlockTreeHistogramSourceOperator (subtypeListing vertices (fun v => ¬selected.val v)) seconds
            (invariantSubsetPermutation source (complementInvariantPredicate source selected)) second bound)).sum := by
  let owners := electionRMTAllPhaseEquivariantOwnerListing vertices (sumListing firsts seconds) source (first.sum second)
  let selected := invariantPredicateListing vertices source
  let leftOwners := fun P : InvariantPredicate source => electionRMTAllPhaseEquivariantOwnerListing
    (subtypeListing vertices P.val) firsts (invariantSubsetPermutation source P) first
  let rightOwners := fun P : InvariantPredicate source => electionRMTAllPhaseEquivariantOwnerListing
    (subtypeListing vertices (fun v => ¬P.val v)) seconds (invariantSubsetPermutation source (complementInvariantPredicate source P)) second
  let leftWeight := fun (P : InvariantPredicate source) owner => electionBlockTreeHistogramSourceWeight
    (subtypeListing vertices P.val) firsts (invariantSubsetPermutation source P) first bound
    (electionSPActualOwnerHistogramMatrix (subtypeListing vertices P.val) (invariantSubsetPermutation source P) first owner)
  let rightWeight := fun (P : InvariantPredicate source) owner => electionBlockTreeHistogramSourceWeight
    (subtypeListing vertices (fun v => ¬P.val v)) seconds (invariantSubsetPermutation source (complementInvariantPredicate source P)) second bound
    (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬P.val v))
      (invariantSubsetPermutation source (complementInvariantPredicate source P)) second owner)
  let wholeWeight := fun owner => electionBlockTreeHistogramSourceWeight vertices (sumListing firsts seconds) source (first.sum second) bound
    (electionSPActualOwnerHistogramMatrix vertices source (first.sum second) owner)
  let splitWeight := fun data : ElectionBlockIndependentSplitOwners source first second => leftWeight data.fst data.snd.fst*rightWeight data.fst data.snd.snd
  let labels := electionBlockIndependentTargetSplitOwnerLabels source first second
  have weights : ∀ owner,wholeWeight owner=splitWeight (labels.forward owner) := by
    intro owner
    exact (congrArg wholeWeight (labels.left_inverse owner)).symm.trans
      (election_block_kernel_split_ENTIRE_independent_JOIN_WHOLE_source_WEIGHT_product vertices firsts seconds source first second (labels.forward owner) bound)
  have reindex := weighted_sum_relabel owners (electionBlockIndependentSplitOwnerListing vertices firsts seconds source first second) labels wholeWeight splitWeight weights
  have sigmaSum := weighted_sigma_sum selected (fun P => productListing (leftOwners P) (rightOwners P)) splitWeight
  have terms : ∀ P : InvariantPredicate source,
      ((productListing (leftOwners P) (rightOwners P)).elements.map (fun owners => splitWeight ⟨P,owners⟩)).sum=
      electionBlockTreeHistogramSourceOperator (subtypeListing vertices P.val) firsts (invariantSubsetPermutation source P) first bound*
        electionBlockTreeHistogramSourceOperator (subtypeListing vertices (fun v => ¬P.val v)) seconds
          (invariantSubsetPermutation source (complementInvariantPredicate source P)) second bound := by
    intro P
    refine (weighted_product_separable_sum (leftOwners P) (rightOwners P) (leftWeight P) (rightWeight P)).trans ?_
    exact (congrArg (fun count => count*((rightOwners P).elements.map (rightWeight P)).sum)
      (election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator (subtypeListing vertices P.val) firsts
        (invariantSubsetPermutation source P) first bound)).trans
      (congrArg (fun count => electionBlockTreeHistogramSourceOperator (subtypeListing vertices P.val) firsts
          (invariantSubsetPermutation source P) first bound*count)
        (election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator (subtypeListing vertices (fun v => ¬P.val v)) seconds
          (invariantSubsetPermutation source (complementInvariantPredicate source P)) second bound))
  exact (election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator vertices (sumListing firsts seconds) source (first.sum second) bound).symm.trans
    (reindex.trans (sigmaSum.trans (congrArg List.sum (List.map_congr_left (fun P _ => terms P)))))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The full numeric kernel on TWO independent target-cycle inventories
is the exact private-cycle binomial convolution, at the SAME rooted bound.
Every matrix/phase/source column and every empty boundary is retained. -/
theorem election_block_kernel_split_ENTIRE_numeric_WHOLE_TARGET_sum_PRIVATE_cycle_BINOMIAL_convolution
    (bound : Nat) (privateProfile first second : NumericCycleProfile) :
    electionBlockTreeNumericHistogramSourceOperator bound privateProfile (numericCycleProfileSum first second)=
      ((numericCycleSelectionVectorListing privateProfile).elements.map (fun selected => electionRMTSupportCycleBinomial privateProfile selected*
        (electionBlockTreeNumericHistogramSourceOperator bound (numericCycleSelectedProfile privateProfile selected) first*
          electionBlockTreeNumericHistogramSourceOperator bound (numericCycleRemainderProfile privateProfile selected) second))).sum := by
  let vertices := numericCycleProfileVertexListing privateProfile
  let source := numericCycleProfilePermutation privateProfile
  let firsts := numericCycleProfileVertexListing first
  let seconds := numericCycleProfileVertexListing second
  let leftTarget := numericCycleProfilePermutation first
  let rightTarget := numericCycleProfilePermutation second
  have targets : PermutationOrbitInventory (sumListing firsts seconds) (leftTarget.sum rightTarget)=(numericCycleProfileSum first second).multiplicity := by
    funext length
    rw [sum_permutation_orbit_inventory,congrFun (numeric_cycle_profile_permutation_inventory first) length,
      congrFun (numeric_cycle_profile_permutation_inventory second) length]
    rfl
  have wholeModel := election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles vertices (sumListing firsts seconds)
    source (leftTarget.sum rightTarget) bound privateProfile (numericCycleProfileSum first second) (numeric_cycle_profile_permutation_inventory privateProfile) targets
  have actual := election_block_kernel_split_ENTIRE_WHOLE_independent_TARGETS_guarded_SOURCE_kernel_CONVOLUTION vertices firsts seconds source leftTarget rightTarget bound
  let weight := fun selected remainder => electionBlockTreeNumericHistogramSourceOperator bound selected first*
    electionBlockTreeNumericHistogramSourceOperator bound remainder second
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d selected remainder
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator bound c second)
      (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant bound a b first first selected rfl)).trans
      (congrArg (fun count => electionBlockTreeNumericHistogramSourceOperator bound b first*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant bound c d second second remainder rfl))
  have rows : ((invariantPredicateListing vertices source).elements.map (fun selected =>
      electionBlockTreeHistogramSourceOperator (subtypeListing vertices selected.val) firsts (invariantSubsetPermutation source selected) leftTarget bound*
        electionBlockTreeHistogramSourceOperator (subtypeListing vertices (fun v => ¬selected.val v)) seconds
          (invariantSubsetPermutation source (complementInvariantPredicate source selected)) rightTarget bound)).sum=
      ((invariantPredicateListing vertices source).elements.map (fun selected => weight (actualMarkedNumericProfile vertices source selected)
        (actualUnmarkedNumericProfile vertices source selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have left := election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles
      (subtypeListing vertices selected.val) firsts (invariantSubsetPermutation source selected) leftTarget bound
      (actualMarkedNumericProfile vertices source selected) first rfl (numeric_cycle_profile_permutation_inventory first)
    have right := election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles
      (subtypeListing vertices (fun v => ¬selected.val v)) seconds
      (invariantSubsetPermutation source (complementInvariantPredicate source selected)) rightTarget bound
      (actualUnmarkedNumericProfile vertices source selected) second rfl (numeric_cycle_profile_permutation_inventory second)
    exact (congrArg (fun count => count*electionBlockTreeHistogramSourceOperator (subtypeListing vertices (fun v => ¬selected.val v)) seconds
      (invariantSubsetPermutation source (complementInvariantPredicate source selected)) rightTarget bound) left).trans
      (congrArg (fun count => electionBlockTreeNumericHistogramSourceOperator bound (actualMarkedNumericProfile vertices source selected) first*count) right)
  exact wholeModel.symm.trans (actual.trans (rows.trans
    (election_block_cycle_profiles_ENTIRE_actual_selection_ANY_numeric_profile_NAT_binomial_SUM vertices source privateProfile
      (numeric_cycle_profile_permutation_inventory privateProfile) weight invariant)))

/-- ENTIRE normalized kernel multiplication is exactly the ALL-cycle
Cauchy convolution, with BOTH private centralizers cancelling the complete
binomial multiplicity. No product/source-loop correctness is assumed. -/
theorem election_block_kernel_split_ENTIRE_WHOLE_normalized_TARGET_sum_IS_full_CAUCHY_product
    (bound : Nat) (privateProfile first second : NumericCycleProfile) :
    electionBlockTreeNormalizedPrivateSourceKernel bound privateProfile (numericCycleProfileSum first second)=
      ((numericCycleSelectionVectorListing privateProfile).elements.map (fun selected =>
        electionBlockTreeNormalizedPrivateSourceKernel bound (numericCycleSelectedProfile privateProfile selected) first*
          electionBlockTreeNormalizedPrivateSourceKernel bound (numericCycleRemainderProfile privateProfile selected) second)).sum := by
  unfold electionBlockTreeNormalizedPrivateSourceKernel
  rw [election_block_kernel_split_ENTIRE_numeric_WHOLE_TARGET_sum_PRIVATE_cycle_BINOMIAL_convolution,
    ←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive privateProfile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell privateProfile selected
    (electionBlockTreeNumericHistogramSourceOperator bound (numericCycleSelectedProfile privateProfile selected) first : Int)
    (electionBlockTreeNumericHistogramSourceOperator bound (numericCycleRemainderProfile privateProfile selected) second : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,Int.natCast_mul,Int.mul_assoc] using cell

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Full normalized private kernel is invariant under BOTH exact inventories,
including complete private centralizers and arbitrary unused profile bounds. -/
theorem election_block_kernel_product_ENTIRE_normalized_kernel_TWO_inventory_invariant
    (bound : Nat) (privateFirst privateSecond baseFirst baseSecond : NumericCycleProfile)
    (privateInventory : privateFirst.multiplicity=privateSecond.multiplicity) (baseInventory : baseFirst.multiplicity=baseSecond.multiplicity) :
    electionBlockTreeNormalizedPrivateSourceKernel bound privateFirst baseFirst=electionBlockTreeNormalizedPrivateSourceKernel bound privateSecond baseSecond := by
  unfold electionBlockTreeNormalizedPrivateSourceKernel
  rw [election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant bound privateFirst privateSecond baseFirst baseSecond privateInventory baseInventory,
    numeric_centralizer_factor_profile_invariant privateFirst privateSecond privateInventory]

/-- The actual finite cyclic atom has EXACTLY the literal singleton word's
complete cycle inventory. No period or orbit-count premise is supplied. -/
theorem election_block_kernel_product_ENTIRE_cyclic_atom_inventory_IS_singleton_word (period : Nat) (positive : 0<period) :
    PermutationOrbitInventory (finListing period) (cyclicPermutation period positive)=(fun length => [period].count length) := by
  funext length
  have reindex := weighted_sum_relabel (permutationOrbitListing (finListing period) (cyclicPermutation period positive)) unitListing
    (electionBlockCyclicOrbitUnitLabels period positive)
    (fun orbit => if PermutationOrbitLength (finListing period) (cyclicPermutation period positive) orbit=length then 1 else 0)
    (fun _ => if period=length then 1 else 0) (by
      intro orbit
      rw [finite_orbit_length_eq_period,election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD])
  refine reindex.trans ?_
  change (if period=length then 1 else 0)+0=[period].count length
  by_cases same : period=length
  · subst length
    simp
  · simp [same]

/-- Complete EMPTY target kernel has exactly the actual source ONE getter.
It admits an owner only for the genuine empty private population. -/
theorem election_block_kernel_product_ENTIRE_EMPTY_target_kernel_IS_actual_ONE_getter
    (bound : Nat) (profile : NumericCycleProfile)
    (positive : ∀ length,length∈([] : List Nat)→0<length) :
    electionBlockTreeNormalizedPrivateSourceKernel bound profile (standaloneUnlabeledWordProfile [] positive)=
      electionRationalCycleGet electionRationalCycleOne (unrestrictedCycleProfileWord profile) := by
  let vertices := numericCycleProfileVertexListing profile
  let source := numericCycleProfilePermutation profile
  let target := LabelIso.identity (Fin 0)
  let owners := electionRMTAllPhaseEquivariantOwnerListing vertices (finListing 0) source target
  let weight := fun owner : ElectionSPActualEquivariantFunction source target =>
    electionBlockTreeHistogramSourceWeight vertices (finListing 0) source target bound (electionSPActualOwnerHistogramMatrix vertices source target owner)
  have targetInventory : PermutationOrbitInventory (finListing 0) target=(standaloneUnlabeledWordProfile [] positive).multiplicity := by funext length;rfl
  have model := election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles vertices (finListing 0) source target bound
    profile (standaloneUnlabeledWordProfile [] positive) (numeric_cycle_profile_permutation_inventory profile) targetInventory
  have whole := election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator vertices (finListing 0) source target bound
  have scalar : electionBlockTreeHistogramSourceOperator vertices (finListing 0) source target bound=
      if numericCycleProfileWeight profile=0 then 1 else 0 := by
    by_cases empty : numericCycleProfileWeight profile=0
    · rw [ite_eq_left empty]
      have noVertex : ∀ v : NumericCycleProfileVertex profile,False := by
        intro v
        have member := vertices.complete v
        have none := List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans empty)
        rw [none] at member
        exact List.not_mem_nil member
      let reference : ElectionSPActualEquivariantFunction source target := ⟨fun v => False.elim (noVertex v),fun v => False.elim (noVertex v)⟩
      let labels : LabelIso (ElectionSPActualEquivariantFunction source target) Unit := {
        forward _ := ()
        backward _ := reference
        left_inverse owner := Subtype.ext (funext (fun v => False.elim (noVertex v)))
        right_inverse value := by cases value;rfl }
      have sums := weighted_sum_relabel owners unitListing labels weight (fun _ => 1) (fun _ => rfl)
      exact whole.symm.trans (sums.trans (by rfl))
    · rw [ite_eq_right empty]
      have present : Nonempty (NumericCycleProfileVertex profile) := by
        cases same : vertices.elements with
        | nil =>
          have zero : numericCycleProfileWeight profile=0 := (numeric_cycle_profile_vertex_weight profile).symm.trans (by change vertices.elements.length=0;rw [same];rfl)
          exact False.elim (empty zero)
        | cons v rest => exact ⟨v⟩
      obtain ⟨v⟩ := present
      have none : owners.elements=[] := finite_listing_empty owners (fun owner => Fin.elim0 (owner.val v))
      exact whole.symm.trans (by change (owners.elements.map weight).sum=0;rw [none];rfl)
  unfold electionBlockTreeNormalizedPrivateSourceKernel
  rw [←model,scalar,election_rational_cycle_ENTIRE_one_numeric_profile_get]
  by_cases empty : numericCycleProfileWeight profile=0
  · have noCycles : numericCycleProfileCycleCount profile=0 := by
      apply Classical.byContradiction
      intro existsCycle
      have present := numeric_nonempty_profile_weight_positive profile existsCycle
      omega
    have noInventory := election_block_adams_ENTIRE_ZERO_cycle_count_ALL_inventory_ZERO profile noCycles
    rw [ite_eq_left empty,ite_eq_left empty,election_block_adams_ENTIRE_ZERO_inventory_centralizer_ONE profile noInventory,mk_rat_integer]
    rfl
  · rw [ite_eq_right empty,ite_eq_right empty,Int.natCast_zero,Rat.zero_mkRat]

/-- Full normalized kernel at the actual SINGLE cyclic inventory is the
actual sparse Adams getter, with INDEPENDENT product and rooted query bounds. -/
theorem election_block_kernel_product_ENTIRE_singleton_numeric_kernel_IS_actual_ADAMS
    (length productBound rootedBound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤productBound) :
    electionBlockTreeNormalizedPrivateSourceKernel rootedBound profile
      (actualPermutationNumericProfile (finListing (length+1)) (cyclicPermutation (length+1) (Nat.zero_lt_succ length)))=
      electionRationalCycleGet (electionRationalCycleAdams productBound (electionRationalCycleAllValidRootedResult rootedBound) (length+1))
        (unrestrictedCycleProfileWord profile) := by
  let vertices := numericCycleProfileVertexListing profile
  let source := numericCycleProfilePermutation profile
  have model := election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles vertices (finListing (length+1)) source
    (cyclicPermutation (length+1) (Nat.zero_lt_succ length)) rootedBound profile
    (actualPermutationNumericProfile (finListing (length+1)) (cyclicPermutation (length+1) (Nat.zero_lt_succ length)))
    (numeric_cycle_profile_permutation_inventory profile) rfl
  unfold electionBlockTreeNormalizedPrivateSourceKernel
  rw [←model]
  exact election_block_adams_ENTIRE_cyclic_WHOLE_guarded_MATRIX_SOURCE_kernel_IS_ACTUAL_literal_ADAMS_getter
    vertices source profile (numeric_cycle_profile_permutation_inventory profile) length productBound rootedBound bounded

/-- Finite cycle words support induction by their literal last factor. -/
theorem election_block_kernel_product_ENTIRE_finite_word_snoc_induction (word : List Nat) {P : List Nat→Prop}
    (empty : P []) (append : ∀ stem period,P stem→P (stem++[period])) : P word := by
  have reversed : ∀ values : List Nat,P values.reverse := by
    intro values
    induction values with
    | nil => exact empty
    | cons period stem ih =>
      rw [List.reverse_cons]
      exact append _ _ ih
  have whole := reversed word.reverse
  simpa only [List.reverse_reverse] using whole

/-- ENTIRE repeated target-orbit kernel equals the ACTUAL original prefix
product loop on EVERY complete positive target cycle word. All independent
physical cycles, phase guards, source columns and BOTH cutoffs are retained.
The product law is derived from BOTH original owner maps, never assumed. -/
theorem election_block_kernel_product_ENTIRE_ALL_target_words_WHOLE_guarded_kernel_IS_ACTUAL_prefix_loop
    (productBound rootedBound : Nat) : ∀ (word : List Nat) (positive : ∀ length,length∈word→0<length)
      (profile : NumericCycleProfile),numericCycleProfileWeight profile≤productBound→
    electionBlockTreeNormalizedPrivateSourceKernel rootedBound profile (standaloneUnlabeledWordProfile word positive)=
      electionRationalCycleGet (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound) word)
        (unrestrictedCycleProfileWord profile) := by
  intro word
  induction word using election_block_kernel_product_ENTIRE_finite_word_snoc_induction with
  | empty =>
    intro positive profile bounded
    exact election_block_kernel_product_ENTIRE_EMPTY_target_kernel_IS_actual_ONE_getter rootedBound profile positive
  | append stem period ih =>
    intro positive profile bounded
    have periodPositive : 0<period := positive period (List.mem_append.mpr (Or.inr (by simp)))
    have stemPositive : ∀ length,length∈stem→0<length := fun length member => positive length (List.mem_append_left [period] member)
    cases period with
    | zero => exact False.elim (Nat.lt_irrefl 0 periodPositive)
    | succ length =>
      let stemProfile := standaloneUnlabeledWordProfile stem stemPositive
      let atomProfile := actualPermutationNumericProfile (finListing (length+1)) (cyclicPermutation (length+1) (Nat.zero_lt_succ length))
      have splitInventory : (standaloneUnlabeledWordProfile (stem++[length+1]) positive).multiplicity=
          (numericCycleProfileSum stemProfile atomProfile).multiplicity := by
        funext size
        change (stem++[length+1]).count size=stem.count size+PermutationOrbitInventory (finListing (length+1)) (cyclicPermutation (length+1) (Nat.zero_lt_succ length)) size
        rw [List.count_append,congrFun (election_block_kernel_product_ENTIRE_cyclic_atom_inventory_IS_singleton_word (length+1) (Nat.zero_lt_succ length)) size]
      have start := election_block_kernel_product_ENTIRE_normalized_kernel_TWO_inventory_invariant rootedBound profile profile _
        (numericCycleProfileSum stemProfile atomProfile) rfl splitInventory
      have convolution := election_block_kernel_split_ENTIRE_WHOLE_normalized_TARGET_sum_IS_full_CAUCHY_product rootedBound profile stemProfile atomProfile
      have entries : ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
          electionBlockTreeNormalizedPrivateSourceKernel rootedBound (numericCycleSelectedProfile profile selected) stemProfile*
            electionBlockTreeNormalizedPrivateSourceKernel rootedBound (numericCycleRemainderProfile profile selected) atomProfile)).sum=
          ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
            electionRationalCycleGet (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound) stem)
              (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*
            electionRationalCycleGet (electionRationalCycleAdams productBound (electionRationalCycleAllValidRootedResult rootedBound) (length+1))
              (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro selected _
        rw [ih stemPositive _ (Nat.le_trans (numeric_selected_profile_weight_le profile selected) bounded),
          election_block_kernel_product_ENTIRE_singleton_numeric_kernel_IS_actual_ADAMS length productBound rootedBound _
            (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) bounded)]
      have rootedUnique : electionRationalCycleUnique (electionRationalCycleAllValidRootedResult rootedBound) := election_rational_cycle_ENTIRE_compose_unique _ _ _
      have rootedOrdered : ElectionRationalCycleOrdered (electionRationalCycleAllValidRootedResult rootedBound) := election_rational_cycle_ENTIRE_compose_ordered _ _ _
      have firstOrdered : ElectionRationalCycleOrdered
          (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound) stem) :=
        election_rational_cycle_ENTIRE_prefix_run_ordered _ _ _ _ election_rational_cycle_ENTIRE_one_ordered
      have firstUnique : electionRationalCycleUnique
          (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound) stem) :=
        election_rational_cycle_ENTIRE_prefix_run_unique _ _ _ _ election_rational_cycle_ENTIRE_one_unique
      have secondOrdered := election_rational_cycle_ENTIRE_Adams_ordered productBound _ rootedOrdered (length+1)
      have secondUnique := election_rational_cycle_ENTIRE_Adams_unique productBound _ rootedUnique (length+1) (Nat.zero_lt_succ length)
      have multiply := election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get productBound _ _ firstOrdered secondOrdered firstUnique secondUnique profile bounded
      rw [election_full_profile_ENTIRE_rational_selection_sum_listing] at multiply
      rw [←election_rational_cycle_ENTIRE_source_prefix_product_last] at multiply
      exact start.trans (convolution.trans (entries.trans multiply.symm))

/-- ENTIRE kernel for EVERY independent target inventory is the ACTUAL
complete repeated prefix product. Original cycle multiplicities and arbitrary
unused bounds in BOTH populations survive the finite word induction. -/
theorem election_block_kernel_product_ENTIRE_ALL_target_profiles_WHOLE_guarded_kernel_IS_ACTUAL_prefix_getter
    (productBound rootedBound : Nat) (privateProfile base : NumericCycleProfile)
    (bounded : numericCycleProfileWeight privateProfile≤productBound) :
    electionBlockTreeNormalizedPrivateSourceKernel rootedBound privateProfile base=
      electionRationalCycleGet (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound)
        (unrestrictedCycleProfileWord base)) (unrestrictedCycleProfileWord privateProfile) := by
  have profiles : (standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord base) (unrestricted_profile_word_positive base)).multiplicity=base.multiplicity :=
    funext (unrestricted_profile_word_multiplicity base)
  exact (election_block_kernel_product_ENTIRE_normalized_kernel_TWO_inventory_invariant rootedBound privateProfile privateProfile base
    (standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord base) (unrestricted_profile_word_positive base)) rfl profiles.symm).trans
    (election_block_kernel_product_ENTIRE_ALL_target_words_WHOLE_guarded_kernel_IS_ACTUAL_prefix_loop productBound rootedBound
      (unrestrictedCycleProfileWord base) (unrestricted_profile_word_positive base) privateProfile bounded)

/-- ENTIRE original private allocation/all-matrix source kernel on ANY two
actual physical permutation populations equals the ACTUAL repeated prefix
getter, with BOTH numeric inventory interfaces and INDEPENDENT cutoffs. -/
theorem election_block_kernel_product_ENTIRE_ALL_actual_populations_WHOLE_guarded_source_kernel_IS_ACTUAL_prefix_getter {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I)
    (privateProfile base : NumericCycleProfile)
    (privateInventory : PermutationOrbitInventory vertices source=privateProfile.multiplicity)
    (baseInventory : PermutationOrbitInventory bases target=base.multiplicity)
    (productBound rootedBound : Nat) (bounded : numericCycleProfileWeight privateProfile≤productBound) :
    mkRat (electionBlockTreeHistogramSourceOperator vertices bases source target rootedBound : Int)
      (numericCycleCentralizerFactor privateProfile)=
      electionRationalCycleGet (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound)
        (unrestrictedCycleProfileWord base)) (unrestrictedCycleProfileWord privateProfile) :=
  (congrArg (fun count : Nat => mkRat (count : Int) (numericCycleCentralizerFactor privateProfile))
    (election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles vertices bases source target rootedBound
      privateProfile base privateInventory baseInventory)).trans
    (election_block_kernel_product_ENTIRE_ALL_target_profiles_WHOLE_guarded_kernel_IS_ACTUAL_prefix_getter productBound rootedBound privateProfile base bounded)

/-- The complete ACTUAL selected-base physical source allocation kernel is
the original repeated F(C) prefix-product getter at EVERY original frame,
including empty/invalid bases. All private labels/periods/phase guards remain;
no zero-factor short circuit or assumed product grammar is needed. -/
theorem election_block_kernel_product_ENTIRE_EVERY_actual_selected_BASE_source_kernel_IS_ACTUAL_WHOLE_prefix_loop {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation) :
    mkRat (electionBlockTreeSelectedHistogramSourceOperator vertices permutation base : Int)
      (numericCycleCentralizerFactor (actualUnmarkedNumericProfile vertices permutation base))=
      electionRationalCycleGet (electionRationalCyclePrefixProduct vertices.elements.length
        (electionRationalCycleAllValidRootedResult (vertices.elements.length-1))
        (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation base)))
        (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation base)) := by
  have split := actual_marked_pair_numeric_weight vertices permutation base
  have bounded : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation base)≤vertices.elements.length := by omega
  have model := election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_independent_source_operator vertices permutation base
  exact (congrArg (fun count : Nat => mkRat (count : Int) (numericCycleCentralizerFactor (actualUnmarkedNumericProfile vertices permutation base))) model).trans
    (election_block_kernel_product_ENTIRE_ALL_actual_populations_WHOLE_guarded_source_kernel_IS_ACTUAL_prefix_getter
      (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
      (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)
      (actualUnmarkedNumericProfile vertices permutation base) (actualMarkedNumericProfile vertices permutation base) rfl rfl
      vertices.elements.length (vertices.elements.length-1) bounded)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual truncated sparse product permits regrouping ALL four
independent operands in every observation, including cutoff zeros. -/
theorem election_block_substitution_ENTIRE_sparse_product_FOUR_operand_shuffle (bound : Nat)
    (a b c d : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleMul bound a b) (electionRationalCycleMul bound c d)) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleMul bound a c) (electionRationalCycleMul bound b d)) observe := by
  have middle : ∀ obs,electionRationalCycleObservation (electionRationalCycleMul bound b (electionRationalCycleMul bound c d)) obs=
      electionRationalCycleObservation (electionRationalCycleMul bound c (electionRationalCycleMul bound b d)) obs := by
    intro obs
    exact (election_rational_cycle_ENTIRE_mul_assoc_observation bound b c d obs).symm.trans
      ((election_rational_cycle_ENTIRE_mul_left_observation_congr bound (electionRationalCycleMul bound b c) (electionRationalCycleMul bound c b) d
        (fun ob => election_rational_cycle_ENTIRE_mul_comm_observation bound b c ob) obs).trans
        (election_rational_cycle_ENTIRE_mul_assoc_observation bound c b d obs))
  exact (election_rational_cycle_ENTIRE_mul_assoc_observation bound a b (electionRationalCycleMul bound c d) observe).trans
    ((election_rational_cycle_ENTIRE_mul_right_observation_congr bound a _ _ middle observe).trans
      (election_rational_cycle_ENTIRE_mul_assoc_observation bound a c (electionRationalCycleMul bound b d) observe).symm)

/-- The ENTIRE literal repeated prefix of an actual product inner input
factors into both whole prefixes. Every original repeated Adams period,
intermediate cutoff and source get-plus collision is retained. -/
theorem election_block_substitution_ENTIRE_actual_prefix_PRODUCT_inner_factorization (bound : Nat)
    (first second : ElectionRationalCycleTable) : ∀ (word : List Nat),
      (∀ period,period∈word→0<period)→∀ observe : List Nat→Rat,
    electionRationalCycleObservation (electionRationalCyclePrefixProduct bound (electionRationalCycleMul bound first second) word) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound
        (electionRationalCyclePrefixProduct bound first word) (electionRationalCyclePrefixProduct bound second word)) observe := by
  intro word
  induction word using election_block_kernel_product_ENTIRE_finite_word_snoc_induction with
  | empty =>
    intro positive observe
    exact (election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound electionRationalCycleOne
      (election_rational_cycle_ENTIRE_one_bounded bound) election_rational_cycle_ENTIRE_one_ordered observe).symm
  | append stem period ih =>
    intro positive observe
    have stemPositive : ∀ p,p∈stem→0<p := fun p member => positive p (List.mem_append_left [period] member)
    have periodPositive : 0<period := positive period (List.mem_append.mpr (Or.inr (by simp)))
    simp only [election_rational_cycle_ENTIRE_source_prefix_product_last]
    refine (election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _ _ (ih stemPositive) observe).trans ?_
    refine (election_rational_cycle_ENTIRE_mul_right_observation_congr bound _ _ _
      (fun obs => election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound first second period periodPositive obs) observe).trans ?_
    exact election_block_substitution_ENTIRE_sparse_product_FOUR_operand_shuffle bound _ _ _ _ observe

/-- The actual Adams image of literal X has ONE physical period monomial,
with its genuine source cutoff, for every observation. -/
theorem election_block_substitution_ENTIRE_actual_ADAMS_X_monomial (bound period : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleAdams bound electionRationalCycleX period) observe=
      if period≤bound then observe [period] else 0 := by
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  change 1*(if (1+0)*period≤bound then observe [1*period] else 0)+0=_
  rw [Nat.add_zero,Nat.one_mul,Rat.one_mul,Rat.add_zero]

/-- Every actual X-prefix retains EXACTLY the full original base monomial;
empty initialization and out-of-bound target words have their actual values. -/
theorem election_block_substitution_ENTIRE_actual_X_PREFIX_is_WHOLE_base_monomial (bound : Nat) :
    ∀ (word : List Nat) (observe : List Nat→Rat),
    electionRationalCycleObservation (electionRationalCyclePrefixProduct bound electionRationalCycleX word) observe=
      if word.sum≤bound then observe (sortedMassList word) else 0 := by
  intro word
  induction word using election_block_kernel_product_ENTIRE_finite_word_snoc_induction with
  | empty =>
    intro observe
    have emptyKey : sortedMassList ([] : List Nat)=[] := List.length_eq_zero_iff.mp (sorted_mass_list_length [])
    rw [emptyKey]
    change 1*observe []+0=if 0≤bound then observe [] else 0
    rw [Rat.one_mul,Rat.add_zero,ite_eq_left (Nat.zero_le bound)]
  | append stem period ih =>
    intro observe
    rw [election_rational_cycle_ENTIRE_source_prefix_product_last,election_rational_cycle_ENTIRE_mul_observation,ih]
    rw [election_block_substitution_ENTIRE_actual_ADAMS_X_monomial]
    have key : sortedMassList (sortedMassList stem++[period])=sortedMassList (stem++[period]) := by
      apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
      funext size
      simp only [(sorted_mass_list_permutation _).count_eq,List.count_append]
    simp only [sorted_mass_list_total,List.sum_cons,List.sum_nil,Nat.add_zero,List.sum_append,key]
    by_cases total : stem.sum+period≤bound
    · have left : stem.sum≤bound := by omega
      have right : period≤bound := by omega
      rw [ite_eq_left left,ite_eq_left right,ite_eq_left total]
    · simp only [ite_eq_right total,ite_self]

/-- The COMPLETE actual rooted-articulation inner source input p1*R,
using the literal X dictionary and the actual complete F(C) result. -/
def electionBlockTreeActualRootedArticulationSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX (electionRationalCycleAllValidRootedResult (bound-1))

/-- The ENTIRE actual articulation prefix carries the exact original base
monomial and the complete private rooted-source prefix, with every sorted
key, repetition and guard. The factorization is derived from source loops. -/
theorem election_block_substitution_ENTIRE_actual_ARTICULATION_prefix_WHOLE_base_SHIFT (bound : Nat)
    (word : List Nat) (positive : ∀ period,period∈word→0<period) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word) observe=
      if word.sum≤bound then electionRationalCycleObservation
        (electionRationalCyclePrefixProduct bound (electionRationalCycleAllValidRootedResult (bound-1)) word)
        (fun privateWord => if word.sum+privateWord.sum≤bound then observe (sortedMassList (word++privateWord)) else 0) else 0 := by
  unfold electionBlockTreeActualRootedArticulationSource
  rw [election_block_substitution_ENTIRE_actual_prefix_PRODUCT_inner_factorization bound electionRationalCycleX _ word positive,
    election_rational_cycle_ENTIRE_mul_observation,election_block_substitution_ENTIRE_actual_X_PREFIX_is_WHOLE_base_monomial]
  by_cases within : word.sum≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    apply congrArg (electionRationalCycleObservation _)
    funext privateWord
    have key : sortedMassList (sortedMassList word++privateWord)=sortedMassList (word++privateWord) := by
      apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
      funext size
      simp only [(sorted_mass_list_permutation _).count_eq,List.count_append]
    rw [sorted_mass_list_total,key]
  · rw [ite_eq_right within,ite_eq_right within]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A complete base selection and a sorted private key assemble the whole
original cycle word EXACTLY when the private key is its complete complement. -/
theorem election_block_substitution_ENTIRE_selected_BASE_key_IFF_complete_original_COMPLEMENT
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) (key : List Nat)
    (ordered : key.Pairwise (· ≤ ·)) :
    sortedMassList (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected)++key)=unrestrictedCycleProfileWord profile↔
      key=unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected) := by
  constructor
  · intro same
    apply election_sorted_words_ENTIRE_count_injective key _ ordered (ggf_profile_word_ordered _)
    funext length
    have counts := congrArg (fun word : List Nat => word.count length) same
    rw [(sorted_mass_list_permutation _).count_eq,List.count_append,unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity] at counts
    rw [unrestricted_profile_word_multiplicity]
    have split := numeric_selection_profile_multiplicity_split profile selected length
    omega
  · intro same
    rw [same]
    apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (ggf_profile_word_ordered _)
    funext length
    rw [(sorted_mass_list_permutation _).count_eq,List.count_append,unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity,unrestricted_profile_word_multiplicity]
    exact numeric_selection_profile_multiplicity_split profile selected length

/-- EVERY original base-selection getter of the ACTUAL articulation prefix
is the COMPLETE actual rooted-source prefix getter on the private complement.
The full original cutoff is derived; no desired grammar/product is assumed. -/
theorem election_block_substitution_ENTIRE_ACTUAL_articulation_prefix_selected_BASE_FULL_complement_get
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound)
    (selected : NumericCycleSelectionVector profile) :
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound)
      (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionRationalCycleAllValidRootedResult (bound-1))
        (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected)))
        (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)) := by
  let base := numericCycleSelectedProfile profile selected
  let privateProfile := numericCycleRemainderProfile profile selected
  let table := electionRationalCyclePrefixProduct bound (electionRationalCycleAllValidRootedResult (bound-1)) (unrestrictedCycleProfileWord base)
  let observe := fun key => if key=unrestrictedCycleProfileWord profile then (1 : Rat) else 0
  have baseBound : (unrestrictedCycleProfileWord base).sum≤bound := by
    rw [unrestricted_profile_word_weight]
    exact Nat.le_trans (numeric_selected_profile_weight_le profile selected) bounded
  have combinedBound : (unrestrictedCycleProfileWord base).sum+(unrestrictedCycleProfileWord privateProfile).sum≤bound := by
    rw [unrestricted_profile_word_weight,unrestricted_profile_word_weight]
    exact (numeric_selection_profile_weight_split profile selected).symm ▸ bounded
  have originalUnique : electionRationalCycleUnique (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound)
      (unrestrictedCycleProfileWord base)) := election_rational_cycle_ENTIRE_prefix_run_unique _ _ _ _ election_rational_cycle_ENTIRE_one_unique
  have tableUnique : electionRationalCycleUnique table := election_rational_cycle_ENTIRE_prefix_run_unique _ _ _ _ election_rational_cycle_ENTIRE_one_unique
  have tableOrdered : ElectionRationalCycleOrdered table := election_rational_cycle_ENTIRE_prefix_run_ordered _ _ _ _ election_rational_cycle_ENTIRE_one_ordered
  have shift := election_block_substitution_ENTIRE_actual_ARTICULATION_prefix_WHOLE_base_SHIFT bound (unrestrictedCycleProfileWord base)
    (unrestricted_profile_word_positive base) observe
  rw [ite_eq_left baseBound] at shift
  have values : electionRationalCycleObservation table (fun key =>
      if (unrestrictedCycleProfileWord base).sum+key.sum≤bound then observe (sortedMassList (unrestrictedCycleProfileWord base++key)) else 0)=
      electionRationalCycleObservation table (fun key => if key=unrestrictedCycleProfileWord privateProfile then 1 else 0) := by
    unfold electionRationalCycleObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    apply congrArg (fun value : Rat => entry.snd*value)
    have matching := election_block_substitution_ENTIRE_selected_BASE_key_IFF_complete_original_COMPLEMENT profile selected entry.fst (tableOrdered entry member)
    by_cases same : entry.fst=unrestrictedCycleProfileWord privateProfile
    · have complete := matching.mpr same
      change (if (unrestrictedCycleProfileWord base).sum+entry.fst.sum≤bound then
        (if sortedMassList (unrestrictedCycleProfileWord base++entry.fst)=unrestrictedCycleProfileWord profile then 1 else 0) else 0)=
        (if entry.fst=unrestrictedCycleProfileWord privateProfile then 1 else 0)
      have allBound : (unrestrictedCycleProfileWord base).sum+entry.fst.sum≤bound := same.symm ▸ combinedBound
      rw [ite_eq_left allBound,ite_eq_left complete,ite_eq_left same]
    · have absent : sortedMassList (unrestrictedCycleProfileWord base++entry.fst)≠unrestrictedCycleProfileWord profile := fun yes => same (matching.mp yes)
      change (if (unrestrictedCycleProfileWord base).sum+entry.fst.sum≤bound then
        (if sortedMassList (unrestrictedCycleProfileWord base++entry.fst)=unrestrictedCycleProfileWord profile then 1 else 0) else 0)=_
      simp only [ite_eq_right absent,ite_eq_right same,ite_self]
  exact (election_rational_cycle_ENTIRE_observation_actual_get _ originalUnique _).symm.trans
    (shift.trans (values.trans (election_rational_cycle_ENTIRE_observation_actual_get table tableUnique _)))

/-- A base requiring MORE of one original cycle length has no contribution
in the actual articulation prefix. This is a genuine whole-getter zero,
including word/cutoff/phase/default cases, not an assumed support filter. -/
theorem election_block_substitution_ENTIRE_ACTUAL_articulation_prefix_MISSING_original_BASE_cycles_ZERO
    (bound : Nat) (profile : NumericCycleProfile) (word : List Nat)
    (positive : ∀ period,period∈word→0<period) (missing : ∃ length,profile.multiplicity length<word.count length) :
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)=0 := by
  let observe := fun key => if key=unrestrictedCycleProfileWord profile then (1 : Rat) else 0
  have unique : electionRationalCycleUnique (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word) :=
    election_rational_cycle_ENTIRE_prefix_run_unique _ _ _ _ election_rational_cycle_ENTIRE_one_unique
  have shift := election_block_substitution_ENTIRE_actual_ARTICULATION_prefix_WHOLE_base_SHIFT bound word positive observe
  have absent : ∀ key,sortedMassList (word++key)≠unrestrictedCycleProfileWord profile := by
    intro key same
    obtain ⟨length,tooMany⟩ := missing
    have counts := congrArg (fun values : List Nat => values.count length) same
    rw [(sorted_mass_list_permutation _).count_eq,List.count_append,unrestricted_profile_word_multiplicity] at counts
    omega
  have zeros : (fun key => if word.sum+key.sum≤bound then observe (sortedMassList (word++key)) else 0)=(fun _ => (0 : Rat)) := by
    funext key
    change (if word.sum+key.sum≤bound then (if sortedMassList (word++key)=unrestrictedCycleProfileWord profile then 1 else 0) else 0)=0
    simp only [ite_eq_right (absent key),ite_self]
  rw [zeros,election_rational_cycle_ENTIRE_observation_zero,ite_self] at shift
  exact (election_rational_cycle_ENTIRE_observation_actual_get _ unique _).symm.trans shift

/-- The entire selected-base ACTUAL articulation prefix getter equals its
independently counted normalized all-matrix/private allocation kernel. -/
theorem election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound)
    (selected : NumericCycleSelectionVector profile) :
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound)
      (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile)=
      electionBlockTreeNormalizedPrivateSourceKernel (bound-1) (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) :=
  (election_block_substitution_ENTIRE_ACTUAL_articulation_prefix_selected_BASE_FULL_complement_get bound profile bounded selected).trans
    (election_block_kernel_product_ENTIRE_ALL_target_profiles_WHOLE_guarded_kernel_IS_ACTUAL_prefix_getter bound (bound-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)
      (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) bounded)).symm

/-- ENTIRE normalized ORIGINAL marked graph/source count is the sum of
GENUINE normalized RMT block coefficients times ACTUAL full articulation
prefix getters. Every original base choice and private allocation remains. -/
theorem election_block_substitution_ENTIRE_ORIGINAL_marked_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionBlockTreeNumericMarkedSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionBlockTreeOriginalBlockCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_block_substitution_ENTIRE_WHOLE_marked_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionBlockTreeOriginalBlockCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine normalized block counts retain the entire cycle inventory,
independently of an unused profile bound. -/
theorem election_block_substitution_ENTIRE_original_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBlockTreeOriginalBlockCycleCoefficient first=electionBlockTreeOriginalBlockCycleCoefficient second := by
  unfold electionBlockTreeOriginalBlockCycleCoefficient
  rw [election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

/-- Independent complete original RMT block coefficients on source words.
The literal block producer is a separate correspondence. -/
noncomputable def electionBlockTreeOriginalBlockWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionBlockTreeOriginalBlockCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_block_substitution_ENTIRE_original_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionBlockTreeOriginalBlockWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionBlockTreeOriginalBlockCycleCoefficient profile := by
  unfold electionBlockTreeOriginalBlockWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_block_substitution_ENTIRE_original_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

/-- Finite complete specification of the genuine normalized RMT blocks.
This dictionary is not the separate literal finite-state block producer. -/
noncomputable def electionBlockTreeOriginalBlockSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionBlockTreeOriginalBlockWordCoefficient word)))

/-- Actual outer Compose, repeated prefix execution, collision writes and
cleanup on the complete genuine block specification. -/
theorem election_block_substitution_ENTIRE_actual_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionBlockTreeOriginalBlockSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionBlockTreeOriginalBlockWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionBlockTreeOriginalBlockSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionBlockTreeOriginalBlockWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

/-- Every actual complete base subinventory belongs to the literal complete
outer key domain, including empty and full original selections. -/
theorem election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound)
    (word : List Nat) (member : word∈standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) :
    word∈electionRationalCycleCompleteKeys bound := by
  apply (election_rational_cycle_ENTIRE_complete_keys_support bound word).mpr
  have split := standalone_unlabeled_source_pair_weight_split profile word member
  have inverse := standalone_unlabeled_vector_word_inverse profile word member
  refine ⟨by omega,?_,?_⟩
  · rw [←inverse]
    exact unrestricted_profile_word_positive _
  · rw [←inverse]
    exact ggf_profile_word_ordered _

/-- EVERY extra literal outer key has a genuine absent original base cycle;
its entire actual articulation prefix getter vanishes. -/
theorem election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO
    (bound : Nat) (profile : NumericCycleProfile) (word : List Nat)
    (member : word∈electionRationalCycleCompleteKeys bound)
    (outside : word∉standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) :
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)=0 := by
  have valid := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member
  apply election_block_substitution_ENTIRE_ACTUAL_articulation_prefix_MISSING_original_BASE_cycles_ZERO bound profile word valid.2.1
  apply Classical.byContradiction
  intro absent
  apply outside
  apply election_cycle_word_ENTIRE_subinventory_member _ _ valid.2.2
  intro length
  rw [unrestricted_profile_word_multiplicity]
  apply Nat.le_of_not_gt
  intro excessive
  exact absent ⟨length,excessive⟩

/-- ENTIRE original normalized marked-graph count equals the ACTUAL sparse
outer Compose at every original order, using independently counted RMT block
coefficients and the actual rooted source producer. All selections, repeated
cycles, physical allocations, default zeros and cleanup are retained.
The independent literal finite-state block producer remains to be joined. -/
theorem election_block_substitution_ENTIRE_WHOLE_original_MARKED_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionBlockTreeNumericMarkedSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionBlockTreeOriginalBlockWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_block_substitution_ENTIRE_actual_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionBlockTreeOriginalBlockWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_block_substitution_ENTIRE_ORIGINAL_marked_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionBlockTreeOriginalBlockWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_block_substitution_ENTIRE_original_BLOCK_word_coefficient]
  rfl

/-- Full positive-order original derangement coefficient is the actual
outer sparse Compose on genuine normalized RMT block specifications.
The original empty unmarked graph retains its separate coefficient ONE. -/
theorem election_block_substitution_ENTIRE_original_DERANGEMENT_coefficient_IS_actual_SOURCE_COMPOSE_empty_ONE
    (profile : NumericCycleProfile) (derangement : profile.multiplicity 1=0) :
    electionOriginalUnrootedCycleCoefficient profile=
      if numericCycleProfileWeight profile=0 then 1 else
        electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
          (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
          (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile) := by
  rw [election_block_substitution_ENTIRE_original_DERANGEMENT_coefficient_FULL_convolution_EMPTY_boundary profile derangement,
    election_block_substitution_ENTIRE_WHOLE_original_MARKED_graph_count_IS_actual_SOURCE_COMPOSE,
    election_block_substitution_ENTIRE_WHOLE_marked_SOURCE_count_FULL_normalized_convolution]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual outer Compose coefficient on the genuine block specification
counts EVERY original physical fixed block-marked graph in any faithful
numeric presentation of its complete independent population. -/
theorem election_block_substitution_ENTIRE_EVERY_original_physical_MARKED_GRAPH_IS_actual_SOURCE_COMPOSE {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor profile) := by
  rw [election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile vertices permutation profile same]
  exact election_block_substitution_ENTIRE_WHOLE_original_MARKED_graph_count_IS_actual_SOURCE_COMPOSE profile

/-- Native integer extraction from the actual complete Compose coefficient
recovers the whole original marked-source count, including order zero.
This still uses the independent genuine RMT block specification dictionary. -/
theorem election_block_substitution_ENTIRE_actual_SOURCE_COMPOSE_native_CENTRALIZER_extract_MARKED_count
    (profile : NumericCycleProfile) :
    (electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat=
      electionBlockTreeNumericMarkedSourceCount profile := by
  rw [election_block_substitution_ENTIRE_WHOLE_original_MARKED_graph_count_IS_actual_SOURCE_COMPOSE,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
    Rat.floor_intCast,Int.toNat_natCast]

/-- For EVERY positive actual derangement population, the whole unmarked
original graph count equals native extraction of the actual outer Compose
with genuine normalized RMT block specifications and the actual rooted input. -/
theorem election_block_substitution_ENTIRE_EVERY_positive_original_DERANGEMENT_GRAPH_count_IS_actual_COMPOSE_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity)
    (positive : 0<numericCycleProfileWeight profile) :
    actualAllValidStrongFixedNumber vertices permutation=
      (electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
        (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
        (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat := by
  rw [election_block_cycle_profiles_ENTIRE_ALL_original_DERANGEMENT_GRAPH_count_IS_ANY_numeric_profile vertices permutation derangement profile same,
    electionBlockTreeNumericDerangementGraphCount,ite_eq_right (Nat.ne_of_gt positive),
    election_block_substitution_ENTIRE_actual_SOURCE_COMPOSE_native_CENTRALIZER_extract_MARKED_count]

/-- EVERY original shared-rooted-cache prior history yields the native
count of the actual whole sparse Compose with the genuine block specification.
This does not identify the separate literal finite-state block producer. -/
theorem election_block_substitution_ENTIRE_original_SHARED_ROOT_CACHE_ALL_histories_IS_actual_COMPOSE_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      (electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
        (electionBlockTreeOriginalBlockSpecificationDictionary (numericCycleProfileWeight profile))
        (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat := by
  rw [election_block_cycle_profiles_ENTIRE_actual_SHARED_CACHE_ALL_histories_ANY_numeric_profile vertices permutation profile same requests,
    election_block_substitution_ENTIRE_actual_SOURCE_COMPOSE_native_CENTRALIZER_extract_MARKED_count]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete positive cycle-word stock at original order TWO has exactly
its two original cycle types, with no profile support bound assumption. -/
theorem election_rmt_sparse_ENTIRE_positive_mass_TWO_cycle_words
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (mass : word.sum=2) :
    word=[1,1] ∨ word=[2] := by
  cases word with
  | nil => simp only [List.sum_nil] at mass;omega
  | cons first rest =>
    have firstPositive := positive first List.mem_cons_self
    cases rest with
    | nil =>
      have same : first=2 := by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using mass
      exact Or.inr (congrArg (fun length => [length]) same)
    | cons second tail =>
      have secondPositive := positive second (List.mem_cons_of_mem _ List.mem_cons_self)
      have tailPositive : ∀ length,length∈tail→0<length := fun length member =>
        positive length (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
      have total : first+(second+tail.sum)=2 := mass
      have firstOne : first=1 := by omega
      have secondOne : second=1 := by omega
      have tailZero : tail.sum=0 := by omega
      have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty tail tailPositive tailZero
      exact Or.inl (by rw [firstOne,secondOne,empty])

/-- Literal bare-edge cycle index (p_1^2+p_2)/2, with actual cleanup. -/
def electionRMTLiteralBareBlockIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound [([1,1],mkRat 1 2),([2],mkRat 1 2)]

theorem election_rmt_sparse_ENTIRE_literal_BARE_raw_unique :
    electionRationalCycleUnique [([1,1],mkRat 1 2),([2],mkRat 1 2)] := by
  change [[1,1],[2]].Nodup
  simp

/-- Actual literal bare-edge sparse getter at EVERY original cycle profile,
including empty, impossible, unused bounds and cutoff-zero cases. -/
theorem election_rmt_sparse_ENTIRE_literal_BARE_ALL_profile_getter
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTLiteralBareBlockIndex bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat ((if numericCycleProfileWeight profile=2 then 1 else 0 : Nat) : Int) (numericCycleCentralizerFactor profile) else 0 := by
  unfold electionRMTLiteralBareBlockIndex
  rw [election_rational_cycle_ENTIRE_clean_get _ _ election_rmt_sparse_ENTIRE_literal_BARE_raw_unique,
    unrestricted_profile_word_weight]
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    by_cases two : numericCycleProfileWeight profile=2
    · rw [ite_eq_left two]
      have shape := election_rmt_sparse_ENTIRE_positive_mass_TWO_cycle_words (unrestrictedCycleProfileWord profile)
        (unrestricted_profile_word_positive profile) ((unrestricted_profile_word_weight profile).trans two)
      have denominator := (election_source_cycle_centralizer_ENTIRE_numeric_profile profile).symm
      rcases shape with ones | pair
      · have centralizer : numericCycleCentralizerFactor profile=2 := by rw [denominator,ones];rfl
        rw [centralizer,ones]
        rfl
      · have centralizer : numericCycleCentralizerFactor profile=2 := by rw [denominator,pair];rfl
        rw [centralizer,pair]
        rfl
    · rw [ite_eq_right two,Int.natCast_zero,Rat.zero_mkRat]
      have notOnes : [1,1]≠unrestrictedCycleProfileWord profile := by
        intro same
        apply two
        have total := congrArg List.sum same
        rw [unrestricted_profile_word_weight] at total
        exact total.symm
      have notPair : [2]≠unrestrictedCycleProfileWord profile := by
        intro same
        apply two
        have total := congrArg List.sum same
        rw [unrestricted_profile_word_weight] at total
        exact total.symm
      simp only [electionRationalCycleGet,ite_eq_right notOnes,ite_eq_right notPair]
  · rw [ite_eq_right within,ite_eq_right within]

theorem election_rmt_sparse_ENTIRE_literal_BARE_unique (bound : Nat) :
    electionRationalCycleUnique (electionRMTLiteralBareBlockIndex bound) :=
  election_rational_cycle_ENTIRE_clean_unique _ _ election_rmt_sparse_ENTIRE_literal_BARE_raw_unique

theorem election_rmt_sparse_ENTIRE_literal_BARE_ordered (bound : Nat) :
    ElectionRationalCycleOrdered (electionRMTLiteralBareBlockIndex bound) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  rcases List.mem_cons.mp member with same | later
  · subst entry;decide
  · have same := List.mem_singleton.mp later
    subst entry;decide

theorem election_rmt_sparse_ENTIRE_literal_BARE_positive_keys (bound : Nat) :
    ElectionRationalCyclePositiveKeys (electionRMTLiteralBareBlockIndex bound) := by
  intro entry member
  have raw := (List.mem_filter.mp member).1
  rcases List.mem_cons.mp raw with same | later
  · subst entry
    intro length present
    rcases List.mem_cons.mp present with one | later
    · omega
    · have one := List.mem_singleton.mp later;omega
  · have same := List.mem_singleton.mp later
    subst entry
    intro length present
    have pair := List.mem_singleton.mp present;omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Native component coefficients are normalized by their complete original
cycle centralizer, before any signed block assembly. -/
noncomputable def electionRMTNativeIndexWordValue (evaluate : NumericCycleProfile→Nat) (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    mkRat (evaluate (standaloneUnlabeledWordProfile word positive) : Int)
      (numericCycleCentralizerFactor (standaloneUnlabeledWordProfile word positive)) else 0

/-- Literal complete positive-word loop for ONE independent native RMT
component, with source cleanup of zeros and overflow. -/
noncomputable def electionRMTNativeIndexComponent (bound : Nat) (evaluate : NumericCycleProfile→Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionRMTNativeIndexWordValue evaluate word)))

theorem election_rmt_sparse_ENTIRE_native_component_RAW_unique (bound : Nat) (evaluate : NumericCycleProfile→Nat) :
    electionRationalCycleUnique ((electionRationalCycleCompleteKeys bound).map
      (fun word => (word,electionRMTNativeIndexWordValue evaluate word))) := by
  unfold electionRationalCycleUnique
  rw [List.map_map]
  change ((electionRationalCycleCompleteKeys bound).map id).Nodup
  rw [List.map_id]
  exact election_rational_cycle_ENTIRE_complete_keys_unique bound

theorem election_rmt_sparse_ENTIRE_native_component_unique (bound : Nat) (evaluate : NumericCycleProfile→Nat) :
    electionRationalCycleUnique (electionRMTNativeIndexComponent bound evaluate) :=
  election_rational_cycle_ENTIRE_clean_unique _ _ (election_rmt_sparse_ENTIRE_native_component_RAW_unique bound evaluate)

theorem election_rmt_sparse_ENTIRE_native_component_ordered (bound : Nat) (evaluate : NumericCycleProfile→Nat) :
    ElectionRationalCycleOrdered (electionRMTNativeIndexComponent bound evaluate) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  obtain ⟨word,present,same⟩ := List.mem_map.mp member
  subst entry
  exact ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present).2.2

theorem election_rmt_sparse_ENTIRE_native_component_positive_keys (bound : Nat) (evaluate : NumericCycleProfile→Nat) :
    ElectionRationalCyclePositiveKeys (electionRMTNativeIndexComponent bound evaluate) := by
  intro entry member
  obtain ⟨word,present,same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  subst entry
  exact ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present).2.1

/-- ALL profile getters of the actual complete component loop, including
unused inventory bounds, empty stock and every actual cutoff zero. -/
theorem election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter
    (bound : Nat) (evaluate : NumericCycleProfile→Nat)
    (invariant : ∀ first second : NumericCycleProfile,first.multiplicity=second.multiplicity→evaluate first=evaluate second)
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTNativeIndexComponent bound evaluate) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then mkRat (evaluate profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  unfold electionRMTNativeIndexComponent
  rw [election_rational_cycle_ENTIRE_clean_get _ _ (election_rmt_sparse_ENTIRE_native_component_RAW_unique bound evaluate),
    unrestricted_profile_word_weight]
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    have member := (election_rational_cycle_ENTIRE_complete_keys_support bound (unrestrictedCycleProfileWord profile)).mpr
      ⟨by rw [unrestricted_profile_word_weight];exact within,unrestricted_profile_word_positive profile,ggf_profile_word_ordered profile⟩
    rw [election_rational_cycle_ENTIRE_complete_values_get _ _ _ member]
    unfold electionRMTNativeIndexWordValue
    rw [dite_eq_left (unrestricted_profile_word_positive profile)]
    have same : (standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile)).multiplicity=profile.multiplicity := by
      funext length
      exact unrestricted_profile_word_multiplicity profile length
    rw [invariant _ _ same,numeric_centralizer_factor_profile_invariant _ _ same]
  · rw [ite_eq_right within,ite_eq_right within]

/-- Exact signed RMT normalization follows from the proved original stock
identity. No truncated natural subtraction replaces the missing incidence. -/
theorem election_rmt_sparse_ENTIRE_complete_original_BLOCK_signed_RMT_coefficient
    (profile : NumericCycleProfile) :
    electionBlockTreeOriginalBlockCycleCoefficient profile=
      mkRat ((if numericCycleProfileWeight profile=2 then 1 else 0 : Nat) : Int) (numericCycleCentralizerFactor profile)+
      mkRat (electionRMTNumericGlobalOriginalRCount profile : Int) (numericCycleCentralizerFactor profile)+
      mkRat (electionRMTGlobalMExplicitPoleProfileCount profile : Int) (numericCycleCentralizerFactor profile)-
      mkRat (electionRMTNumericGlobalOriginalRMCount profile : Int) (numericCycleCentralizerFactor profile) := by
  have nonzero := Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)
  have stocks := congrArg (fun count : Nat => mkRat (count : Int) (numericCycleCentralizerFactor profile))
    (election_rmt_global_EULER_ENTIRE_EVERY_profile_exact_UNTRUNCATED_numeric_equation profile)
  simp only [Int.natCast_add,mk_rat_common_den_add _ _ _ nonzero] at stocks
  have cancel := congrArg (fun value : Rat => value-mkRat (electionRMTNumericGlobalOriginalRMCount profile : Int)
    (numericCycleCentralizerFactor profile)) stocks
  rw [Rat.add_sub_cancel] at cancel
  unfold electionBlockTreeOriginalBlockCycleCoefficient
  exact cancel.trans (congrArg (fun value : Rat => value-mkRat (electionRMTNumericGlobalOriginalRMCount profile : Int)
    (numericCycleCentralizerFactor profile)) (Rat.add_assoc _ _ _).symm)

/-- The signed native finite-state RMT block producer: literal bare-edge
index plus the entire independent R and M loops, minus the entire independent
RM loop. All three use the protected unfuelled Gamma/native evaluators;
this definition never queries the original fixed-block graph stock. -/
noncomputable def electionRMTNativeBlockIndexProducer (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRMTLiteralBareBlockIndex bound,
    electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRCount,
    electionRMTNativeIndexComponent bound electionRMTGlobalMExplicitPoleProfileCount,
    electionRationalCycleScale bound (electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRMCount) (-1)]

theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique (bound : Nat) :
    electionRationalCycleUnique (electionRMTNativeBlockIndexProducer bound) :=
  election_rational_cycle_ENTIRE_add_unique bound _

/-- EVERY original block coefficient is the actual signed sparse native RMT
producer getter at EVERY global cutoff. The bare, every R/M/RM contribution,
all native gates, empty/invalid inventories and overflow zeros are retained. -/
theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_profile_getter
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTNativeBlockIndexProducer bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then electionBlockTreeOriginalBlockCycleCoefficient profile else 0 := by
  have unique : ∀ table,table∈[
      electionRMTLiteralBareBlockIndex bound,
      electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRCount,
      electionRMTNativeIndexComponent bound electionRMTGlobalMExplicitPoleProfileCount,
      electionRationalCycleScale bound (electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRMCount) (-1)]→
      electionRationalCycleUnique table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with same | same | same | same
    · subst table;exact election_rmt_sparse_ENTIRE_literal_BARE_unique bound
    · subst table;exact election_rmt_sparse_ENTIRE_native_component_unique bound _
    · subst table;exact election_rmt_sparse_ENTIRE_native_component_unique bound _
    · subst table;exact election_rational_cycle_ENTIRE_scale_unique _ _ _ (election_rmt_sparse_ENTIRE_native_component_unique bound _)
  unfold electionRMTNativeBlockIndexProducer
  rw [election_rational_cycle_ENTIRE_add_get _ _ unique,unrestricted_profile_word_weight]
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_rmt_sparse_ENTIRE_literal_BARE_ALL_profile_getter,
      election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _ election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant,
      election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _ election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant,
      election_rational_cycle_ENTIRE_scale_get _ _ _ (election_rmt_sparse_ENTIRE_native_component_unique bound _),
      election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _ election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant,
      unrestricted_profile_word_weight,ite_eq_left within,
      election_rmt_sparse_ENTIRE_complete_original_BLOCK_signed_RMT_coefficient]
    simp only [ite_eq_left within,Rat.neg_mul,Rat.one_mul,Rat.sub_eq_add_neg,Rat.add_assoc]
  · rw [ite_eq_right within,ite_eq_right within]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_ordered (bound : Nat) :
    ElectionRationalCycleOrdered (electionRMTNativeBlockIndexProducer bound) := by
  apply election_rational_cycle_ENTIRE_add_ordered
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same | same | same
  · subst table;exact election_rmt_sparse_ENTIRE_literal_BARE_ordered bound
  · subst table;exact election_rmt_sparse_ENTIRE_native_component_ordered bound _
  · subst table;exact election_rmt_sparse_ENTIRE_native_component_ordered bound _
  · subst table;exact election_rational_cycle_ENTIRE_scale_ordered _ _ (election_rmt_sparse_ENTIRE_native_component_ordered bound _) _

theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys (bound : Nat) :
    ElectionRationalCyclePositiveKeys (electionRMTNativeBlockIndexProducer bound) := by
  apply election_rational_cycle_ENTIRE_add_positive_keys
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same | same | same
  · subst table;exact election_rmt_sparse_ENTIRE_literal_BARE_positive_keys bound
  · subst table;exact election_rmt_sparse_ENTIRE_native_component_positive_keys bound _
  · subst table;exact election_rmt_sparse_ENTIRE_native_component_positive_keys bound _
  · subst table;exact election_rational_cycle_ENTIRE_scale_positive_keys _ _ (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) _

/-- ALL observations of the signed native finite-state RMT producer equal
the independently counted complete original block specification. This joins
all original R/M/RM/bare terms rather than one coefficient factor. -/
theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_WHOLE_original_SPECIFICATION_observation
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTNativeBlockIndexProducer bound) observe=
      electionRationalCycleObservation (electionBlockTreeOriginalBlockSpecificationDictionary bound) observe := by
  change electionRationalCycleObservation (electionRMTNativeBlockIndexProducer bound) observe=
    electionRationalCycleObservation (electionRMTNativeIndexComponent bound electionRMTNumericOriginalBlockCount) observe
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique bound) (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_ordered bound) (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound) (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
  intro profile within
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_profile_getter,
    election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _ election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant,
    ite_eq_left within]
  rw [ite_eq_left within]
  rfl

/-- EVERY source-key getter of the actual signed producer equals the
independent whole original specification, including invalid and default zeros. -/
theorem election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_source_KEY_getter
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRMTNativeBlockIndexProducer bound) key=
      electionRationalCycleGet (electionBlockTreeOriginalBlockSpecificationDictionary bound) key := by
  have same := election_rmt_sparse_ENTIRE_native_BLOCK_producer_WHOLE_original_SPECIFICATION_observation bound
    (fun word => if word=key then 1 else 0)
  have specificationUnique : electionRationalCycleUnique (electionBlockTreeOriginalBlockSpecificationDictionary bound) :=
    election_rmt_sparse_ENTIRE_native_component_unique bound electionRMTNumericOriginalBlockCount
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique bound),
    election_rational_cycle_ENTIRE_observation_actual_get _ specificationUnique] at same
  exact same

/-- The complete actual sparse outer Compose may use the signed native
RMT producer itself, for EVERY source output key and arbitrary global bound. -/
theorem election_rmt_sparse_ENTIRE_native_BLOCK_WHOLE_actual_COMPOSE_source_KEY_getter
    (bound : Nat) (inner : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleCompose bound (electionRMTNativeBlockIndexProducer bound) inner) key=
      electionRationalCycleGet (electionRationalCycleCompose bound (electionBlockTreeOriginalBlockSpecificationDictionary bound) inner) key := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,election_rational_cycle_ENTIRE_source_compose_FULL_get]
  by_cases within : key.sum≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_WHOLE_original_SPECIFICATION_observation bound _
  · rw [ite_eq_right within,ite_eq_right within]

/-- Actual whole native B(p_d*psi_d(R)) evaluation, without a block-count
specification dictionary in its implementation. The full original marked
allocation/source count is recovered at every order. -/
noncomputable def electionRMTNativeUnrootedBlockSubstitution (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionRMTNativeBlockIndexProducer bound) (electionBlockTreeActualRootedArticulationSource bound)

theorem election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_ALL_original_MARKED_count
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRMTNativeUnrootedBlockSubstitution (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionBlockTreeNumericMarkedSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  unfold electionRMTNativeUnrootedBlockSubstitution
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_WHOLE_actual_COMPOSE_source_KEY_getter]
  exact election_block_substitution_ENTIRE_WHOLE_original_MARKED_graph_count_IS_actual_SOURCE_COMPOSE profile

/-- Native complete RMT block substitution recovers the original derangement
coefficient at EVERY positive order, with original empty ONE kept separately. -/
theorem election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_original_DERANGEMENT_coefficient
    (profile : NumericCycleProfile) (derangement : profile.multiplicity 1=0) :
    electionOriginalUnrootedCycleCoefficient profile=
      if numericCycleProfileWeight profile=0 then 1 else
        electionRationalCycleGet (electionRMTNativeUnrootedBlockSubstitution (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile) := by
  unfold electionRMTNativeUnrootedBlockSubstitution
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_WHOLE_actual_COMPOSE_source_KEY_getter]
  exact election_block_substitution_ENTIRE_original_DERANGEMENT_coefficient_IS_actual_SOURCE_COMPOSE_empty_ONE profile derangement

/-- EVERY physical positive original derangement graph count is recovered
by native centralizer extraction of the whole signed finite-state B producer
and actual articulation Compose, with no original fixed-mask count in it. -/
theorem election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_ALL_physical_DERANGEMENT_native_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity)
    (positive : 0<numericCycleProfileWeight profile) :
    actualAllValidStrongFixedNumber vertices permutation=
      (electionRationalCycleGet (electionRMTNativeUnrootedBlockSubstitution (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile)*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat := by
  unfold electionRMTNativeUnrootedBlockSubstitution
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_WHOLE_actual_COMPOSE_source_KEY_getter]
  exact election_block_substitution_ENTIRE_EVERY_positive_original_DERANGEMENT_GRAPH_count_IS_actual_COMPOSE_native vertices permutation derangement profile same positive

/-- The actual ORIGINAL shared rooted-source cache after ALL prior histories
agrees with the whole signed native B producer and actual articulation Compose. -/
theorem election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_original_SHARED_ROOT_CACHE_ALL_histories {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      (electionRationalCycleGet (electionRMTNativeUnrootedBlockSubstitution (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile)*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat := by
  unfold electionRMTNativeUnrootedBlockSubstitution
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_WHOLE_actual_COMPOSE_source_KEY_getter]
  exact election_block_substitution_ENTIRE_original_SHARED_ROOT_CACHE_ALL_histories_IS_actual_COMPOSE_native vertices permutation profile same requests

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal substitution of ZERO for the first outer power-sum variable.
It removes exactly monomials having an actual unit-cycle occurrence. -/
def electionRMTLiteralFirstInputZero (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry => decide (1∉entry.fst))

theorem election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation
    (table : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTLiteralFirstInputZero table) observe=
      electionRationalCycleObservation table (fun word => if 1∈word then 0 else observe word) := by
  induction table with
  | nil => rfl
  | cons entry tail ih =>
    by_cases unit : 1∈entry.fst
    · simp only [electionRMTLiteralFirstInputZero,List.filter_cons,decide_eq_false (not_not_intro unit),Bool.false_eq_true,ite_false]
      change electionRationalCycleObservation (electionRMTLiteralFirstInputZero tail) observe=
        entry.snd*(if 1∈entry.fst then 0 else observe entry.fst)+_
      rw [ite_eq_left unit,Rat.mul_zero,Rat.zero_add]
      exact ih
    · simp only [electionRMTLiteralFirstInputZero,List.filter_cons,decide_eq_true unit,ite_true]
      change entry.snd*observe entry.fst+electionRationalCycleObservation (electionRMTLiteralFirstInputZero tail) observe=
        entry.snd*(if 1∈entry.fst then 0 else observe entry.fst)+_
      rw [ite_eq_right unit,ih]
      rfl

/-- Actual one-pass sparse B(0,X_2,X_3,...) evaluator. Native RMT B is
constructed first; only its first argument is killed. Every surviving Adams
input is the original p_d*psi_d(R), rather than an Adams transform of zero. -/
noncomputable def electionRMTNativeDerangementIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionRMTLiteralFirstInputZero (electionRMTNativeBlockIndexProducer bound))
    (electionBlockTreeActualRootedArticulationSource bound)

/-- EVERY complete derangement-profile getter of the actual one-pass B
source is unchanged by killing the first OUTER argument. Whole forbidden
unit-base prefixes vanish by actual source execution, not by a grammar premise. -/
theorem election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter
    (bound : Nat) (profile : NumericCycleProfile) (derangement : profile.multiplicity 1=0) :
    electionRationalCycleGet (electionRMTNativeDerangementIndex bound) (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRMTNativeUnrootedBlockSubstitution bound) (unrestrictedCycleProfileWord profile) := by
  unfold electionRMTNativeDerangementIndex electionRMTNativeUnrootedBlockSubstitution
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,election_rational_cycle_ENTIRE_source_compose_FULL_get]
  by_cases within : (unrestrictedCycleProfileWord profile).sum≤bound
  · rw [ite_eq_left within,ite_eq_left within,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
    unfold electionRationalCycleObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    apply congrArg (fun value : Rat => entry.snd*value)
    change (if 1∈entry.fst then 0 else
      electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) entry.fst)
        (unrestrictedCycleProfileWord profile))=
      electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) entry.fst)
        (unrestrictedCycleProfileWord profile)
    by_cases unit : 1∈entry.fst
    · rw [ite_eq_left unit]
      apply Eq.symm
      apply election_block_substitution_ENTIRE_ACTUAL_articulation_prefix_MISSING_original_BASE_cycles_ZERO
      · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound entry member
      · refine ⟨1,?_⟩
        rw [derangement]
        exact List.count_pos_iff.mpr unit
    · exact ite_eq_right unit
  · rw [ite_eq_right within,ite_eq_right within]

/-- Original normalized derangement coefficients are recovered by the ACTUAL
signed native RMT B(0,X_2,...) sparse evaluation at every positive order.
The original empty unmarked graph still has coefficient ONE separately. -/
theorem election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_ALL_original_DERANGEMENT_coefficient
    (profile : NumericCycleProfile) (derangement : profile.multiplicity 1=0) :
    electionOriginalUnrootedCycleCoefficient profile=
      if numericCycleProfileWeight profile=0 then 1 else
        electionRationalCycleGet (electionRMTNativeDerangementIndex (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile) := by
  rw [election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter _ _ derangement]
  exact election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_original_DERANGEMENT_coefficient profile derangement

/-- Native centralizer extraction of the actual one-pass B(0,X_2,...)
recovers EVERY positive original derangement graph count, for EVERY original
physical population and ANY faithful complete numeric inventory presentation. -/
theorem election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_ALL_original_physical_DERANGEMENT_native_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity)
    (positive : 0<numericCycleProfileWeight profile) :
    actualAllValidStrongFixedNumber vertices permutation=
      (electionRationalCycleGet (electionRMTNativeDerangementIndex (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile)*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat := by
  have noFixed := finite_listing_empty (permutationFixedPointListing vertices permutation)
    (fun header => derangement header.val header.property)
  have absent : profile.multiplicity 1=0 :=
    ((congrFun same 1).symm.trans (permutation_fixed_point_inventory vertices permutation).symm).trans (congrArg List.length noFixed)
  rw [election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter _ _ absent]
  exact election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_ALL_physical_DERANGEMENT_native_count vertices permutation derangement profile same positive

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual p_d*psi_d(R) source input, with the original complete rooted
producer and the exact original parent-minus-one rooted query bound. -/
def electionRMTNativeArticulationAdamsInput (bound period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (if period≤bound then [([period],1)] else [])
    (electionRationalCycleAdams bound (electionRationalCycleAllValidRootedResult (bound-1)) period)

/-- EVERY positive original Adams period of the actual articulation input
is exactly p_d*psi_d(R), including its literal parent cutoff. Thus killing
only B's first argument preserves the genuine degree-d>=2 inputs. -/
theorem election_rmt_sparse_ENTIRE_actual_ARTICULATION_ADAMS_IS_literal_p_d_psi_d_R
    (bound period : Nat) (positive : 0<period) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period) observe=
      electionRationalCycleObservation (electionRMTNativeArticulationAdamsInput bound period) observe := by
  unfold electionBlockTreeActualRootedArticulationSource electionRMTNativeArticulationAdamsInput
  rw [election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound _ _ period positive]
  apply election_rational_cycle_ENTIRE_mul_left_observation_congr
  intro observation
  rw [election_block_substitution_ENTIRE_actual_ADAMS_X_monomial]
  by_cases within : period≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    change observation [period]=1*observation [period]+0
    rw [Rat.one_mul,Rat.add_zero]
  · rw [ite_eq_right within,ite_eq_right within]
    rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual sparse multiplication cannot introduce a unit cycle absent
from both independent operands. This includes all collision/cleanup steps. -/
theorem election_rmt_output_ENTIRE_actual_MUL_preserves_NO_unit_keys
    (bound : Nat) (first second : ElectionRationalCycleTable)
    (left : ∀ entry,entry∈first→1∉entry.fst) (right : ∀ entry,entry∈second→1∉entry.fst) :
    ∀ entry,entry∈electionRationalCycleMul bound first second→1∉entry.fst := by
  intro entry member unit
  obtain ⟨p,pm,q,qm,same,_⟩ := election_rational_cycle_ENTIRE_mul_physical_keys bound first second entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  rw [same] at unit
  have joined := (sorted_mass_list_permutation _).mem_iff.mp unit
  rcases List.mem_append.mp joined with one | two
  · exact left p pm one
  · exact right q qm two

/-- EVERY actual Adams output at a genuine period at least TWO has no
unit cycle, independently of its inner table or empty/overflow behavior. -/
theorem election_rmt_output_ENTIRE_actual_ADAMS_period_TWO_NO_unit_keys
    (bound : Nat) (table : ElectionRationalCycleTable) (period : Nat) (large : 2≤period) :
    ∀ entry,entry∈electionRationalCycleAdams bound table period→1∉entry.fst := by
  intro entry member unit
  have divides := election_rational_cycle_ENTIRE_Adams_keys_divisible bound table period entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩) 1 unit
  have small := Nat.le_of_dvd (by decide : 0<1) divides
  omega

/-- The entire literal prefix fold preserves the complete physical no-unit
alphabet of every actual factor and its independently supplied initial stock. -/
theorem election_rmt_output_ENTIRE_actual_PREFIX_run_NO_unit_keys
    (bound : Nat) (factor : Nat→ElectionRationalCycleTable) (word : List Nat)
    (factors : ∀ period,period∈word→∀ entry,entry∈factor period→1∉entry.fst)
    (initial : ElectionRationalCycleTable) (good : ∀ entry,entry∈initial→1∉entry.fst) :
    ∀ entry,entry∈electionRationalCyclePrefixRun bound factor initial word→1∉entry.fst := by
  induction word generalizing initial with
  | nil => exact good
  | cons period rest ih =>
    change ∀ entry,entry∈electionRationalCyclePrefixRun bound factor
      (electionRationalCycleMul bound initial (factor period)) rest→1∉entry.fst
    exact ih (fun p member => factors p (List.mem_cons_of_mem _ member)) _
      (election_rmt_output_ENTIRE_actual_MUL_preserves_NO_unit_keys bound _ _ good (factors period List.mem_cons_self))

/-- Literal B(0,X_2,...) has no physical unit cycle in ANY stored output key.
This is derived through the actual outer dictionary, every Adams factor,
the literal prefix fold, output collisions and final source cleanup. -/
theorem election_rmt_output_ENTIRE_actual_B_ZERO_X2_ALL_stored_keys_NO_unit
    (bound : Nat) : ∀ entry,entry∈electionRMTNativeDerangementIndex bound→1∉entry.fst := by
  intro entry member unit
  obtain ⟨part,partMember,item,itemMember,same⟩ := election_rational_cycle_ENTIRE_compose_physical_keys bound
    (electionRMTLiteralFirstInputZero (electionRMTNativeBlockIndexProducer bound))
    (electionBlockTreeActualRootedArticulationSource bound) entry.fst (List.mem_map.mpr ⟨entry,member,rfl⟩)
  have selected := List.mem_filter.mp partMember
  have noUnit : 1∉part.fst := of_decide_eq_true selected.2
  have positive := election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound part selected.1
  have factors : ∀ period,period∈part.fst→∀ value,value∈electionRationalCycleAdams bound
      (electionBlockTreeActualRootedArticulationSource bound) period→1∉value.fst := by
    intro period present
    have nonzero := positive period present
    have notOne : period≠1 := fun yes => noUnit (yes ▸ present)
    exact election_rmt_output_ENTIRE_actual_ADAMS_period_TWO_NO_unit_keys bound _ period (by omega)
  have initial : ∀ value,value∈electionRationalCycleOne→1∉value.fst := by
    intro value present
    have eq := List.mem_singleton.mp present
    subst value
    simp only [List.not_mem_nil,not_false_eq_true]
  have absent := election_rmt_output_ENTIRE_actual_PREFIX_run_NO_unit_keys bound _ part.fst factors _ initial item itemMember
  exact absent (same ▸ unit)

/-- The actual complete rooted producer and literal articulation operand
retain their independently derived positive cycle alphabets. -/
theorem election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys (bound : Nat) :
    ElectionRationalCyclePositiveKeys (electionBlockTreeActualRootedArticulationSource bound) := by
  apply election_rational_cycle_ENTIRE_mul_positive_keys bound _ _ election_rational_cycle_ENTIRE_X_positive_keys
  apply election_rational_cycle_ENTIRE_compose_positive_keys
  · exact election_rational_cycle_ENTIRE_final_F_positive_keys (bound-1)
  · exact election_rational_cycle_ENTIRE_C_iteration_positive_keys (bound-1) ((bound-1)+1)

/-- The complete actual one-pass output alphabet is sorted positive cycles
of length at least TWO within the true source cutoff. -/
theorem election_rmt_output_ENTIRE_actual_B_ZERO_X2_WHOLE_output_ALPHABET
    (bound : Nat) (entry : List Nat×Rat) (member : entry∈electionRMTNativeDerangementIndex bound) :
    entry.fst.Pairwise (· ≤ ·) ∧ (∀ length,length∈entry.fst→2≤length) ∧ entry.fst.sum≤bound := by
  have ordered := election_rational_cycle_ENTIRE_compose_ordered bound
    (electionRMTLiteralFirstInputZero (electionRMTNativeBlockIndexProducer bound))
    (electionBlockTreeActualRootedArticulationSource bound) entry member
  have outerPositive : ElectionRationalCyclePositiveKeys (electionRMTLiteralFirstInputZero (electionRMTNativeBlockIndexProducer bound)) := by
    intro value present
    exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound value (List.mem_filter.mp present).1
  have positive := election_rational_cycle_ENTIRE_compose_positive_keys bound _ _ outerPositive
    (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound) entry member
  have noUnit := election_rmt_output_ENTIRE_actual_B_ZERO_X2_ALL_stored_keys_NO_unit bound entry member
  refine ⟨ordered,?_,election_rational_cycle_ENTIRE_compose_bounded bound _ _ entry member⟩
  intro length present
  have pos := positive length present
  have notOne : length≠1 := fun same => noUnit (same ▸ present)
  omega

/-- Every source output-key getter rejected by the complete real alphabet
is ZERO, including unit/zero cycles, unsorted tuples and overflow keys. -/
theorem election_rmt_output_ENTIRE_actual_B_ZERO_X2_ALL_bad_SOURCE_keys_ZERO
    (bound : Nat) (key : List Nat)
    (bad : ¬key.Pairwise (· ≤ ·) ∨ (∃ length,length∈key ∧ length<2) ∨ bound<key.sum) :
    electionRationalCycleGet (electionRMTNativeDerangementIndex bound) key=0 := by
  apply election_rational_cycle_ENTIRE_absent_get
  intro member
  obtain ⟨entry,present,same⟩ := List.mem_map.mp member
  have alphabet := election_rmt_output_ENTIRE_actual_B_ZERO_X2_WHOLE_output_ALPHABET bound entry present
  rw [same] at alphabet
  rcases bad with unordered | small | overflow
  · exact unordered alphabet.1
  · obtain ⟨length,member,short⟩ := small
    have large := alphabet.2.1 length member
    omega
  · omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A complete actual Compose with positive-degree inner input preserves
the original outer constant, through the whole prefix loop and cleanup. -/
theorem election_rmt_output_ENTIRE_actual_COMPOSE_constant_from_complete_outer
    (bound : Nat) (outer inner : ElectionRationalCycleTable) (unique : electionRationalCycleUnique outer)
    (positive : ElectionRationalCyclePositiveKeys outer) (innerMinimum : ElectionRationalCycleMinimumDegree 1 inner) :
    electionRationalCycleGet (electionRationalCycleCompose bound outer inner) []=electionRationalCycleGet outer [] := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,List.sum_nil,ite_eq_left (Nat.zero_le bound)]
  have values : electionRationalCycleObservation outer (fun word =>
      electionRationalCycleGet (electionRationalCyclePrefixProduct bound inner word) [])=
      electionRationalCycleObservation outer (fun word => if word=[] then 1 else 0) := by
    unfold electionRationalCycleObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    apply congrArg (fun value : Rat => entry.snd*value)
    change electionRationalCycleGet (electionRationalCyclePrefixProduct bound inner entry.fst) []=
      (if entry.fst=[] then 1 else 0)
    by_cases empty : entry.fst=[]
    · rw [empty];rfl
    · rw [ite_eq_right empty]
      apply election_rational_cycle_ENTIRE_absent_get
      intro present
      obtain ⟨value,valueMember,same⟩ := List.mem_map.mp present
      have minimum := election_rational_cycle_ENTIRE_prefix_product_minimum_degree bound inner innerMinimum entry.fst value valueMember
      rw [same] at minimum
      have massZero : entry.fst.sum=0 := Nat.eq_zero_of_le_zero minimum
      exact empty (election_cycle_word_ENTIRE_positive_zero_mass_empty entry.fst (positive entry member) massZero)
  exact values.trans (election_rational_cycle_ENTIRE_observation_actual_get outer unique [])

/-- Every exact zero-order numeric inventory has NO original proper block,
so its complete all-native RMT block coefficient is truly ZERO. -/
theorem election_rmt_output_ENTIRE_zero_order_original_BLOCK_count_ZERO
    (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile=0) :
    electionRMTNumericOriginalBlockCount profile=0 := by
  have empty : (numericCycleProfileVertexListing profile).elements=[] :=
    List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans zero)
  have impossible : ∀ v : NumericCycleProfileVertex profile,False := by
    intro v
    have member := (numericCycleProfileVertexListing profile).complete v
    rw [empty] at member
    cases member
  rw [←election_rmt_global_EULER_ENTIRE_EVERY_numeric_profile_original_BLOCK_count profile]
  apply cardinality_empty
  intro graph
  obtain ⟨a,_,_⟩ := graph.val.property.2
  exact impossible a

/-- The complete ACTUAL one-pass derangement series has constant ZERO at
EVERY global cutoff, retaining the original nonempty-series convention.
The unmarked empty graph count ONE is a separate native count boundary. -/
theorem election_rmt_output_ENTIRE_actual_B_ZERO_X2_constant_ZERO_ALL_bounds
    (bound : Nat) : electionRationalCycleGet (electionRMTNativeDerangementIndex bound) []=0 := by
  let profile := standaloneUnlabeledWordProfile [] (by intro length member;cases member)
  have word : unrestrictedCycleProfileWord profile=[] :=
    election_cycle_word_ENTIRE_positive_sorted_profile [] _ List.Pairwise.nil
  have zero : numericCycleProfileWeight profile=0 := by
    have mass := unrestricted_profile_word_weight profile
    rw [word] at mass
    exact mass.symm
  have absent : profile.multiplicity 1=0 := by
    have count := unrestricted_profile_word_multiplicity profile 1
    rw [word] at count
    exact count.symm
  have first := election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter bound profile absent
  rw [word] at first
  rw [first]
  have initialMinimum : ElectionRationalCycleMinimumDegree 1 electionRationalCycleX := by
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    decide
  have innerMinimum : ElectionRationalCycleMinimumDegree 1 (electionBlockTreeActualRootedArticulationSource bound) :=
    election_rational_cycle_ENTIRE_mul_minimum_degree bound 1 0 _ _ initialMinimum (fun entry _ => Nat.zero_le entry.fst.sum)
  unfold electionRMTNativeUnrootedBlockSubstitution
  rw [election_rmt_output_ENTIRE_actual_COMPOSE_constant_from_complete_outer bound _ _
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique bound)
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound) innerMinimum]
  have result := election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_profile_getter bound profile
  rw [word,zero,ite_eq_left (Nat.zero_le bound)] at result
  rw [result]
  unfold electionBlockTreeOriginalBlockCycleCoefficient
  rw [election_rmt_output_ENTIRE_zero_order_original_BLOCK_count_ZERO profile zero,Int.natCast_zero,Rat.zero_mkRat]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual complete all-class source fraction: fixed vertices use the actual
rooted producer after removing ONE unit cycle; positive derangements use the
actual one-pass native B(0,X_2,...) producer. Empty graph ONE is explicit. -/
noncomputable def electionRMTNativeAllValidProfileFraction (profile : NumericCycleProfile) : Rat :=
  if 0<profile.multiplicity 1 then
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult (numericCycleProfileWeight profile-1))
      (unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile)) : Rat)
  else if numericCycleProfileWeight profile=0 then 1 else
    electionRationalCycleGet (electionRMTNativeDerangementIndex (numericCycleProfileWeight profile)) (unrestrictedCycleProfileWord profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)

/-- BOTH actual producer branches and the original empty boundary recover
the complete independently derived graph/source formula. No block-count
specification, fixed-mask scan or assumed all-class evaluator occurs in it. -/
theorem election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_IS_complete_derived_formula
    (profile : NumericCycleProfile) :
    electionRMTNativeAllValidProfileFraction profile=(electionBlockTreeNumericAllValidGraphCount profile : Rat) := by
  unfold electionRMTNativeAllValidProfileFraction electionBlockTreeNumericAllValidGraphCount
  by_cases unit : 0<profile.multiplicity 1
  · rw [ite_eq_left unit,ite_eq_left unit,
      election_source_cycle_centralizer_ENTIRE_numeric_profile,
      election_block_adams_ENTIRE_actual_rooted_SOURCE_get_IS_normalized_native_count,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _
        (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive (numericCycleProfileRemoveUnit profile))),Rat.intCast_natCast]
  · rw [ite_eq_right unit,ite_eq_right unit]
    unfold electionBlockTreeNumericDerangementGraphCount
    by_cases empty : numericCycleProfileWeight profile=0
    · rw [ite_eq_left empty,ite_eq_left empty]
      rfl
    · rw [ite_eq_right empty,ite_eq_right empty,
        election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter _ _ (by omega),
        election_rmt_sparse_ENTIRE_native_B_ARTICULATION_COMPOSE_ALL_original_MARKED_count,
        election_source_cycle_centralizer_ENTIRE_numeric_profile,
        election_normalized_integer_ENTIRE_centralizer_cancel _ _
          (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),Rat.intCast_natCast]

/-- EVERY original all-class fixed graph count is the exact complete native
source fraction, simultaneously for ALL cycle profiles and both source branches. -/
theorem election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_IS_TRUE_original_GRAPH_count
    (profile : NumericCycleProfile) :
    electionRMTNativeAllValidProfileFraction profile=(electionNumericAllValidStrongCount profile : Rat) :=
  (election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_IS_complete_derived_formula profile).trans
    (congrArg (fun count : Nat => (count : Rat))
      (election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula profile).symm)

/-- Complete actual source-word fraction on independent Counter inventories.
All original positive words retain their full repeated-cycle populations;
nonpositive input keeps the original rejected ZERO branch. -/
noncomputable def electionRMTNativeAllValidWordFraction (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionRMTNativeAllValidProfileFraction (standaloneUnlabeledWordProfile word positive) else 0

/-- Every original source-word call, including repeats, arbitrary input order,
empty input and rejected nonpositive lengths, has its complete original count. -/
theorem election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_ORIGINAL_count
    (word : List Nat) :
    electionRMTNativeAllValidWordFraction word=(electionAllValidSourceWordCount word : Rat) := by
  unfold electionRMTNativeAllValidWordFraction electionAllValidSourceWordCount
  by_cases positive : ∀ length,length∈word→0<length
  · rw [dite_eq_left positive,dite_eq_left positive]
    exact election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_IS_TRUE_original_GRAPH_count _
  · rw [dite_eq_right positive,dite_eq_right positive]
    rfl

/-- Exact mathematical native integer selector of the complete actual two-
branch producer. Integrality is proved, rather than silently rounded. -/
noncomputable def electionRMTNativeAllValidWordCount (word : List Nat) : Nat :=
  (electionRMTNativeAllValidWordFraction word).floor.toNat

/-- The actual complete source fraction has denominator ONE and the exact
original integer numerator on EVERY input word, including every zero case. -/
theorem election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_DEN_NUM
    (word : List Nat) :
    (electionRMTNativeAllValidWordFraction word).den=1 ∧
      (electionRMTNativeAllValidWordFraction word).num=(electionAllValidSourceWordCount word : Int) := by
  rw [election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_ORIGINAL_count,←Rat.intCast_natCast,
    Rat.den_intCast,Rat.num_intCast]
  exact ⟨rfl,rfl⟩

/-- ALL calls to the complete native evaluator recover the original whole
source-word count, rather than a finite prefix or a semantic block dictionary. -/
theorem election_rmt_all_class_ENTIRE_actual_NATIVE_word_selector_ALL_original_counts
    (word : List Nat) : electionRMTNativeAllValidWordCount word=electionAllValidSourceWordCount word := by
  unfold electionRMTNativeAllValidWordCount
  rw [election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_ORIGINAL_count,←Rat.intCast_natCast,
    Rat.floor_intCast,Int.toNat_natCast]

/-- EVERY actual independent physical graph population is counted by the
same all-class native selector through its exact original inventory word. -/
theorem election_rmt_all_class_ENTIRE_actual_NATIVE_selector_ALL_original_physical_GRAPH_counts {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionRMTNativeAllValidWordCount (unrestrictedCycleProfileWord profile)=actualAllValidStrongFixedNumber vertices permutation := by
  rw [election_rmt_all_class_ENTIRE_actual_NATIVE_word_selector_ALL_original_counts,election_all_valid_source_word_ENTIRE_numeric_profile]
  exact (election_all_valid_strong_ENTIRE_numeric_profile_model vertices permutation profile same).symm

/-- Both complete mathematical source callbacks are extensionally identical.
This permits literal recursive callers to use the actual native producer. -/
theorem election_rmt_all_class_ENTIRE_actual_NATIVE_callback_IS_original_SOURCE_callback :
    electionRMTNativeAllValidWordCount=electionAllValidSourceWordCount :=
  funext election_rmt_all_class_ENTIRE_actual_NATIVE_word_selector_ALL_original_counts

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal canonical-word all-class source body: remove exactly ONE unit
cycle in the fixed-vertex branch, use the actual rooted table at original
word mass minus ONE, otherwise use the complete actual one-pass B0 table.
Both branches retain the actual Counter-based original centralizer. -/
noncomputable def electionRMTLiteralAllValidWordBody (word : List Nat) : Rat :=
  if 1∈word then
    let remaining := standaloneUnlabeledMsSub word [1]
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult (word.sum-1)) remaining*
      (electionSourceCycleCentralizer remaining : Rat)
  else if word=[] then 1 else
    electionRationalCycleGet (electionRMTNativeDerangementIndex word.sum) word*(electionSourceCycleCentralizer word : Rat)

/-- EVERY complete original canonical input word executes exactly the
actual all-class native fraction, preserving the literal unit subtraction,
query degree, output key, Counter centralizer and original empty branch. -/
theorem election_rmt_all_class_ENTIRE_LITERAL_word_BODY_IS_actual_NATIVE_fraction
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRMTLiteralAllValidWordBody word=electionRMTNativeAllValidWordFraction word := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    election_cycle_word_ENTIRE_positive_sorted_profile word positive ordered
  have weight : numericCycleProfileWeight profile=word.sum :=
    (unrestricted_profile_word_weight profile).symm.trans (congrArg List.sum canonical)
  unfold electionRMTNativeAllValidWordFraction
  rw [dite_eq_left positive]
  change electionRMTLiteralAllValidWordBody word=electionRMTNativeAllValidProfileFraction profile
  unfold electionRMTLiteralAllValidWordBody electionRMTNativeAllValidProfileFraction
  by_cases unit : 1∈word
  · have present : 0<profile.multiplicity 1 := List.count_pos_iff.mpr unit
    rw [ite_eq_left unit,ite_eq_left present]
    have remaining : standaloneUnlabeledMsSub word [1]=unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile) := by
      rw [←canonical,standalone_unlabeled_remove_unit_native_word]
    rw [remaining,weight]
  · have absent : ¬0<profile.multiplicity 1 := fun present => unit (List.count_pos_iff.mp present)
    rw [ite_eq_right unit,ite_eq_right absent]
    by_cases empty : word=[]
    · have zero : numericCycleProfileWeight profile=0 := weight.trans (congrArg List.sum empty)
      rw [ite_eq_left empty,ite_eq_left zero]
    · have notZero : numericCycleProfileWeight profile≠0 := by
        intro zero
        exact empty (election_cycle_word_ENTIRE_positive_zero_mass_empty word positive (weight.symm.trans zero))
      rw [ite_eq_right empty,ite_eq_right notZero,canonical,weight]

/-- The complete literal two-branch body has the true original graph count
on EVERY canonical source call, without a semantic block input or count premise. -/
theorem election_rmt_all_class_ENTIRE_LITERAL_word_BODY_ALL_original_counts
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRMTLiteralAllValidWordBody word=(electionAllValidSourceWordCount word : Rat) :=
  (election_rmt_all_class_ENTIRE_LITERAL_word_BODY_IS_actual_NATIVE_fraction word positive ordered).trans
    (election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_ORIGINAL_count word)

/-- The literal source fraction has denominator ONE and the exact original
integer numerator on every complete canonical word, including the empty word. -/
theorem election_rmt_all_class_ENTIRE_LITERAL_word_BODY_ALL_original_DEN_NUM
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) :
    (electionRMTLiteralAllValidWordBody word).den=1 ∧
      (electionRMTLiteralAllValidWordBody word).num=(electionAllValidSourceWordCount word : Int) := by
  rw [election_rmt_all_class_ENTIRE_LITERAL_word_BODY_IS_actual_NATIVE_fraction word positive ordered]
  exact election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_ALL_words_DEN_NUM word

/-- The literal canonical source body and actual native callback agree on
EVERY original source-domain word, with exact rather than rounded extraction. -/
theorem election_rmt_all_class_ENTIRE_LITERAL_word_BODY_native_selector
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) :
    (electionRMTLiteralAllValidWordBody word).floor.toNat=electionRMTNativeAllValidWordCount word := by
  rw [election_rmt_all_class_ENTIRE_LITERAL_word_BODY_IS_actual_NATIVE_fraction word positive ordered]
  rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ENTIRE unfuelled original mixed-source dictionary schedule, now calling
the actual native all-class rooted/RMT producer on EVERY marked-content query.
Its original ordinary content, child schedule, writes and cleanup are retained. -/
noncomputable def electionRMTNativeMixedSourceDictionaryEvaluate (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
    (fun gamma => (electionRMTNativeAllValidWordCount gamma : Int))
    (fun child => if _smaller : child.sum<word.sum then electionRMTNativeMixedSourceDictionaryEvaluate child else []) word
termination_by word.sum

/-- The COMPLETE new native-callback recursive dictionary equals the complete
original graph-count source dictionary for EVERY input, including every child,
zero/default branch and literal output item. No child/evaluator model is assumed. -/
theorem election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary
    (word : List Nat) : electionRMTNativeMixedSourceDictionaryEvaluate word=electionMixedSourceDictionaryEvaluate word := by
  rw [electionRMTNativeMixedSourceDictionaryEvaluate,electionMixedSourceDictionaryEvaluate,
    election_rmt_all_class_ENTIRE_actual_NATIVE_callback_IS_original_SOURCE_callback]
  have children : (fun child => if _smaller : child.sum<word.sum then electionRMTNativeMixedSourceDictionaryEvaluate child else [])=
      (fun child => if _smaller : child.sum<word.sum then electionMixedSourceDictionaryEvaluate child else []) := by
    funext child
    by_cases smaller : child.sum<word.sum
    · rw [dite_eq_left smaller,dite_eq_left smaller,
        election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary child]
    · rw [dite_eq_right smaller,dite_eq_right smaller]
  rw [children]
termination_by word.sum

/-- EVERY original positive-word recursive child passes its genuine mass
descent, so the native-callback implementation executes the literal unguarded
whole source body. No finite fuel, graph scan or new fallback is substituted. -/
theorem election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_literal_body
    (word : List Nat) (positive : ∀ length,length∈word→0<length) :
    electionRMTNativeMixedSourceDictionaryEvaluate word=
      electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
        (fun gamma => (electionRMTNativeAllValidWordCount gamma : Int)) electionRMTNativeMixedSourceDictionaryEvaluate word := by
  have same : electionRMTNativeMixedSourceDictionaryEvaluate=electionMixedSourceDictionaryEvaluate :=
    funext election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary
  rw [same,election_rmt_all_class_ENTIRE_actual_NATIVE_callback_IS_original_SOURCE_callback]
  exact election_mixed_source_dictionary_evaluate_ENTIRE_literal_body word positive

/-- The actual full native-callback mixed dictionary counts EVERY complete
original mixed graph/header inventory, for EVERY genuine canonical source word.
This joins the native all-class producer to its entire recursive source caller. -/
theorem election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_ALL_original_stock
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) (inventory : Nat→Nat) :
    weightedTableObservation (electionRMTNativeMixedSourceDictionaryEvaluate word) (electionSourceInventoryObservation inventory)=
      electionMixedSourceWordStock word inventory := by
  rw [election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary]
  exact election_mixed_source_dictionary_evaluate_ENTIRE_original_stock word positive ordered inventory

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A stored unique sparse entry has exactly its actual source getter value. -/
theorem election_rmt_output_ENTIRE_unique_stored_entry_actual_GET
    (table : ElectionRationalCycleTable) (unique : electionRationalCycleUnique table)
    (entry : List Nat×Rat) (member : entry∈table) :
    electionRationalCycleGet table entry.fst=entry.snd := by
  induction table with
  | nil => cases member
  | cons head tail ih =>
    have parts := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | later
    · subst entry
      exact ite_eq_left rfl
    · have different : head.fst≠entry.fst := by
        intro same
        have present : entry.fst∈tail.map Prod.fst := List.mem_map.mpr ⟨entry,later,rfl⟩
        exact parts.1 (same.symm ▸ present)
      rw [electionRationalCycleGet,ite_eq_right different]
      exact ih parts.2 later

/-- The actual complete one-pass sparse output has minimum original order
TWO. Its genuine zero constant is removed by source cleanup, and its no-unit
alphabet excludes degree one; no original empty graph is invented or lost. -/
theorem election_rmt_output_ENTIRE_actual_B_ZERO_X2_COMPLETE_nonempty_SUPPORT
    (bound : Nat) (entry : List Nat×Rat) (member : entry∈electionRMTNativeDerangementIndex bound) :
    entry.fst≠[] ∧ 2≤entry.fst.sum ∧ entry.fst.Pairwise (· ≤ ·) ∧
      (∀ length,length∈entry.fst→2≤length) ∧ entry.fst.sum≤bound := by
  have alphabet := election_rmt_output_ENTIRE_actual_B_ZERO_X2_WHOLE_output_ALPHABET bound entry member
  have coefficient := election_rmt_output_ENTIRE_unique_stored_entry_actual_GET (electionRMTNativeDerangementIndex bound)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) entry member
  have nonzero : entry.snd≠0 := (of_decide_eq_true (List.mem_filter.mp member).2).1
  have nonempty : entry.fst≠[] := by
    intro empty
    rw [empty,election_rmt_output_ENTIRE_actual_B_ZERO_X2_constant_ZERO_ALL_bounds] at coefficient
    exact nonzero coefficient.symm
  have minimum : 2≤entry.fst.sum := by
    cases key : entry.fst with
    | nil => exact False.elim (nonempty key)
    | cons first tail =>
      have lower : 2≤first := by
        apply alphabet.2.1
        rw [key]
        exact List.mem_cons_self
      change 2≤first+tail.sum
      omega
  exact ⟨nonempty,minimum,alphabet.1,alphabet.2⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual complete unmarked assembly source schedule, using the complete
native mixed-source dictionary at EVERY selected source-word call. It retains
the original child descent, independent item loops, cross factors and writes. -/
noncomputable def electionRMTNativeAssemblyDictionaryEvaluate (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionAssemblyDictionaryRow electionRMTNativeMixedSourceDictionaryEvaluate
    (fun child => if _smaller : child.sum<word.sum then electionRMTNativeAssemblyDictionaryEvaluate child else []) word
termination_by word.sum

/-- ENTIRE native source/assembly recursion equals the entire original
fixed-graph assembly dictionary on EVERY input, child and output item.
No model of either source primitive or recursive child is a premise. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs
    (word : List Nat) : electionRMTNativeAssemblyDictionaryEvaluate word=electionAssemblyDictionaryEvaluate word := by
  rw [electionRMTNativeAssemblyDictionaryEvaluate,electionAssemblyDictionaryEvaluate]
  have sources : electionRMTNativeMixedSourceDictionaryEvaluate=electionMixedSourceDictionaryEvaluate :=
    funext election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary
  rw [sources]
  have children : (fun child => if _smaller : child.sum<word.sum then electionRMTNativeAssemblyDictionaryEvaluate child else [])=
      (fun child => if _smaller : child.sum<word.sum then electionAssemblyDictionaryEvaluate child else []) := by
    funext child
    by_cases smaller : child.sum<word.sum
    · rw [dite_eq_left smaller,dite_eq_left smaller,election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs child]
    · rw [dite_eq_right smaller,dite_eq_right smaller]
  rw [children]
termination_by word.sum

/-- All original positive sorted recursive child calls pass their ACTUAL
mass checks, so the native implementation executes the ENTIRE literal
unguarded assembly body with its complete native source/assembly callbacks. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_assembly_literal_WHOLE_body
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRMTNativeAssemblyDictionaryEvaluate word=
      electionAssemblyDictionaryRow electionRMTNativeMixedSourceDictionaryEvaluate electionRMTNativeAssemblyDictionaryEvaluate word := by
  have sources : electionRMTNativeMixedSourceDictionaryEvaluate=electionMixedSourceDictionaryEvaluate :=
    funext election_rmt_all_class_ENTIRE_WHOLE_actual_NATIVE_mixed_SOURCE_dictionary
  have assembly : electionRMTNativeAssemblyDictionaryEvaluate=electionAssemblyDictionaryEvaluate :=
    funext election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs
  rw [sources,assembly]
  exact election_assembly_dictionary_evaluate_ENTIRE_literal_body word positive ordered

/-- The complete actual native assembly dictionary counts EVERY original
mixed assembly graph/header inventory for EVERY canonical original input. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_assembly_ALL_original_GRAPH_header_inventories
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·)) (inventory : Nat→Nat) :
    weightedTableObservation (electionRMTNativeAssemblyDictionaryEvaluate word) (electionSourceInventoryObservation inventory)=
      electionMixedAssemblyWordStock word inventory := by
  rw [election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs]
  exact election_assembly_dictionary_evaluate_ENTIRE_original_stock word positive ordered inventory

/-- ALL native sparse dictionary reads, including actual missing-key zeros,
recover the complete original inventory. All source and child models are proved. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_assembly_ALL_source_GETTERS
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (· ≤ ·))
    (key : List Nat) (keyOrdered : key.Pairwise (· ≤ ·)) :
    standaloneCfgDictionaryRead (electionRMTNativeAssemblyDictionaryEvaluate word) key=electionMixedAssemblyWordStock word key.count := by
  rw [election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs]
  exact election_assembly_dictionary_evaluate_ENTIRE_actual_getter word positive ordered key keyOrdered

/-- ENTIRE actual dictionary key alphabet, uniqueness and nonzero stored
values follow from the literal writers/cleanup after the full native recursion. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_assembly_WHOLE_sparse_representation
    (word : List Nat) :
    ((electionRMTNativeAssemblyDictionaryEvaluate word).map Prod.fst).Nodup ∧
      ∀ entry,entry∈electionRMTNativeAssemblyDictionaryEvaluate word→entry.snd≠0 ∧
        (∀ length,length∈entry.fst→0<length) ∧ entry.fst.Pairwise (· ≤ ·) := by
  rw [election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs]
  refine ⟨election_assembly_dictionary_evaluate_ENTIRE_unique_keys word,?_⟩
  intro entry member
  exact ⟨election_assembly_dictionary_evaluate_ENTIRE_nonzero_entries word entry member,
    election_assembly_dictionary_evaluate_ENTIRE_key_alphabet word entry member⟩

/-- Actual fixed-election output: sum of EVERY native assembly value,
including the literal original signed inclusion-exclusion contributions. -/
noncomputable def electionRMTNativeFixedElectionEvaluate (word : List Nat) : Int :=
  ((electionRMTNativeAssemblyDictionaryEvaluate word).map Prod.snd).sum

/-- EVERY complete native fixed output equals the entire original fixed
source output; equality covers the literal dictionary values and final sum. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_fixed_output_ALL_words
    (word : List Nat) : electionRMTNativeFixedElectionEvaluate word=electionFixedDictionaryEvaluate word := by
  unfold electionRMTNativeFixedElectionEvaluate electionFixedDictionaryEvaluate
  rw [election_rmt_program_ENTIRE_actual_NATIVE_assembly_dictionary_ALL_inputs]

/-- ALL original fixed every-election graphs, on EVERY physical vertex
population and faithful complete cycle inventory, are counted by the ACTUAL
native rooted/RMT all-class, mixed-source and assembly source evaluators. -/
theorem election_rmt_program_ENTIRE_actual_NATIVE_fixed_output_ALL_original_GRAPH_counts {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionRMTNativeFixedElectionEvaluate (unrestrictedCycleProfileWord profile)=
      (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) := by
  rw [election_rmt_program_ENTIRE_actual_NATIVE_fixed_output_ALL_words]
  exact election_fixed_dictionary_evaluate_ENTIRE_original_graph_count vertices permutation profile same

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact native fixed count of a complete original cycle inventory. -/
noncomputable def electionRMTNativeFixedElectionProfileCount (profile : NumericCycleProfile) : Nat :=
  (electionRMTNativeFixedElectionEvaluate (unrestrictedCycleProfileWord profile)).toNat

theorem election_rmt_program_ENTIRE_actual_NATIVE_fixed_PROFILE_count_ALL_original_graphs {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionRMTNativeFixedElectionProfileCount profile=finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ := by
  unfold electionRMTNativeFixedElectionProfileCount
  rw [election_rmt_program_ENTIRE_actual_NATIVE_fixed_output_ALL_original_GRAPH_counts vertices permutation profile same,Int.toNat_natCast]

/-- Original all-vertex relabeling action on the original every-election graph
population. No extra vertex, marked reference or restricted action is introduced. -/
def electionRMTOriginalEveryGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionGraph .every V) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act labels graph := transportElectionGraph vertices vertices .every labels graph
  one_act := fun _ => Subtype.ext rfl
  multiply_act := fun _ _ _ => Subtype.ext rfl

/-- Actual action orbits are EXACTLY the original plain graph-isomorphism
classes, on the same complete independent physical vertex population. -/
theorem election_rmt_burnside_ENTIRE_original_action_ORBITS_IFF_plain_GRAPH_ISO {V : Type}
    (vertices : FiniteListing V) (first second : ElectionGraph .every V) :
    (∃ labels,(electionRMTOriginalEveryGraphAction vertices).act labels first=second)↔Nonempty (GraphIso first.val second.val) := by
  constructor
  · rintro ⟨labels,same⟩
    have edges := congrArg Subtype.val same
    refine ⟨{forward:=labels.forward,backward:=labels.backward,left_inverse:=labels.left_inverse,right_inverse:=labels.right_inverse,edge_iff:=?_}⟩
    intro a b
    rw [←edges]
    exact (transportedRelationIso labels first.val).edge_iff a b
  · rintro ⟨iso⟩
    let labels : LabelIso V V := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    refine ⟨labels,Subtype.ext ?_⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

/-- Original unlabeled every-election graph family, with its genuine plain
isomorphism quotient rather than a cycle-index or counting replacement. -/
abbrev ElectionRMTOriginalUnlabeledEveryGraphs (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid .every E))

noncomputable def electionRMTOriginalUnlabeledEveryGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionRMTOriginalUnlabeledEveryGraphs V) :=
  quotientListing (electionGraphListing vertices .every) _

def electionRMTOriginalEveryGraphOrbitLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (GroupActionOrbit (electionRMTOriginalEveryGraphAction vertices)) (ElectionRMTOriginalUnlabeledEveryGraphs V) where
  forward := Quotient.lift (fun graph => Quotient.mk _ graph) (by
    intro first second related
    apply Quotient.sound
    exact (election_rmt_burnside_ENTIRE_original_action_ORBITS_IFF_plain_GRAPH_ISO vertices first second).mp related)
  backward := Quotient.lift (fun graph => groupActionOrbitClass (electionRMTOriginalEveryGraphAction vertices) graph) (by
    intro first second related
    apply Quotient.sound
    exact (election_rmt_burnside_ENTIRE_original_action_ORBITS_IFF_plain_GRAPH_ISO vertices first second).mpr related)
  left_inverse := by intro orbit;induction orbit using Quotient.inductionOn with | h graph => rfl
  right_inverse := by intro orbit;induction orbit using Quotient.inductionOn with | h graph => rfl

/-- BOTH maps identify every actual action-fixed object with its original
physical fixed-election graph, preserving all original vertices and arcs. -/
def electionRMTOriginalEveryFixedPointLabels {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso {graph : ElectionGraph .every V // (electionRMTOriginalEveryGraphAction vertices).act permutation graph=graph}
      (FixedElectionGraph .every permutation) where
  forward graph := ⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed permutation graph.val.val).mpr
    (congrArg Subtype.val graph.property)⟩
  backward graph := ⟨graph.val,Subtype.ext ((election_relation_ENTIRE_invariant_iff_transport_fixed permutation graph.val.val).mp graph.property)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- Full scaled Burnside identity on the ACTUAL original plain graph quotient,
using the native source/RMT/assembly count for EVERY complete permutation type.
Every physical fixed graph and orbit is counted with its exact multiplicity. -/
theorem election_rmt_burnside_ENTIRE_actual_NATIVE_fixed_counts_SUM_original_plain_ORBITS {V : Type}
    (vertices : FiniteListing V) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices permutation)))).sum=
      (electionRMTOriginalUnlabeledEveryGraphListing vertices).elements.length*Factorial vertices.elements.length := by
  let action := electionRMTOriginalEveryGraphAction vertices
  let graphs := electionGraphListing vertices .every
  let permutations := labelIsoListing vertices
  have values : ∀ permutation,permutation∈permutations.elements→
      electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices permutation))=
        (groupActionFixedPointListing action graphs permutation).elements.length := by
    intro permutation _
    rw [election_rmt_program_ENTIRE_actual_NATIVE_fixed_PROFILE_count_ALL_original_graphs vertices permutation _ rfl]
    have labels := electionRMTOriginalEveryFixedPointLabels vertices permutation
    exact (cardinality_from_listing ⟨fixedElectionGraphListing vertices .every permutation⟩ (fixedElectionGraphListing vertices .every permutation)).trans
      (bijection_listing_length (groupActionFixedPointListing action graphs permutation) (fixedElectionGraphListing vertices .every permutation)
        labels.forward labels.backward labels.left_inverse labels.right_inverse).symm
  have total := finite_group_burnside_sum action permutations graphs
  have labels := electionRMTOriginalEveryGraphOrbitLabels vertices
  have classes := bijection_listing_length (groupActionOrbitListing action graphs)
    (electionRMTOriginalUnlabeledEveryGraphListing vertices) labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [classes,label_iso_listing_factorial] at total
  exact (congrArg List.sum (List.map_congr_left values)).trans total

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH original permutation / complete cycle-partition-fibre maps.
Every actual permutation is retained once, over the full original class stock. -/
noncomputable def electionRMTAllPermutationCyclePartitionLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (LabelIso V V) (Sigma (TagFiber (actualCyclePartition vertices))) where
  forward permutation := ⟨actualCyclePartition vertices permutation,⟨permutation,rfl⟩⟩
  backward pair := pair.snd.val
  left_inverse _ := rfl
  right_inverse := by intro ⟨partition,permutation,same⟩;cases same;rfl

/-- Complete original cycle-class multiplicity, derived from the genuine
permutation fibre and exact centralizer count, on every physical population. -/
theorem election_rmt_burnside_ENTIRE_original_permutation_FIBER_IS_exact_ARITHMETIC_class_weight {V : Type}
    (vertices : FiniteListing V) (partition : CyclePartition vertices.elements.length) :
    (tagFiberListing (labelIsoListing vertices) (actualCyclePartition vertices) partition).elements.length=
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition) := by
  let labels : LabelIso (TagFiber (actualCyclePartition vertices) partition)
      (TagFiber (PermutationOrbitInventory vertices) partition.val) := {
    forward := fun permutation => ⟨permutation.val,congrArg Subtype.val permutation.property⟩
    backward := fun permutation => ⟨permutation.val,Subtype.ext permutation.property⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  have count := bijection_listing_length (tagFiberListing (labelIsoListing vertices) (actualCyclePartition vertices) partition)
    (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) partition.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  change (tagFiberListing (labelIsoListing vertices) (actualCyclePartition vertices) partition).elements.length=
    permutationCycleInventoryWeight vertices partition.val at count
  exact count.trans (permutation_inventory_weight_of_profile_size vertices (cyclePartitionNumericProfile vertices.elements.length partition)
    (cycle_partition_numeric_profile_weight vertices.elements.length partition).symm)

/-- ENTIRE original permutation Burnside sum is the actual complete arithmetic
cycle-type loop. The exact multiplicities retain every repeated cycle and every
class; the native fixed evaluator is the actual recursive source/RMT assembly. -/
theorem election_rmt_burnside_ENTIRE_actual_NATIVE_permutation_SUM_IS_complete_CYCLE_CLASS_loop {V : Type}
    (vertices : FiniteListing V) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices permutation)))).sum=
      ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition =>
        arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
          electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length partition))).sum := by
  let classes := oeisArithmeticCyclePartitionListing vertices.elements.length
  let fibers := tagFiberListing (labelIsoListing vertices) (actualCyclePartition vertices)
  let labels := electionRMTAllPermutationCyclePartitionLabels vertices
  let value := fun partition => electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length partition)
  have moved := weighted_sum_relabel (labelIsoListing vertices) (sigmaListing classes fibers) labels
    (fun permutation => value (actualCyclePartition vertices permutation)) (fun pair => value pair.fst) (fun _ => rfl)
  rw [weighted_sigma_sum] at moved
  refine moved.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  change ((fibers partition).elements.map (fun _ => value partition)).sum=_
  rw [sum_map_constant]
  exact congrArg (fun weight => weight*value partition)
    (election_rmt_burnside_ENTIRE_original_permutation_FIBER_IS_exact_ARITHMETIC_class_weight vertices partition)

/-- Scaled COMPLETE native cycle-class evaluation counts the ACTUAL original
plain every-election graph-isomorphism classes on every physical population. -/
theorem election_rmt_burnside_ENTIRE_complete_NATIVE_cycle_CLASS_SUM_IS_original_UNLABELED_count {V : Type}
    (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition =>
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
        electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile vertices.elements.length partition))).sum=
      (electionRMTOriginalUnlabeledEveryGraphListing vertices).elements.length*Factorial vertices.elements.length :=
  (election_rmt_burnside_ENTIRE_actual_NATIVE_permutation_SUM_IS_complete_CYCLE_CLASS_loop vertices).symm.trans
    (election_rmt_burnside_ENTIRE_actual_NATIVE_fixed_counts_SUM_original_plain_ORBITS vertices)

/-- Actual full arithmetic cycle-class numerator, with no graph or permutation
scan in its evaluation. Original plain graph orbits supply its proved meaning. -/
noncomputable def electionRMTNativeEveryUnlabeledNumerator (size : Nat) : Nat :=
  ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition =>
    arithmeticCycleClassWeight (cyclePartitionNumericProfile size partition)*
      electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile size partition))).sum

theorem election_rmt_burnside_ENTIRE_native_CYCLE_CLASS_numerator_ALL_orders (size : Nat) :
    electionRMTNativeEveryUnlabeledNumerator size=
      (electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length*Factorial size := by
  have count := election_rmt_burnside_ENTIRE_complete_NATIVE_cycle_CLASS_SUM_IS_original_UNLABELED_count (finListing size)
  change electionRMTNativeEveryUnlabeledNumerator (finListing size).elements.length=
    (electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length*Factorial (finListing size).elements.length at count
  rw [fin_listing_length] at count
  exact count

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The full native signed fixed-output sum is its exact nonnegative original
integer count at EVERY profile; converting to Nat never clips a negative value. -/
theorem election_rmt_burnside_ENTIRE_actual_NATIVE_fixed_INT_IS_true_NAT_count
    (profile : NumericCycleProfile) :
    electionRMTNativeFixedElectionEvaluate (unrestrictedCycleProfileWord profile)=
      (electionRMTNativeFixedElectionProfileCount profile : Int) :=
  (election_rmt_program_ENTIRE_actual_NATIVE_fixed_output_ALL_original_GRAPH_counts
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) profile (numeric_cycle_profile_permutation_inventory profile)).trans
    (congrArg (fun count : Nat => (count : Int))
      (election_rmt_program_ENTIRE_actual_NATIVE_fixed_PROFILE_count_ALL_original_graphs
        (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) profile (numeric_cycle_profile_permutation_inventory profile)).symm)

/-- One literal fixed(K)/z(K) Fraction equals its exact full original class
multiplicity weight over n!. Every Counter multiplicity and factorial remains. -/
theorem election_rmt_burnside_ENTIRE_literal_NATIVE_fixed_OVER_z_IS_exact_CYCLE_CLASS_fraction
    (profile : NumericCycleProfile) :
    mkRat (electionRMTNativeFixedElectionEvaluate (unrestrictedCycleProfileWord profile)) (numericCycleCentralizerFactor profile)=
      mkRat ((arithmeticCycleClassWeight profile*electionRMTNativeFixedElectionProfileCount profile : Nat) : Int)
        (Factorial (numericCycleProfileWeight profile)) := by
  have centralizer := Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)
  have exactWeight : arithmeticCycleClassWeight profile*numericCycleCentralizerFactor profile=Factorial (numericCycleProfileWeight profile) :=
    Nat.div_mul_cancel (arithmetic_cycle_class_weight_divisibility profile)
  apply (Rat.mkRat_eq_iff centralizer (factorial_nonzero _)).mpr
  rw [election_rmt_burnside_ENTIRE_actual_NATIVE_fixed_INT_IS_true_NAT_count,←exactWeight,Int.natCast_mul,Int.natCast_mul]
  exact (Int.mul_assoc _ _ _).symm.trans (congrArg (fun value : Int => value*(numericCycleCentralizerFactor profile : Int)) (Int.mul_comm _ _))

/-- Actual full Fraction cycle-class loop before its literal tuple-list
reindexing. Its fixed counts use only the complete native source/assembly. -/
noncomputable def electionRMTNativeEveryCycleClassFraction (size : Nat) : Rat :=
  ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition =>
    mkRat (electionRMTNativeFixedElectionEvaluate (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition)))
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition))))).sum

theorem election_rmt_burnside_ENTIRE_actual_NATIVE_class_FRACTION_IS_complete_NAT_numerator
    (size : Nat) : electionRMTNativeEveryCycleClassFraction size=
      mkRat (electionRMTNativeEveryUnlabeledNumerator size : Int) (Factorial size) := by
  have combine : mkRat (electionRMTNativeEveryUnlabeledNumerator size : Int) (Factorial size)=
      ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition =>
        mkRat ((arithmeticCycleClassWeight (cyclePartitionNumericProfile size partition)*
          electionRMTNativeFixedElectionProfileCount (cyclePartitionNumericProfile size partition) : Nat) : Int) (Factorial size))).sum := by
    unfold electionRMTNativeEveryUnlabeledNumerator
    rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (factorial_nonzero size)]
  apply Eq.trans ?_ combine.symm
  unfold electionRMTNativeEveryCycleClassFraction
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_source_cycle_centralizer_ENTIRE_numeric_profile]
  have cell := election_rmt_burnside_ENTIRE_literal_NATIVE_fixed_OVER_z_IS_exact_CYCLE_CLASS_fraction (cyclePartitionNumericProfile size partition)
  rw [cycle_partition_numeric_profile_weight] at cell
  exact cell

/-- The ENTIRE actual Fraction loop is exactly the number of original plain
every-election graph-isomorphism classes at EVERY natural order. -/
theorem election_rmt_burnside_ENTIRE_actual_NATIVE_class_FRACTION_IS_original_plain_GRAPH_count
    (size : Nat) : electionRMTNativeEveryCycleClassFraction size=
      ((electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length : Rat) := by
  rw [election_rmt_burnside_ENTIRE_actual_NATIVE_class_FRACTION_IS_complete_NAT_numerator,
    election_rmt_burnside_ENTIRE_native_CYCLE_CLASS_numerator_ALL_orders,Int.natCast_mul]
  have cancel := Rat.mkRat_mul_right (n := ((electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length : Int))
    (d := 1) (factorial_nonzero size)
  simpa only [Nat.one_mul,mk_rat_integer,Rat.intCast_natCast] using cancel

/-- Literal complete source tuple-partition/Fraction evaluator. No fixed-graph
or permutation scan occurs: each tuple uses the actual native fixed evaluator
and its actual Counter centralizer, including the original empty tuple. -/
noncomputable def electionRMTNativeEveryUnlabeledFraction (size : Nat) : Rat :=
  ((pythonPartsSource size).map (fun word =>
    mkRat (electionRMTNativeFixedElectionEvaluate word) (electionSourceCycleCentralizer word))).sum

/-- BOTH complete original tuple/cycle-profile maps join the literal source
parts loop to the ENTIRE Fraction class loop, preserving every repeated cycle. -/
theorem election_rmt_burnside_ENTIRE_literal_PARTS_NATIVE_Fraction_ALL_original_GRAPH_classes
    (size : Nat) : electionRMTNativeEveryUnlabeledFraction size=
      ((electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length : Rat) := by
  let weight := fun word => mkRat (electionRMTNativeFixedElectionEvaluate word) (electionSourceCycleCentralizer word)
  have moved := weighted_sum_relabel_rational (pythonPartsWordListing size) (oeisArithmeticCyclePartitionListing size)
    (pythonPartsCyclePartitionLabels size) (fun word => weight word.val)
    (fun partition => weight (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition)))
    (fun word => congrArg weight (python_parts_cycle_partition_word_roundtrip size word.val word.property).symm)
  change (((pythonPartsSource size).attach).map (fun word => weight word.val)).sum=electionRMTNativeEveryCycleClassFraction size at moved
  rw [List.attach_map_val] at moved
  exact moved.trans (election_rmt_burnside_ENTIRE_actual_NATIVE_class_FRACTION_IS_original_plain_GRAPH_count size)

/-- Actual integer assertion of the literal source Fraction output. It is
proved for every natural order, before its numerator/native cast is extracted. -/
theorem election_rmt_burnside_ENTIRE_literal_PARTS_NATIVE_Fraction_ALL_orders_DEN_NUM
    (size : Nat) : (electionRMTNativeEveryUnlabeledFraction size).den=1 ∧
      (electionRMTNativeEveryUnlabeledFraction size).num=
        ((electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length : Int) := by
  rw [election_rmt_burnside_ENTIRE_literal_PARTS_NATIVE_Fraction_ALL_original_GRAPH_classes,←Rat.intCast_natCast,
    Rat.den_intCast,Rat.num_intCast]
  exact ⟨rfl,rfl⟩

noncomputable def electionRMTNativeEveryUnlabeledCount (size : Nat) : Nat :=
  (electionRMTNativeEveryUnlabeledFraction size).floor.toNat

/-- ENTIRE exact native unlabeled every-election sequence, on the actual
original plain graph quotient. This is an ALL-order theorem, not a prefix check. -/
theorem election_rmt_burnside_ENTIRE_literal_PARTS_NATIVE_selector_ALL_original_UNLABELED_GRAPH_counts
    (size : Nat) : electionRMTNativeEveryUnlabeledCount size=
      (electionRMTOriginalUnlabeledEveryGraphListing (finListing size)).elements.length := by
  unfold electionRMTNativeEveryUnlabeledCount
  rw [election_rmt_burnside_ENTIRE_literal_PARTS_NATIVE_Fraction_ALL_original_GRAPH_classes,←Rat.intCast_natCast,
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine HU reducibility is inherited by every spanning edge subgraph.
The retained acyclic relation is intersected with the actual smaller graph;
all omitted-edge dominators survive deletion of original paths. -/
theorem election_eleven_closure_ENTIRE_HU_spanning_edge_subgraph {V : Type}
    (large small : V→V→Prop) (subset : ∀ a b,small a b→large a b) (root : V)
    (reducible : HUreducible large root) : HUreducible small root := by
  obtain ⟨forward,inside,acyclic,back⟩ := reducible
  refine ⟨(fun a b => forward a b ∧ small a b),(fun _ _ edge => edge.2),?_,?_⟩
  · intro a b edge path
    exact acyclic a b edge.1 (reach_mono (fun _ _ arc => arc.1) path)
  · intro a b edge omitted
    have notForward : ¬forward a b := fun yes => omitted ⟨yes,edge⟩
    have dominates := back a b (subset a b edge) notForward
    rcases dominates with same | same | avoided
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · refine Or.inr (Or.inr ?_)
      intro path
      apply avoided
      exact reach_mono (fun _ _ arc => ⟨arc.1,arc.2.1,subset _ _ arc.2.2⟩) path

/-- EVERY original root remains literally T1/T2 valid in an actual strong
spanning edge subgraph. Both original graph domains and all roots are retained. -/
theorem election_eleven_closure_ENTIRE_every_root_STRONG_spanning_edge_subgraph {V : Type}
    (vertices : FiniteListing V) (large small : V→V→Prop)
    (subset : ∀ a b,small a b→large a b) (strong : Strong small)
    (valid : ∀ root,T1T2Collapse large root) : ∀ root,T1T2Collapse small root := by
  intro root
  apply (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr
  exact election_eleven_closure_ENTIRE_HU_spanning_edge_subgraph large small subset root (collapse_hu (valid root))

/-- Every actual bidirected-completion vertex is reached from at least one
original pole using ONLY original network arcs; no closure arc is retained. -/
theorem election_eleven_closure_ENTIRE_bidirected_STRONG_original_reach_FROM_poles {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true true)) :
    ∀ v,Reach network first v ∨ Reach network second v := by
  intro v
  have path := strong first v
  induction path with
  | refl => exact Or.inl .refl
  | @tail before after prior edge ih =>
    rcases edge with old | added | added
    · exact ih.elim (fun reach => Or.inl (.tail reach old)) (fun reach => Or.inr (.tail reach old))
    · exact Or.inr (added.2.2 ▸ Reach.refl)
    · exact Or.inl (added.2.2 ▸ Reach.refl)

/-- Every actual bidirected-completion vertex can reach an original pole
using ONLY original network arcs. This retains all independent original vertices. -/
theorem election_eleven_closure_ENTIRE_bidirected_STRONG_original_reach_TO_poles {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true true)) :
    ∀ v,Reach network v first ∨ Reach network v second := by
  intro v
  have path := strong v first
  have walk : ∀ target,Reach (electionOriginalPoleClosure network first second true true) v target→
      Reach network v target ∨ Reach network v first ∨ Reach network v second := by
    intro target reach
    induction reach with
    | refl => exact Or.inl .refl
    | @tail before after prior edge ih =>
      rcases ih with oldReach | poleReach
      · rcases edge with old | added | added
        · exact Or.inl (.tail oldReach old)
        · exact Or.inr (Or.inl (added.2.1 ▸ oldReach))
        · exact Or.inr (Or.inr (added.2.1 ▸ oldReach))
      · exact Or.inr poleReach
  exact (walk first path).elim Or.inl id

/-- If the original pole support is connected and its bidirected completion
is strong, at least ONE original directed pole-to-pole path already exists.
This is a graph theorem, independent of a proposed network grammar. -/
theorem election_eleven_closure_ENTIRE_connected_bidirected_STRONG_HAS_original_ONE_way_path {V : Type}
    (network : V→V→Prop) (first second : V) (connected : Reach (UndirectedSupport network) first second)
    (strong : Strong (electionOriginalPoleClosure network first second true true)) :
    Reach network first second ∨ Reach network second first := by
  by_cases forward : Reach network first second
  · exact Or.inl forward
  by_cases backward : Reach network second first
  · exact Or.inr backward
  have originalFrom := election_eleven_closure_ENTIRE_bidirected_STRONG_original_reach_FROM_poles network first second strong
  have toward := election_eleven_closure_ENTIRE_bidirected_STRONG_original_reach_TO_poles network first second strong
  have same : ∀ v,Reach (UndirectedSupport network) first v→SameSCC network first v := by
    intro v path
    induction path with
    | refl => exact ⟨.refl,.refl⟩
    | @tail before after prior edge ih =>
      rcases edge.2 with direct | reverse
      · have reachAfter := Reach.tail ih.1 direct
        rcases toward after with back | other
        · exact ⟨reachAfter,back⟩
        · exact False.elim (forward (reach_trans reachAfter other))
      · have reachBefore := reach_trans (reach_edge reverse) ih.2
        rcases originalFrom after with start | other
        · exact ⟨start,reachBefore⟩
        · exact False.elim (backward (reach_trans other reachBefore))
  exact False.elim (forward (same second connected).1)

/-- Actual original arc paths replace each retained completion edge, so a
suitable ONE-way completion is strong on EVERY original vertex. -/
theorem election_eleven_closure_ENTIRE_original_path_gives_ONE_way_STRONG {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true true))
    (returnPath : Reach network second first) :
    Strong (electionOriginalPoleClosure network first second true false) := by
  intro a b
  have path := strong a b
  induction path with
  | refl => exact .refl
  | @tail before after prior edge ih =>
    rcases edge with old | added | added
    · exact .tail ih (Or.inl old)
    · exact .tail ih (Or.inr (Or.inl added))
    · have replacement : Reach (electionOriginalPoleClosure network first second true false) second first :=
        reach_mono (fun _ _ arc => Or.inl arc) returnPath
      have atEndpoints : Reach (electionOriginalPoleClosure network first second true false) before after := by
        simpa only [added.2.1,added.2.2] using replacement
      exact reach_trans ih atEndpoints

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Retaining just ONE original pole arc preserves the complete undirected
support of the bidirected completion, including every original network edge. -/
theorem election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT {V : Type}
    (network : V→V→Prop) (first second : V) :
    UndirectedSupport (electionOriginalPoleClosure network first second true false)=
      UndirectedSupport (electionOriginalPoleClosure network first second true true) := by
  funext a b
  apply propext
  constructor
  · intro edge
    refine ⟨edge.1,?_⟩
    rcases edge.2 with direct | reverse
    · rcases direct with old | added | impossible
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr (Or.inl added))
      · cases impossible.1
    · rcases reverse with old | added | impossible
      · exact Or.inr (Or.inl old)
      · exact Or.inr (Or.inr (Or.inl added))
      · cases impossible.1
  · intro edge
    refine ⟨edge.1,?_⟩
    rcases edge.2 with direct | reverse
    · rcases direct with old | added | added
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr (Or.inl added))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,added.2.2,added.2.1⟩))
    · rcases reverse with old | added | added
      · exact Or.inr (Or.inl old)
      · exact Or.inr (Or.inr (Or.inl added))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl,added.2.2,added.2.1⟩))

/-- An actual strong one-way completion is an original proper/every-root-valid
block whenever its bidirected completion is. Looplessness, original robust
support, every literal root reduction and distinct poles are all retained. -/
theorem election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (large : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true))
    (strong : Strong (electionOriginalPoleClosure network first second true false)) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) := by
  have subset : ∀ a b,electionOriginalPoleClosure network first second true false a b→
      electionOriginalPoleClosure network first second true true a b := by
    intro a b edge
    rcases edge with old | added | impossible
    · exact Or.inl old
    · exact Or.inr (Or.inl added)
    · cases impossible.1
  have robust : RobustSupport (electionOriginalPoleClosure network first second true false) (fun _ => True) := by
    unfold RobustSupport
    rw [election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT]
    exact large.1.2.2.1
  exact ⟨⟨(fun v edge => large.1.1 v (subset v v edge)),strong,robust,
    election_eleven_closure_ENTIRE_every_root_STRONG_spanning_edge_subgraph vertices _ _ subset strong large.1.2.2.2⟩,large.2⟩

/-- EVERY genuinely connected original two-pole network with an accepted
bidirected completion has an accepted ONE-way completion. This rules out the
spurious bidirected-only semantic case by actual graph/root arguments, without
assuming the proposed accepted-network grammar or eleven-state table. -/
theorem election_eleven_closure_ENTIRE_connected_original_BIDIRECTED_accept_IMPLIES_one_way_accept {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true)) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) ∨
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) := by
  have paths := election_eleven_closure_ENTIRE_connected_bidirected_STRONG_HAS_original_ONE_way_path network first second connected accepted.1.2.1
  rcases paths with forward | backward
  · have swapped : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network second first true true) := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact accepted
    have strong := election_eleven_closure_ENTIRE_original_path_gives_ONE_way_STRONG network second first swapped.1.2.1 forward
    have block := election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK vertices network second first swapped strong
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at block
    exact Or.inr block
  · exact Or.inl (election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK vertices network first second accepted
      (election_eleven_closure_ENTIRE_original_path_gives_ONE_way_STRONG network first second accepted.1.2.1 backward))

/-- The actual original MSO code's three closure bits obey the derived
bidirected-implies-one-way law on EVERY connected original two-pole network. -/
theorem election_eleven_closure_ENTIRE_actual_FULL_native_BITS_bidirected_IMPLIES_one_way {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second) :
    (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2=true→
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).1=true ∨
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.1=true := by
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices]
  change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true))=true→
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false))=true ∨
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true))=true
  intro accepted
  rcases election_eleven_closure_ENTIRE_connected_original_BIDIRECTED_accept_IMPLIES_one_way_accept vertices network first second connected
    (of_decide_eq_true accepted) with forward | backward
  · exact Or.inl (decide_eq_true forward)
  · exact Or.inr (decide_eq_true backward)

/-- The actual full original finite code NEVER has closure signature EIGHT
on an independently connected two-pole network. This is an all-size semantic
exclusion, not a bounded network test or an assumed five/eleven-state grammar. -/
theorem election_eleven_closure_ENTIRE_actual_connected_FULL_native_signature_NE_EIGHT {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))≠8 := by
  have finiteBits : ∀ forward backward bidirected : Bool,
      (bidirected=true→forward=true ∨ backward=true)→
        electionOriginalNetworkClosureTag (forward,backward,bidirected)≠8 := by
    intro forward backward bidirected
    cases forward <;> cases backward <;> cases bidirected <;> simp [electionOriginalNetworkClosureTag]
  exact finiteBits _ _ _ (election_eleven_closure_ENTIRE_actual_FULL_native_BITS_bidirected_IMPLIES_one_way vertices network first second connected)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual independent terminal-irreducible Gamma network has the
derived no-EIGHT semantic signature. RAW connectivity is taken from the
original physical network stock, rather than an accepted-grammar premise. -/
theorem election_eleven_closure_ENTIRE_original_Gamma_factor_native_signature_NE_EIGHT {U : Type}
    (vertices : FiniteListing U) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))≠8 :=
  election_eleven_closure_ENTIRE_actual_connected_FULL_native_signature_NE_EIGHT (sumListing (finListing 2) vertices)
    factor.val (Sum.inl 0) (Sum.inl 1) (factor.property.2.1 _ _)

/-- All original physical Gamma graph/native fibres at semantic signature
EIGHT are genuinely empty, for BOTH actual pole actions and ALL private stocks. -/
theorem election_eleven_closure_ENTIRE_actual_physical_Gamma_signature_EIGHT_count_ZERO {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState)
    (eight : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=8) :
    electionSPActualGammaNativeCount vertices permutation exchange state=0 := by
  unfold electionSPActualGammaNativeCount
  apply cardinality_empty
  intro graph
  have excluded := election_eleven_closure_ENTIRE_original_Gamma_factor_native_signature_NE_EIGHT vertices graph.val.val
  rw [graph.property] at excluded
  exact excluded eight

/-- EVERY original numerical inventory and BOTH pole modes of the actual
unfuelled Gamma evaluator have exact ZERO at signature EIGHT. This includes
empty private stocks and all unused inventory bounds. No desired grammar occurs. -/
theorem election_eleven_closure_ENTIRE_actual_unfuelled_numeric_Gamma_signature_EIGHT_ZERO
    (profile : NumericCycleProfile) (exchange : Bool) (code : ElectionSPFiniteNetworkState)
    (eight : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature code.val)=8) :
    electionSPNumericGammaEvaluator profile exchange code=0 := by
  rw [election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count,
    election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count]
  exact election_eleven_closure_ENTIRE_actual_physical_Gamma_signature_EIGHT_count_ZERO
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange code.val eight

/-- The actual complete RMT Gamma source getter is ZERO at signature EIGHT,
including every generated and ungenerated full native code. Auxiliary edgeless
UNIT/SET operators are separate stocks and are not discarded by this theorem. -/
theorem election_eleven_closure_ENTIRE_complete_RMT_Gamma_getter_signature_EIGHT_ZERO
    (profile : NumericCycleProfile) (exchange : Bool) (state : ElectionOriginalBlockFiniteState)
    (eight : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=8) :
    electionRMTCompleteNumericGammaNativeGetter profile exchange state=0 := by
  unfold electionRMTCompleteNumericGammaNativeGetter
  by_cases generated : ElectionSPGeneratedState state
  · rw [dite_eq_left generated]
    exact election_eleven_closure_ENTIRE_actual_unfuelled_numeric_Gamma_signature_EIGHT_ZERO profile exchange ⟨state,generated⟩ eight
  · rw [dite_eq_right generated]

/-- An ENTIRE independent Gamma-column product with any impossible EIGHT
code is zero. All other original factors, pole actions and arbitrary genuine
private inventories remain in the product; no phase/zero short circuit is assumed. -/
theorem election_eleven_closure_ENTIRE_WHOLE_Gamma_column_PRODUCT_with_EIGHT_ZERO {I : Type}
    (indices : FiniteListing I) (profiles : I→NumericCycleProfile) (exchange : I→Bool)
    (codes : I→ElectionOriginalBlockFiniteState)
    (bad : ∃ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))=8) :
    (indices.elements.map (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod=0 := by
  obtain ⟨i,eight⟩ := bad
  apply list_product_zero_member
  exact List.mem_map.mpr ⟨i,indices.complete i,
    election_eleven_closure_ENTIRE_complete_RMT_Gamma_getter_signature_EIGHT_ZERO (profiles i) (exchange i) (codes i) eight⟩

/-- Exact WHOLE native Gamma-word weighted sum after the DERIVED EIGHT
exclusion. Every unrestricted original native word is evaluated; only proved
zero contributions are removed. This is not the unproved eleven-state reduction. -/
theorem election_eleven_closure_ENTIRE_WHOLE_Gamma_WORD_SUM_safe_EIGHT_exclusion {I : Type}
    (indices : FiniteListing I) (profiles : I→NumericCycleProfile) (exchange : I→Bool)
    (words : List (I→ElectionOriginalBlockFiniteState)) (weight : (I→ElectionOriginalBlockFiniteState)→Nat) :
    (words.map (fun codes => weight codes*(indices.elements.map
      (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod)).sum=
      ((words.filter (fun codes => decide (∀ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))≠8))).map
        (fun codes => weight codes*(indices.elements.map
          (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod)).sum := by
  induction words with
  | nil => rfl
  | cons codes rest ih =>
    by_cases good : ∀ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))≠8
    · simp only [List.filter_cons,decide_eq_true good,ite_true,List.map_cons,List.sum_cons,ih]
    · have bad : ∃ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))=8 := by
        apply Classical.byContradiction
        intro absent
        exact good (fun i same => absent ⟨i,same⟩)
      simp only [List.filter_cons,decide_eq_false good,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        election_eleven_closure_ENTIRE_WHOLE_Gamma_column_PRODUCT_with_EIGHT_ZERO indices profiles exchange codes bad,Nat.mul_zero,Nat.zero_add,ih]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual period iteration in the original SCC source row constructs
a Gamma tuple of strictly positive original graph order. The literal range,
anchor division and sorted full selected tuple are retained; no grammar/count
or positivity premise on a supplied callback is used. -/
theorem election_program_domain_ENTIRE_actual_source_Gamma_query_ORDER_positive
    (largest period : Nat) (selected : List Nat) (member : period∈List.range' 1 largest) :
    0<(standaloneUnlabeledGamma period largest selected).sum := by
  have range := List.mem_range'.mp member
  have periodPositive : 0<period := by omega
  have bound : period≤largest := by omega
  have firstPositive := Nat.div_pos bound periodPositive
  unfold standaloneUnlabeledGamma
  rw [sorted_mass_list_total,List.sum_cons]
  omega

/-- The complete source item loops observe source callbacks ONLY at positive
orders. The entire original tuple, scalar, sign, child/output item loops and
all zero skips remain. This permits explicit zero-order error domains without
pretending that a mathematical empty graph count is a private source call. -/
theorem election_program_domain_ENTIRE_source_TERMS_only_observe_positive_ORDER_queries
    (ordinary : Nat→List Nat→Int) (first second : List Nat→Int)
    (blocks : List Nat→FiniteWeightedTable (List Nat)) (word : List Nat)
    (agree : ∀ gamma,0<gamma.sum→first gamma=second gamma) :
    electionMixedSourceDictionaryTerms ordinary first blocks word=electionMixedSourceDictionaryTerms ordinary second blocks word := by
  unfold electionMixedSourceDictionaryTerms
  by_cases empty : word=[]
  · rw [ite_eq_left empty,ite_eq_left empty]
  · rw [ite_eq_right empty,ite_eq_right empty]
    apply election_list_ENTIRE_flat_map_congr
    intro period member
    by_cases divides : word.getLast?.getD 0 % period=0
    · rw [ite_eq_left divides,ite_eq_left divides]
      apply election_list_ENTIRE_flat_map_congr
      intro selected _
      dsimp only
      rw [agree (standaloneUnlabeledGamma period (word.getLast?.getD 0) selected)
        (election_program_domain_ENTIRE_actual_source_Gamma_query_ORDER_positive _ _ _ member)]
    · rw [ite_eq_right divides,ite_eq_right divides]

/-- WHOLE literal source row is independent of any zero-order-only callback
extension. Empty input takes its original direct {-1} branch, with NO source
query, and every nonempty row queries only strictly positive original orders. -/
theorem election_program_domain_ENTIRE_source_WHOLE_row_zero_ORDER_extension_UNOBSERVED
    (ordinary : Nat→List Nat→Int) (sources : List Nat→Int)
    (blocks : List Nat→FiniteWeightedTable (List Nat)) (word : List Nat) (zeroExtension : Int) :
    electionMixedSourceDictionaryRow ordinary sources blocks word=
      electionMixedSourceDictionaryRow ordinary (fun gamma => if gamma.sum=0 then zeroExtension else sources gamma) blocks word := by
  have same := election_program_domain_ENTIRE_source_TERMS_only_observe_positive_ORDER_queries ordinary sources
    (fun gamma => if gamma.sum=0 then zeroExtension else sources gamma) blocks word
    (fun gamma positive => (ite_eq_right (Nat.ne_of_gt positive)).symm)
  unfold electionMixedSourceDictionaryRow
  rw [same]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Removing either original pole removes every newly added pole arc. -/
theorem election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original {V : Type}
    (network : V→V→Prop) (first second : V) (forward backward : Bool)
    (a b : V) (edge : deleteVertex (electionOriginalPoleClosure network first second forward backward) first a b) :
    network a b := by
  rcases edge.2.2 with old | added | added
  · exact old
  · exact False.elim (edge.1 added.2.1)
  · exact False.elim (edge.2.1 added.2.2)

/-- A genuine simple path cannot use BOTH opposite added pole arcs.
The entire vertex order is retained in one of the two one-way graphs. -/
theorem election_eleven_union_ENTIRE_actual_PATH_IN_one_way {V : Type}
    (network : V→V→Prop) (first second : V) {a b : V} {xs : List V}
    (path : Path (electionOriginalPoleClosure network first second true true) a xs b) :
    Walk (electionOriginalPoleClosure network first second true false) a xs b ∨
      Walk (electionOriginalPoleClosure network first second false true) a xs b := by
  induction path with
  | nil => exact Or.inl .nil
  | @cons a next b xs edge tail fresh ih =>
    rcases edge with old | added | added
    · exact ih.elim (fun rest => Or.inl (.cons (Or.inl old) rest))
        (fun rest => Or.inr (.cons (Or.inl old) rest))
    · have absent : first ∉ xs++[b] := by simpa only [added.2.1] using fresh
      have original := walk_mono (election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original network first second true true)
        (walk_avoiding_vertex (path_to_walk tail) absent)
      exact Or.inl (.cons (Or.inr (Or.inl added)) (walk_mono (fun _ _ arc => Or.inl arc) original))
    · have absent : second ∉ xs++[b] := by simpa only [added.2.1] using fresh
      have swapped : Walk (electionOriginalPoleClosure network second first true true) next xs b := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact path_to_walk tail
      have original := walk_mono (election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original network second first true true)
        (walk_avoiding_vertex swapped absent)
      exact Or.inr (.cons (Or.inr (Or.inr added)) (walk_mono (fun _ _ arc => Or.inl arc) original))

/-- Full bidirected reachability is exactly the union of the TWO actual
one-way reachabilities, with every original vertex and arc retained. -/
theorem election_eleven_union_ENTIRE_actual_REACH_IFF_one_way {V : Type}
    (network : V→V→Prop) (first second a b : V) :
    Reach (electionOriginalPoleClosure network first second true true) a b ↔
      Reach (electionOriginalPoleClosure network first second true false) a b ∨
      Reach (electionOriginalPoleClosure network first second false true) a b := by
  constructor
  · intro reach
    obtain ⟨xs,path⟩ := reach_has_path reach
    exact (election_eleven_union_ENTIRE_actual_PATH_IN_one_way network first second path).elim
      (fun walk => Or.inl (walk_to_reach walk)) (fun walk => Or.inr (walk_to_reach walk))
  · intro reach
    rcases reach with forward | backward
    · exact reach_mono (fun _ _ arc => arc.elim Or.inl (fun extra => extra.elim
        (fun added => Or.inr (Or.inl added)) (fun impossible => False.elim (Bool.false_ne_true impossible.1)))) forward
    · exact reach_mono (fun _ _ arc => arc.elim Or.inl (fun extra => extra.elim
        (fun impossible => False.elim (Bool.false_ne_true impossible.1)) (fun added => Or.inr (Or.inr added)))) backward

/-- The complete physical dominator predicate in the bidirected graph is
exactly the intersection of the two actual one-way dominator predicates. -/
theorem election_eleven_union_ENTIRE_actual_DOMINATES_IFF_BOTH_one_way {V : Type}
    (network : V→V→Prop) (first second root header target : V) :
    Dominates (electionOriginalPoleClosure network first second true true) root header target ↔
      Dominates (electionOriginalPoleClosure network first second true false) root header target ∧
      Dominates (electionOriginalPoleClosure network first second false true) root header target := by
  constructor
  · intro dom
    constructor
    · exact dominates_under_deletion (fun _ _ arc => arc.elim Or.inl (fun extra => extra.elim
        (fun added => Or.inr (Or.inl added)) (fun impossible => False.elim (Bool.false_ne_true impossible.1)))) dom
    · exact dominates_under_deletion (fun _ _ arc => arc.elim Or.inl (fun extra => extra.elim
        (fun impossible => False.elim (Bool.false_ne_true impossible.1)) (fun added => Or.inr (Or.inr added)))) dom
  · intro dom
    apply dominates_iff_paths.mpr
    intro xs path
    have nd := path_vertices_nodup path
    rcases election_eleven_union_ENTIRE_actual_PATH_IN_one_way network first second path with forward | backward
    · exact dominates_iff_paths.mp dom.1 xs (walk_nodup_is_path forward nd)
    · exact dominates_iff_paths.mp dom.2 xs (walk_nodup_is_path backward nd)

/-- A one-way completion path either is original or has an ORIGINAL prefix
to its added-arc tail and ORIGINAL suffix from its added-arc head. -/
theorem election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route {V : Type}
    (network : V→V→Prop) (first second a b : V)
    (reach : Reach (electionOriginalPoleClosure network first second true false) a b) :
    Reach network a b ∨ (Reach network a first ∧ Reach network second b) := by
  obtain ⟨xs,path⟩ := reach_has_path reach
  rcases walk_first_missing (F:=network) (path_to_walk path) with old | missing
  · exact Or.inl (walk_to_reach old)
  · obtain ⟨ps,qs,u,v,split,pre,edge,missing,post⟩ := missing
    rcases edge with old | added | impossible
    · exact False.elim (missing old)
    · have nd : ((ps++[u])++(qs++[b])).Nodup := by
        simpa [split,List.append_assoc] using path_vertices_nodup path
      have absent : first ∉ qs++[b] := by
        rw [←added.2.1]
        exact fun mem => (List.nodup_append.mp nd).2.2 u (by simp) u mem rfl
      have original := walk_mono (election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original network first second true false)
        (walk_avoiding_vertex post absent)
      exact Or.inr ⟨added.2.1 ▸ walk_to_reach pre,added.2.2 ▸ walk_to_reach original⟩
    · cases impossible.1

/-- BOTH actual one-way completions are strong exactly when the complete
original network itself is strong. No accepted-network grammar is assumed. -/
theorem election_eleven_union_ENTIRE_BOTH_one_way_STRONG_IFF_original_STRONG {V : Type}
    (network : V→V→Prop) (first second : V) :
    (Strong (electionOriginalPoleClosure network first second true false) ∧
      Strong (electionOriginalPoleClosure network first second false true)) ↔ Strong network := by
  constructor
  · intro pair a b
    have forward := election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route network first second a b (pair.1 a b)
    have swapped : Strong (electionOriginalPoleClosure network second first true false) := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact pair.2
    have backward := election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route network second first a b (swapped a b)
    rcases forward with old | forward
    · exact old
    rcases backward with old | backward
    · exact old
    exact reach_trans forward.1 backward.2
  · intro strong
    exact ⟨fun a b => reach_mono (fun _ _ edge => Or.inl edge) (strong a b),
      fun a b => reach_mono (fun _ _ edge => Or.inl edge) (strong a b)⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A simple path from a vertex to itself has no arcs. -/
theorem election_eleven_union_ENTIRE_PATH_self_list_empty {V : Type}
    (edges : V→V→Prop) (a : V) {xs : List V} (path : Path edges a xs a) : xs=[] := by
  cases path with
  | nil => rfl
  | cons edge tail fresh => exact False.elim (fresh (by simp))

/-- A simple path directly between the original poles can use a newly
added forward pole arc only as its sole arc. -/
theorem election_eleven_union_ENTIRE_pole_PATH_one_way_original_OR_direct {V : Type}
    (network : V→V→Prop) (first second : V) {xs : List V}
    (path : Path (electionOriginalPoleClosure network first second true false) first xs second) :
    Walk network first xs second ∨ xs=[first] := by
  rcases walk_first_missing (F:=network) (path_to_walk path) with old | missing
  · exact Or.inl old
  · obtain ⟨ps,qs,u,v,split,pre,edge,missing,post⟩ := missing
    rcases edge with old | added | impossible
    · exact False.elim (missing old)
    · rcases added with ⟨flag,fromEq,toEq⟩
      subst u
      subst v
      have nd : ((ps++[first])++(qs++[second])).Nodup := by
        simpa [split,List.append_assoc] using path_vertices_nodup path
      have emptyPre := election_eleven_union_ENTIRE_PATH_self_list_empty network first
        (walk_nodup_is_path pre (List.nodup_append.mp nd).1)
      have emptyPost := election_eleven_union_ENTIRE_PATH_self_list_empty
        (electionOriginalPoleClosure network first second true false) second
        (walk_nodup_is_path post (List.nodup_append.mp nd).2.1)
      exact Or.inr (by simpa [emptyPre,emptyPost] using split)
    · cases impossible.1

/-- Every original simple cycle of the bidirected graph is a complete
one-way cycle with exactly the same vertex population, or precisely the
new two-pole two-cycle. No other directed cycle is introduced jointly. -/
theorem election_eleven_union_ENTIRE_actual_CYCLE_one_way_OR_exact_TWO_poles {V : Type}
    (network : V→V→Prop) (first second : V) {a : V} {xs : List V}
    (cycle : SimpleCycle (electionOriginalPoleClosure network first second true true) a xs) :
    (∃ start ys,SimpleCycle (electionOriginalPoleClosure network first second true false) start ys ∧ xs.Perm ys) ∨
    (∃ start ys,SimpleCycle (electionOriginalPoleClosure network first second false true) start ys ∧ xs.Perm ys) ∨
    xs.Perm [first,second] := by
  rcases walk_all_or_missing (F:=electionOriginalPoleClosure network first second true false) cycle.walk with old | missing
  · exact Or.inl ⟨a,xs,⟨old,cycle.nonempty,cycle.nodup⟩,List.Perm.refl _⟩
  · obtain ⟨ps,qs,u,v,split,pre,edge,missing,post⟩ := missing
    rcases edge with old | added | added
    · exact False.elim (missing (Or.inl old))
    · exact False.elim (missing (Or.inr (Or.inl added)))
    · rcases added with ⟨flag,fromEq,toEq⟩
      subst u
      subst v
      have permutation : xs.Perm ((qs++ps)++[second]) := by
        simpa [split,List.append_assoc] using
          (List.perm_append_comm (l₁:=ps++[second]) (l₂:=qs))
      have rotated : Path (electionOriginalPoleClosure network first second true true) first (qs++ps) second :=
        walk_nodup_is_path (walk_append post pre) (permutation.nodup cycle.nodup)
      have finalPermutation : xs.Perm (second::(qs++ps)) := by
        exact permutation.trans (List.perm_append_comm (l₁:=qs++ps) (l₂:=[second]))
      have backArc : electionOriginalPoleClosure network first second false true second first :=
        Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
      rcases election_eleven_union_ENTIRE_actual_PATH_IN_one_way network first second rotated with forward | backward
      · have candidate := election_eleven_union_ENTIRE_pole_PATH_one_way_original_OR_direct network first second
          (walk_nodup_is_path forward (path_vertices_nodup rotated))
        rcases candidate with original | direct
        · exact Or.inr (Or.inl ⟨second,second::(qs++ps),
            ⟨.cons backArc (walk_mono (fun _ _ edge => Or.inl edge) original),by simp,
              finalPermutation.nodup cycle.nodup⟩,finalPermutation⟩)
        · exact Or.inr (Or.inr (by simpa [direct] using permutation))
      · exact Or.inr (Or.inl ⟨second,second::(qs++ps),
          ⟨.cons backArc backward,by simp,finalPermutation.nodup cycle.nodup⟩,finalPermutation⟩)

/-- Inserting an arc from a dominated tail cannot bypass the dominator.
This retains every original physical vertex and every original root path. -/
theorem election_eleven_union_ENTIRE_DOMINATOR_added_FROM_dominated_tail {V : Type}
    (edges : V→V→Prop) (root header target tail head : V)
    (targetDom : Dominates edges root header target)
    (tailDom : Dominates edges root header tail) :
    Dominates (insertEdge edges tail head) root header target := by
  apply dominates_iff_paths.mpr
  intro xs path
  rcases walk_first_missing (F:=edges) (path_to_walk path) with old | missing
  · exact dominates_iff_paths.mp targetDom xs (walk_nodup_is_path old (path_vertices_nodup path))
  · obtain ⟨ps,qs,u,v,split,pre,edge,missing,post⟩ := missing
    rcases edge with old | added
    · exact False.elim (missing old)
    · rcases added with ⟨fromEq,toEq⟩
      subst u
      subst v
      have nd : ((ps++[tail])++(qs++[target])).Nodup := by
        simpa [split,List.append_assoc] using path_vertices_nodup path
      have contains := dominates_iff_paths.mp tailDom ps (walk_nodup_is_path pre (List.nodup_append.mp nd).1)
      rw [split]
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using List.mem_append_left (qs++[target]) contains

/-- The actual missing reverse arc is a literal insertion into the whole
forward completion. -/
theorem election_eleven_union_ENTIRE_actual_GRAPH_reverse_insertion {V : Type}
    (network : V→V→Prop) (first second : V) :
    insertEdge (electionOriginalPoleClosure network first second true false) second first=
      electionOriginalPoleClosure network first second true true := by
  funext a b
  apply propext
  simp only [insertEdge,electionOriginalPoleClosure,Bool.false_eq_true,true_and,false_and,or_false,or_assoc]

/-- A cycle already present in the ORIGINAL graph has the SAME header in
both one-way completions. This header dominates the whole cycle after BOTH
arcs are added, by the exact full-path/dominator intersection theorem. -/
theorem election_eleven_union_ENTIRE_original_CYCLE_retains_WHOLE_header {V : Type}
    (network : V→V→Prop) (first second root : V) (strong : Strong network)
    (forward : HUreducible (electionOriginalPoleClosure network first second true false) root)
    (backward : HUreducible (electionOriginalPoleClosure network first second false true) root)
    {a : V} {xs : List V} (cycle : SimpleCycle network a xs) :
    ∃ header,header∈xs ∧ ∀ v,v∈xs→
      Dominates (electionOriginalPoleClosure network first second true true) root header v := by
  have forwardCycle : SimpleCycle (electionOriginalPoleClosure network first second true false) a xs :=
    ⟨walk_mono (fun _ _ edge => Or.inl edge) cycle.walk,cycle.nonempty,cycle.nodup⟩
  have backwardCycle : SimpleCycle (electionOriginalPoleClosure network first second false true) a xs :=
    ⟨walk_mono (fun _ _ edge => Or.inl edge) cycle.walk,cycle.nonempty,cycle.nodup⟩
  obtain ⟨d,dm,dh⟩ := hu_has_cycle_headers forward a xs forwardCycle
  obtain ⟨e,em,eh⟩ := hu_has_cycle_headers backward a xs backwardCycle
  have same : d=e := dominates_antisymm (strong root e)
    (dominates_under_deletion (fun _ _ edge => Or.inl edge) (dh e em))
    (dominates_under_deletion (fun _ _ edge => Or.inl edge) (eh d dm))
  subst e
  exact ⟨d,dm,fun v hv => (election_eleven_union_ENTIRE_actual_DOMINATES_IFF_BOTH_one_way network first second root d v).mpr ⟨dh v hv,eh v hv⟩⟩

/-- EVERY forward-completion cycle keeps a whole valid header after the
opposite arc is added, assuming the two original one-way root predicates. -/
theorem election_eleven_union_ENTIRE_one_way_CYCLE_retains_WHOLE_header {V : Type}
    (network : V→V→Prop) (first second root : V) (strong : Strong network)
    (forward : HUreducible (electionOriginalPoleClosure network first second true false) root)
    (backward : HUreducible (electionOriginalPoleClosure network first second false true) root)
    {a : V} {xs : List V}
    (cycle : SimpleCycle (electionOriginalPoleClosure network first second true false) a xs) :
    ∃ header,header∈xs ∧ ∀ v,v∈xs→
      Dominates (electionOriginalPoleClosure network first second true true) root header v := by
  by_cases contains : second∈xs
  · obtain ⟨d,dm,dh⟩ := hu_has_cycle_headers forward a xs cycle
    refine ⟨d,dm,?_⟩
    intro v hv
    rw [←election_eleven_union_ENTIRE_actual_GRAPH_reverse_insertion]
    exact election_eleven_union_ENTIRE_DOMINATOR_added_FROM_dominated_tail _ root d v second first (dh v hv) (dh second contains)
  · have original : SimpleCycle network a xs := by
      have deleted := cycle_delete_vertex cycle contains
      refine ⟨walk_mono ?_ deleted.walk,cycle.nonempty,cycle.nodup⟩
      intro u v edge
      rcases edge.2.2 with old | added | impossible
      · exact old
      · exact False.elim (edge.2.1 added.2.2)
      · cases impossible.1
    exact election_eleven_union_ENTIRE_original_CYCLE_retains_WHOLE_header network first second root strong forward backward original

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Domination by an actual pole is unchanged by ANY pole-arc completion,
because deleting that pole removes every new arc. -/
theorem election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed {V : Type}
    (network : V→V→Prop) (first second root target : V) (forward backward : Bool) :
    Dominates (electionOriginalPoleClosure network first second forward backward) root first target ↔
      Dominates network root first target := by
  constructor
  · exact dominates_under_deletion (fun _ _ edge => Or.inl edge)
  · intro dom
    rcases dom with same | same | avoided
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · refine Or.inr (Or.inr ?_)
      intro reach
      apply avoided
      exact reach_mono (fun u v edge => ⟨edge.1,edge.2.1,
        election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original network first second forward backward u v edge⟩) reach

/-- Under the TWO actual one-way HU predicates, all full-graph cycle
obligations except the new two-pole cycle are already discharged. The full
HU predicate is EXACTLY comparability of the original poles at this root. -/
theorem election_eleven_union_ENTIRE_WHOLE_HU_IFF_original_POLE_comparability {V : Type}
    (network : V→V→Prop) (first second root : V) (distinct : first≠second)
    (strong : Strong network)
    (forward : HUreducible (electionOriginalPoleClosure network first second true false) root)
    (backward : HUreducible (electionOriginalPoleClosure network first second false true) root) :
    HUreducible (electionOriginalPoleClosure network first second true true) root ↔
      Dominates network root first second ∨ Dominates network root second first := by
  constructor
  · intro full
    have pairCycle : SimpleCycle (electionOriginalPoleClosure network first second true true) first [first,second] :=
      ⟨.cons (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (.cons (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) .nil),by simp,by simp [distinct]⟩
    obtain ⟨d,member,header⟩ := hu_has_cycle_headers full first [first,second] pairCycle
    rcases (show d=first ∨ d=second by simpa using member) with same | same
    · subst d
      exact Or.inl ((election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed network first second root second true true).mp (header second (by simp)))
    · subst d
      have swapped : Dominates (electionOriginalPoleClosure network second first true true) root second first := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact header first (by simp)
      exact Or.inr ((election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed network second first root first true true).mp swapped)
  · intro comparable
    apply cycle_headers_hu
    intro a xs cycle
    rcases election_eleven_union_ENTIRE_actual_CYCLE_one_way_OR_exact_TWO_poles network first second cycle with old | old | two
    · obtain ⟨start,ys,oneWay,permutation⟩ := old
      obtain ⟨d,member,header⟩ := election_eleven_union_ENTIRE_one_way_CYCLE_retains_WHOLE_header network first second root strong forward backward oneWay
      exact ⟨d,permutation.mem_iff.mpr member,fun v hv => header v (permutation.mem_iff.mp hv)⟩
    · obtain ⟨start,ys,oneWay,permutation⟩ := old
      have swappedForward : HUreducible (electionOriginalPoleClosure network second first true false) root := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact backward
      have swappedBackward : HUreducible (electionOriginalPoleClosure network second first false true) root := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact forward
      have swappedCycle : SimpleCycle (electionOriginalPoleClosure network second first true false) start ys := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact oneWay
      obtain ⟨d,member,header⟩ := election_eleven_union_ENTIRE_one_way_CYCLE_retains_WHOLE_header network second first root strong swappedForward swappedBackward swappedCycle
      refine ⟨d,permutation.mem_iff.mpr member,?_⟩
      intro v hv
      rw [←election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange network first second true true]
      exact header v (permutation.mem_iff.mp hv)
    · rcases comparable with firstDom | secondDom
      · have completed := (election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed network first second root second true true).mpr firstDom
        refine ⟨first,two.mem_iff.mpr (by simp),?_⟩
        intro v hv
        rcases (show v=first ∨ v=second by simpa using two.mem_iff.mp hv) with same | same
        · subst v; exact dominates_self _ root first
        · subst v; exact completed
      · have completed : Dominates (electionOriginalPoleClosure network first second true true) root second first := by
          have swapped := (election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed network second first root first true true).mpr secondDom
          rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at swapped
          exact swapped
        refine ⟨second,two.mem_iff.mpr (by simp),?_⟩
        intro v hv
        rcases (show v=first ∨ v=second by simpa using two.mem_iff.mp hv) with same | same
        · subst v; exact completed
        · subst v; exact dominates_self _ root second

/-- Complete ORIGINAL graph acceptance of the bidirected completion,
under the two ORIGINAL one-way acceptances, is EXACTLY all-root comparability
in the unchanged physical network. Every other original block clause is
DERIVED, including original strongness, looplessness and robust support. -/
theorem election_eleven_union_ENTIRE_WHOLE_original_BLOCK_IFF_original_POLE_comparability {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (forward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false))
    (backward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true)) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) ↔
      ∀ root,Dominates network root first second ∨ Dominates network root second first := by
  have distinct : first≠second := by
    intro same
    exact forward.1.1 first (Or.inr (Or.inl ⟨rfl,rfl,same⟩))
  have strong := (election_eleven_union_ENTIRE_BOTH_one_way_STRONG_IFF_original_STRONG network first second).mp ⟨forward.1.2.1,backward.1.2.1⟩
  have rootLaw := fun root => election_eleven_union_ENTIRE_WHOLE_HU_IFF_original_POLE_comparability network first second root distinct strong
    (collapse_hu (forward.1.2.2.2 root)) (collapse_hu (backward.1.2.2.2 root))
  constructor
  · intro full root
    exact (rootLaw root).mp (collapse_hu (full.1.2.2.2 root))
  · intro comparable
    have fullStrong : Strong (electionOriginalPoleClosure network first second true true) :=
      fun a b => reach_mono (fun _ _ edge => Or.inl edge) (strong a b)
    have noLoops : ∀ v,¬electionOriginalPoleClosure network first second true true v v := by
      intro v edge
      rcases edge with old | added | added
      · exact forward.1.1 v (Or.inl old)
      · exact forward.1.1 v (Or.inr (Or.inl added))
      · exact distinct (added.2.2.symm.trans added.2.1)
    have robust : RobustSupport (electionOriginalPoleClosure network first second true true) (fun _ => True) := by
      unfold RobustSupport
      rw [←election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT]
      exact forward.1.2.2.1
    refine ⟨⟨noLoops,fullStrong,robust,?_⟩,forward.2⟩
    intro root
    exact (finite_collapse_iff_hu vertices.elements vertices.complete (fullStrong root)).mpr ((rootLaw root).mpr (comparable root))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The entire actual pole-deleted graph is the ORIGINAL deleted graph. -/
theorem election_eleven_union_ENTIRE_deleted_FIRST_graph_IS_original {V : Type}
    (network : V→V→Prop) (first second : V) (forward backward : Bool) :
    deleteVertex (electionOriginalPoleClosure network first second forward backward) first=
      deleteVertex network first := by
  funext a b
  apply propext
  constructor
  · intro edge
    exact ⟨edge.1,edge.2.1,election_eleven_union_ENTIRE_deleted_FIRST_pole_arc_IS_original network first second forward backward a b edge⟩
  · intro edge
    exact ⟨edge.1,edge.2.1,Or.inl edge.2.2⟩

/-- The forward pole arc forces the complete ORIGINAL second-pole deleted
SCC to have entry second. A root in that SCC can satisfy the opposite
one-way HU predicate only if second dominates first in the ORIGINAL graph.
The witness cycle and all its physical vertices are constructed from original
paths, rather than postulated by an accepted-network grammar. -/
theorem election_eleven_union_ENTIRE_actual_deleted_SCC_root_FORCES_original_POLE_DOMINATOR {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second root : V)
    (distinct : first≠second) (strong : Strong network)
    (forwardAtFirst : HUreducible (electionOriginalPoleClosure network first second true false) first)
    (backwardAtRoot : HUreducible (electionOriginalPoleClosure network first second false true) root)
    (rootInside : DeletedSCC network first second root) :
    Dominates network root second first := by
  have forwardStrong : Strong (electionOriginalPoleClosure network first second true false) :=
    fun a b => reach_mono (fun _ _ edge => Or.inl edge) (strong a b)
  have classSame : DeletedSCC (electionOriginalPoleClosure network first second true false) first second=
      DeletedSCC network first second := by
    funext v
    unfold DeletedSCC
    rw [election_eleven_union_ENTIRE_deleted_FIRST_graph_IS_original]
  obtain ⟨k,inK,dom,entry⟩ := hu_deleted_scc_unique_entry vertices.elements vertices.complete
    (forwardStrong first) forwardAtFirst (Ne.symm distinct)
  rw [classSame] at inK dom entry
  have outsideFirst : ¬DeletedSCC network first second first := fun h => h.1 rfl
  have insideSecond : DeletedSCC network first second second := ⟨Ne.symm distinct,sameSCC_refl _ second⟩
  have entryIsSecond : second=k := entry first second outsideFirst insideSecond (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  have originalEntry : ∀ u v,¬DeletedSCC network first second u→DeletedSCC network first second v→network u v→v=second := by
    intro u v outside inside edge
    exact (entry u v outside inside (Or.inl edge)).trans entryIsSecond.symm
  obtain ⟨xs,path,outside⟩ := path_to_common_entry originalEntry outsideFirst (strong first second)
  have permutation : (xs++[second]).Perm (second::xs) := List.perm_append_comm
  have cycle : SimpleCycle (electionOriginalPoleClosure network first second false true) second (second::xs) :=
    ⟨.cons (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) (walk_mono (fun _ _ edge => Or.inl edge) (path_to_walk path)),
      by simp,permutation.nodup (path_vertices_nodup path)⟩
  have firstMember : first∈xs :=
    (show first∈xs ∨ first=second by simpa using path_start_mem path).resolve_right distinct
  obtain ⟨d,member,header⟩ := hu_has_cycle_headers backwardAtRoot second (second::xs) cycle
  rcases List.mem_cons.mp member with same | member
  · subst d
    have completed : Dominates (electionOriginalPoleClosure network second first true false) root second first := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact header first (List.mem_cons.mpr (Or.inr firstMember))
    exact (election_eleven_union_ENTIRE_original_POLE_DOMINATOR_IFF_completed network second first root first true false).mp completed
  · have outsideHeader := outside d member
    have insidePath := deleted_scc_strong rootInside insideSecond
    have avoiding : Reach (deleteVertex (electionOriginalPoleClosure network first second false true) d) root second := by
      apply reach_mono (h:=insidePath)
      intro u v edge
      exact ⟨(fun same => outsideHeader (same ▸ edge.1)),
        (fun same => outsideHeader (same ▸ edge.2.1)),Or.inl edge.2.2⟩
    rcases header second (by simp) with same | same | impossible
    · subst d
      exact False.elim (outsideHeader rootInside)
    · subst d
      exact False.elim (outsideHeader insideSecond)
    · exact False.elim (impossible avoiding)

/-- Every original root that reaches BOTH poles while avoiding the other
belongs to one of their actual opposite pole-deleted SCCs. The source is the
complete original strong graph, not an assumed network decomposition. -/
theorem election_eleven_union_ENTIRE_incomparable_root_IN_actual_pole_deleted_SCC {V : Type}
    (network : V→V→Prop) (first second root : V) (distinct : first≠second)
    (strong : Strong network)
    (notFirst : ¬Dominates network root first second)
    (notSecond : ¬Dominates network root second first) :
    DeletedSCC network second first root ∨ DeletedSCC network first second root := by
  have rootNeFirst : root≠first := fun same => notFirst (Or.inl same.symm)
  have rootNeSecond : root≠second := fun same => notSecond (Or.inl same.symm)
  have toFirst : Reach (deleteVertex network second) root first :=
    Classical.byContradiction (fun no => notSecond (Or.inr (Or.inr no)))
  have toSecond : Reach (deleteVertex network first) root second :=
    Classical.byContradiction (fun no => notFirst (Or.inr (Or.inr no)))
  obtain ⟨xs,path⟩ := reach_has_path (strong first root)
  by_cases contains : second∈xs++[root]
  · obtain ⟨ps,qs,pre,post,split,subset⟩ := path_split path contains
    have absent := path_split_disjoint path split distinct (path_start_mem pre)
    have fromSecond := walk_to_reach (walk_avoiding_vertex (path_to_walk post) absent)
    exact Or.inr ⟨rootNeFirst,fromSecond,toSecond⟩
  · have fromFirst := walk_to_reach (walk_avoiding_vertex (path_to_walk path) contains)
    exact Or.inl ⟨rootNeSecond,fromFirst,toFirst⟩

/-- BOTH one-way all-root HU predicates FORCE the exact original pole
comparability obstruction to vanish at EVERY original root. This is the
all-size graph-derived implication, with no eleven-state or grammar premise. -/
theorem election_eleven_union_ENTIRE_BOTH_one_way_ALL_roots_FORCE_original_POLE_comparability {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (distinct : first≠second) (strong : Strong network)
    (forward : ∀ root,HUreducible (electionOriginalPoleClosure network first second true false) root)
    (backward : ∀ root,HUreducible (electionOriginalPoleClosure network first second false true) root) :
    ∀ root,Dominates network root first second ∨ Dominates network root second first := by
  intro root
  by_cases firstDom : Dominates network root first second
  · exact Or.inl firstDom
  by_cases secondDom : Dominates network root second first
  · exact Or.inr secondDom
  have regions := election_eleven_union_ENTIRE_incomparable_root_IN_actual_pole_deleted_SCC network first second root distinct strong firstDom secondDom
  rcases regions with firstRegion | secondRegion
  · have forwardAtSecond : HUreducible (electionOriginalPoleClosure network second first true false) second := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact backward second
    have backwardAtRoot : HUreducible (electionOriginalPoleClosure network second first false true) root := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact forward root
    exact False.elim (firstDom (election_eleven_union_ENTIRE_actual_deleted_SCC_root_FORCES_original_POLE_DOMINATOR vertices network second first root (Ne.symm distinct) strong forwardAtSecond backwardAtRoot firstRegion))
  · exact False.elim (secondDom (election_eleven_union_ENTIRE_actual_deleted_SCC_root_FORCES_original_POLE_DOMINATOR vertices network first second root distinct strong (forward first) (backward root) secondRegion))

/-- EVERY original two-pole network accepted in BOTH one-way completions
is accepted in the bidirected completion. ALL original proper-block clauses,
physical populations and literal root reductions are derived unconditionally. -/
theorem election_eleven_union_ENTIRE_BOTH_original_ONE_way_accept_IMPLIES_BIDIRECTED_accept {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (forward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false))
    (backward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true)) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) := by
  apply (election_eleven_union_ENTIRE_WHOLE_original_BLOCK_IFF_original_POLE_comparability vertices network first second forward backward).mpr
  have distinct : first≠second := by
    intro same
    exact forward.1.1 first (Or.inr (Or.inl ⟨rfl,rfl,same⟩))
  exact election_eleven_union_ENTIRE_BOTH_one_way_ALL_roots_FORCE_original_POLE_comparability vertices network first second distinct
    ((election_eleven_union_ENTIRE_BOTH_one_way_STRONG_IFF_original_STRONG network first second).mp ⟨forward.1.2.1,backward.1.2.1⟩)
    (fun root => collapse_hu (forward.1.2.2.2 root)) (fun root => collapse_hu (backward.1.2.2.2 root))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH actual one-way native closure bits force the actual bidirected
bit. The proof is over the original graph and ALL root reductions. -/
theorem election_eleven_union_ENTIRE_actual_FULL_native_BITS_BOTH_one_way_IMPLIES_bidirected {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) :
    (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).1=true→
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.1=true→
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2=true := by
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices]
  change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false))=true→
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true))=true→
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true))=true
  intro forward backward
  exact decide_eq_true (election_eleven_union_ENTIRE_BOTH_original_ONE_way_accept_IMPLIES_BIDIRECTED_accept vertices network first second
    (of_decide_eq_true forward) (of_decide_eq_true backward))

/-- Signature SIX is impossible for EVERY original native graph code,
including graphs with arbitrary original support and private populations. -/
theorem election_eleven_union_ENTIRE_actual_FULL_native_signature_NE_SIX {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))≠6 := by
  have bits : ∀ forward backward bidirected : Bool,
      (forward=true→backward=true→bidirected=true)→
        electionOriginalNetworkClosureTag (forward,backward,bidirected)≠6 := by
    intro forward backward bidirected
    cases forward <;> cases backward <;> cases bidirected <;> simp [electionOriginalNetworkClosureTag]
  exact bits _ _ _ (election_eleven_union_ENTIRE_actual_FULL_native_BITS_BOTH_one_way_IMPLIES_bidirected vertices network first second)

/-- The ENTIRE original connected network signature lies in the derived
six base tags, including rejection ZERO. No proposed eleven classifier occurs. -/
theorem election_eleven_union_ENTIRE_actual_connected_native_signature_IN_SIX_base_tags {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))∈[0,2,4,10,12,14] := by
  have bits : ∀ forward backward bidirected : Bool,
      (forward=true→backward=true→bidirected=true)→
      (bidirected=true→forward=true ∨ backward=true)→
        electionOriginalNetworkClosureTag (forward,backward,bidirected)∈[0,2,4,10,12,14] := by
    intro forward backward bidirected
    cases forward <;> cases backward <;> cases bidirected <;> simp [electionOriginalNetworkClosureTag]
  exact bits _ _ _ (election_eleven_union_ENTIRE_actual_FULL_native_BITS_BOTH_one_way_IMPLIES_bidirected vertices network first second)
    (election_eleven_closure_ENTIRE_actual_FULL_native_BITS_bidirected_IMPLIES_one_way vertices network first second connected)

/-- EVERY accepted connected original network has one of the original
FIVE displayed base signatures. This does not assume or certify the eleven
residual refinements, factor closure or constructor transition tables. -/
theorem election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))≠0) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))∈[2,4,10,12,14] := by
  exact (List.mem_cons.mp (election_eleven_union_ENTIRE_actual_connected_native_signature_IN_SIX_base_tags vertices network first second connected)).resolve_left accepted

/-- ALL genuine physical terminal-irreducible Gamma factors satisfy the
six-tag law, from RAW original stock connectivity and original graph proofs. -/
theorem election_eleven_union_ENTIRE_original_Gamma_factor_native_signature_IN_SIX_base_tags {U : Type}
    (vertices : FiniteListing U) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))∈[0,2,4,10,12,14] :=
  election_eleven_union_ENTIRE_actual_connected_native_signature_IN_SIX_base_tags (sumListing (finListing 2) vertices)
    factor.val (Sum.inl 0) (Sum.inl 1) (factor.property.2.1 _ _)

/-- Exact original Gamma physical fibres outside the six derived base tags
are EMPTY under BOTH pole actions and ALL independent private populations. -/
theorem election_eleven_union_ENTIRE_actual_physical_Gamma_OUTSIDE_SIX_base_tags_count_ZERO {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState)
    (outside : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)∉[0,2,4,10,12,14]) :
    electionSPActualGammaNativeCount vertices permutation exchange state=0 := by
  unfold electionSPActualGammaNativeCount
  apply cardinality_empty
  intro graph
  have accepted := election_eleven_union_ENTIRE_original_Gamma_factor_native_signature_IN_SIX_base_tags vertices graph.val.val
  rw [graph.property] at accepted
  exact outside accepted

/-- The genuine unfuelled numeric Gamma evaluator has exact ZERO outside
the graph-derived six-tag domain, on EVERY profile and BOTH pole modes. -/
theorem election_eleven_union_ENTIRE_actual_unfuelled_numeric_Gamma_OUTSIDE_SIX_base_tags_ZERO
    (profile : NumericCycleProfile) (exchange : Bool) (code : ElectionSPFiniteNetworkState)
    (outside : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature code.val)∉[0,2,4,10,12,14]) :
    electionSPNumericGammaEvaluator profile exchange code=0 := by
  rw [election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count,
    election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count]
  exact election_eleven_union_ENTIRE_actual_physical_Gamma_OUTSIDE_SIX_base_tags_count_ZERO
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange code.val outside

/-- EVERY generated or ungenerated full RMT Gamma getter vanishes outside
the derived domain. Independent UNIT/SET edgeless stocks remain untouched. -/
theorem election_eleven_union_ENTIRE_complete_RMT_Gamma_getter_OUTSIDE_SIX_base_tags_ZERO
    (profile : NumericCycleProfile) (exchange : Bool) (state : ElectionOriginalBlockFiniteState)
    (outside : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)∉[0,2,4,10,12,14]) :
    electionRMTCompleteNumericGammaNativeGetter profile exchange state=0 := by
  unfold electionRMTCompleteNumericGammaNativeGetter
  by_cases generated : ElectionSPGeneratedState state
  · rw [dite_eq_left generated]
    exact election_eleven_union_ENTIRE_actual_unfuelled_numeric_Gamma_OUTSIDE_SIX_base_tags_ZERO profile exchange ⟨state,generated⟩ outside
  · rw [dite_eq_right generated]

/-- An ENTIRE independent Gamma-column product outside the DERIVED domain
is zero, with every other physical factor and original profile unchanged. -/
theorem election_eleven_union_ENTIRE_WHOLE_Gamma_column_PRODUCT_OUTSIDE_SIX_base_tags_ZERO {I : Type}
    (indices : FiniteListing I) (profiles : I→NumericCycleProfile) (exchange : I→Bool)
    (codes : I→ElectionOriginalBlockFiniteState)
    (bad : ∃ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))∉[0,2,4,10,12,14]) :
    (indices.elements.map (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod=0 := by
  obtain ⟨i,outside⟩ := bad
  apply list_product_zero_member
  exact List.mem_map.mpr ⟨i,indices.complete i,
    election_eleven_union_ENTIRE_complete_RMT_Gamma_getter_OUTSIDE_SIX_base_tags_ZERO (profiles i) (exchange i) (codes i) outside⟩

/-- WHOLE arbitrary original native Gamma-word weighted sums are exactly
restricted to the derived six base tags. ALL impossible contributions are
proved zero; raw rejection ZERO remains and no eleven-state grammar is assumed. -/
theorem election_eleven_union_ENTIRE_WHOLE_Gamma_WORD_SUM_exact_SIX_base_tags {I : Type}
    (indices : FiniteListing I) (profiles : I→NumericCycleProfile) (exchange : I→Bool)
    (words : List (I→ElectionOriginalBlockFiniteState)) (weight : (I→ElectionOriginalBlockFiniteState)→Nat) :
    (words.map (fun codes => weight codes*(indices.elements.map
      (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod)).sum=
      ((words.filter (fun codes => decide (∀ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))∈[0,2,4,10,12,14]))).map
        (fun codes => weight codes*(indices.elements.map
          (fun i => electionRMTCompleteNumericGammaNativeGetter (profiles i) (exchange i) (codes i))).prod)).sum := by
  induction words with
  | nil => rfl
  | cons codes rest ih =>
    by_cases good : ∀ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))∈[0,2,4,10,12,14]
    · simp only [List.filter_cons,decide_eq_true good,ite_true,List.map_cons,List.sum_cons,ih]
    · have bad : ∃ i,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes i))∉[0,2,4,10,12,14] := by
        apply Classical.byContradiction
        intro absent
        exact good (fun i => Classical.byContradiction (fun outside => absent ⟨i,outside⟩))
      simp only [List.filter_cons,decide_eq_false good,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        election_eleven_union_ENTIRE_WHOLE_Gamma_column_PRODUCT_OUTSIDE_SIX_base_tags_ZERO indices profiles exchange codes bad,Nat.mul_zero,Nat.zero_add,ih]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual exterior vertices together with the TWO original attachment
poles. No other physical child vertex is traversed by an exterior route. -/
def electionOriginalTwoBoundaryExterior {U V : Type} (embed : U→V) (first second : U) (v : V) : Prop :=
  v=embed first ∨ v=embed second ∨ ¬∃ w,embed w=v

def electionOriginalTwoBoundaryRoute {U V : Type} (parent : V→V→Prop)
    (embed : U→V) (first second a b : U) : Prop :=
  Reach (inside parent (electionOriginalTwoBoundaryExterior embed first second)) (embed a) (embed b)

/-- Every genuine exterior route avoids EVERY other retained child vertex. -/
theorem election_factor_ENTIRE_exterior_route_AVOIDS_retained_vertex {U V : Type}
    (parent : V→V→Prop) (embed : U→V) (injective : ∀ a b,embed a=embed b→a=b)
    (first second removed a b : U) (firstNe : first≠removed) (secondNe : second≠removed)
    (route : electionOriginalTwoBoundaryRoute parent embed first second a b) :
    Reach (deleteVertex parent (embed removed)) (embed a) (embed b) := by
  have avoids : ∀ v,electionOriginalTwoBoundaryExterior embed first second v→v≠embed removed := by
    intro v member same
    subst v
    rcases member with same | same | outside
    · exact firstNe (injective _ _ same).symm
    · exact secondNe (injective _ _ same).symm
    · exact outside ⟨removed,rfl⟩
  exact reach_mono (fun u v edge => ⟨avoids u edge.1,avoids v edge.2.1,edge.2.2⟩) route

/-- Original parent dominators pull back through ALL real child arcs and
both actual exterior routes, retaining exact deleted-vertex path semantics. -/
theorem election_factor_ENTIRE_parent_DOMINATOR_pullback_THROUGH_actual_routes {U V : Type}
    (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V)
    (injective : ∀ a b,embed a=embed b→a=b)
    (edges : ∀ a b,child a b→parent (embed a) (embed b))
    (first second : U) (forward backward : Bool)
    (forwardRoute : forward=true→electionOriginalTwoBoundaryRoute parent embed first second first second)
    (backwardRoute : backward=true→electionOriginalTwoBoundaryRoute parent embed first second second first)
    (root header target : U) (dom : Dominates parent (embed root) (embed header) (embed target)) :
    Dominates (electionOriginalPoleClosure child first second forward backward) root header target := by
  rcases dom with same | same | avoided
  · exact Or.inl (injective _ _ same)
  · exact Or.inr (Or.inl (injective _ _ same))
  · refine Or.inr (Or.inr ?_)
    intro path
    apply avoided
    apply reach_lift embed (path:=path)
    intro a b edge
    rcases edge.2.2 with old | added | added
    · exact reach_edge ⟨(fun same => edge.1 (injective _ _ same)),
        (fun same => edge.2.1 (injective _ _ same)),edges a b old⟩
    · have firstNe : first≠header := by simpa only [added.2.1] using edge.1
      have secondNe : second≠header := by simpa only [added.2.2] using edge.2.1
      have lift := election_factor_ENTIRE_exterior_route_AVOIDS_retained_vertex parent embed injective first second header first second firstNe secondNe (forwardRoute added.1)
      simpa only [added.2.1,added.2.2] using lift
    · have firstNe : first≠header := by simpa only [added.2.2] using edge.2.1
      have secondNe : second≠header := by simpa only [added.2.1] using edge.1
      have lift := election_factor_ENTIRE_exterior_route_AVOIDS_retained_vertex parent embed injective first second header second first firstNe secondNe (backwardRoute added.1)
      simpa only [added.2.1,added.2.2] using lift

/-- Actual two-boundary exterior replacement preserves the COMPLETE rooted
HU predicate. Headers are obtained in the original parent SCC, proved to lie
on the actual child cycle, and transported through genuine exterior paths.
No accepted-factor language, child validity or desired grammar is assumed. -/
theorem election_factor_ENTIRE_WHOLE_original_parent_HU_TO_actual_closed_child_HU {U V : Type}
    (vertices : FiniteListing V) (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V)
    (injective : ∀ a b,embed a=embed b→a=b)
    (edges : ∀ a b,child a b→parent (embed a) (embed b))
    (first second : U) (forward backward : Bool)
    (forwardRoute : forward=true→electionOriginalTwoBoundaryRoute parent embed first second first second)
    (backwardRoute : backward=true→electionOriginalTwoBoundaryRoute parent embed first second second first)
    (root : U) (toPole : Reach child root first ∨ Reach child root second)
    (valid : HUreducible parent (embed root)) :
    HUreducible (electionOriginalPoleClosure child first second forward backward) root := by
  apply cycle_headers_hu
  intro a xs cycle
  let selected : V→Prop := fun v =>
    ((first∈xs ∧ second∈xs) ∧ ¬∃ w,embed w=v) ∨ ∃ w,w∈xs ∧ embed w=v
  have inSelected : ∀ w,w∈xs→selected (embed w) := fun w hw => Or.inr ⟨w,hw,rfl⟩
  have routeSelected (a b : U) (ha : a∈xs) (hb : b∈xs)
      (both : first∈xs ∧ second∈xs)
      (route : electionOriginalTwoBoundaryRoute parent embed first second a b) :
      Reach (inside parent selected) (embed a) (embed b) := by
    have transfer : ∀ v,electionOriginalTwoBoundaryExterior embed first second v→selected v := by
      intro v member
      rcases member with same | same | outside
      · exact same ▸ inSelected first both.1
      · exact same ▸ inSelected second both.2
      · exact Or.inl ⟨both,outside⟩
    exact reach_mono (fun u v edge => ⟨transfer u edge.1,transfer v edge.2.1,edge.2.2⟩) route
  have liftEdge : ∀ x y,inside (electionOriginalPoleClosure child first second forward backward)
      (fun w => w∈xs) x y→Reach (inside parent selected) (embed x) (embed y) := by
    intro x y edge
    rcases edge.2.2 with old | added | added
    · exact reach_edge ⟨inSelected x edge.1,inSelected y edge.2.1,edges x y old⟩
    · have both : first∈xs ∧ second∈xs := ⟨added.2.1 ▸ edge.1,added.2.2 ▸ edge.2.1⟩
      have lifted := routeSelected first second both.1 both.2 both (forwardRoute added.1)
      simpa only [added.2.1,added.2.2] using lifted
    · have both : first∈xs ∧ second∈xs := ⟨added.2.2 ▸ edge.2.1,added.2.1 ▸ edge.1⟩
      have lifted := routeSelected second first both.2 both.1 both (backwardRoute added.1)
      simpa only [added.2.1,added.2.2] using lifted
  have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  let region := SameSCC (inside parent selected) (embed a)
  have cycleInside : ∀ w,w∈xs→region (embed w) := by
    intro w hw
    exact ⟨reach_lift embed liftEdge (cycle_vertices_strong cycle a w aMem hw),
      reach_lift embed liftEdge (cycle_vertices_strong cycle w a hw aMem)⟩
  have covered : ∀ v,region v→selected v := by
    intro v member
    have reach := member.1
    induction reach with
    | refl => exact inSelected a aMem
    | tail prior edge ih => exact edge.2.1
  have connected : ∀ x y,region x→region y→Reach (inside parent region) x y := by
    intro x y hx hy
    have path := reach_trans hx.2 hy.1
    have confined := reach_inside_scc path hx.1 hy.2
    exact reach_mono (fun _ _ edge => ⟨edge.1,edge.2.1,edge.2.2.2.2⟩) confined
  obtain ⟨h,inH,dom⟩ := hu_strong_set_header vertices.elements vertices.complete valid
    ⟨embed a,cycleInside a aMem⟩ connected
  have retained : ∃ w,w∈xs ∧ embed w=h := by
    rcases covered h inH with outside | retained
    · have avoiding (pole : U) (path : Reach child root pole) : Reach (deleteVertex parent h) (embed root) (embed pole) := by
        exact reach_map embed (fun x y edge => ⟨(fun same => outside.2 ⟨x,same⟩),
          (fun same => outside.2 ⟨y,same⟩),edges x y edge⟩) path
      have contradiction (pole : U) (member : pole∈xs) (path : Reach child root pole) : False := by
        rcases dom (embed pole) (cycleInside pole member) with same | same | noPath
        · exact outside.2 ⟨root,same.symm⟩
        · exact outside.2 ⟨pole,same.symm⟩
        · exact noPath (avoiding pole path)
      exact False.elim (toPole.elim (contradiction first outside.1.1) (contradiction second outside.1.2))
    · exact retained
  obtain ⟨d,member,same⟩ := retained
  refine ⟨d,member,?_⟩
  intro w hw
  apply election_factor_ENTIRE_parent_DOMINATOR_pullback_THROUGH_actual_routes parent child embed injective edges first second forward backward forwardRoute backwardRoute root d w
  rw [same]
  exact dom (embed w) (cycleInside w hw)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original strongness and the actual two-attachment outgoing edge law
DERIVE a raw child path from EVERY child root to an original pole. -/
theorem election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole {U V : Type}
    (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V)
    (injective : ∀ a b,embed a=embed b→a=b) (first second : U)
    (outgoing : ∀ w v,parent (embed w) v→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child w z)
    (strong : Strong parent) : ∀ root,Reach child root first ∨ Reach child root second := by
  intro root
  have travel : ∀ v,Reach parent (embed root) v→
      (∃ w,embed w=v ∧ Reach child root w) ∨ Reach child root first ∨ Reach child root second := by
    intro v path
    induction path with
    | refl => exact Or.inl ⟨root,rfl,.refl⟩
    | @tail before after prior edge ih =>
      rcases ih with ⟨w,same,pre⟩ | done
      · subst before
        rcases outgoing w after edge with atFirst | atSecond | ⟨z,same,arc⟩
        · exact Or.inr (Or.inl (atFirst ▸ pre))
        · exact Or.inr (Or.inr (atSecond ▸ pre))
        · exact Or.inl ⟨z,same,.tail pre arc⟩
      · exact Or.inr done
  rcases travel (embed first) (strong (embed root) (embed first)) with ⟨w,same,pre⟩ | done
  · exact Or.inl (injective w first same ▸ pre)
  · exact done

/-- The dual incoming incidence law DERIVES original raw paths from a
pole to EVERY child vertex, retaining all independent original vertices. -/
theorem election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_FROM_pole {U V : Type}
    (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V)
    (injective : ∀ a b,embed a=embed b→a=b) (first second : U)
    (incoming : ∀ v w,parent v (embed w)→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child z w)
    (strong : Strong parent) : ∀ root,Reach child first root ∨ Reach child second root := by
  intro root
  have reversed := election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole
    (fun a b => parent b a) (fun a b => child b a) embed injective first second
    (fun w v edge => incoming v w edge) ((strong_reverse).mp strong) root
  exact reversed.elim (fun path => Or.inl (reach_reverse path)) (fun path => Or.inr (reach_reverse path))

/-- Complete actual exterior routes between original poles project to
literal child-completion paths; all same-pole excursions are skipped. -/
theorem election_factor_ENTIRE_exterior_pole_route_PROJECTS_to_actual_child {U V : Type}
    (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V) (first second : U)
    (forward backward : Bool)
    (forwardComplete : electionOriginalTwoBoundaryRoute parent embed first second first second→forward=true)
    (backwardComplete : electionOriginalTwoBoundaryRoute parent embed first second second first→backward=true)
    (a b : U) (aPole : a=first ∨ a=second) (bPole : b=first ∨ b=second)
    (route : electionOriginalTwoBoundaryRoute parent embed first second a b) :
    Reach (electionOriginalPoleClosure child first second forward backward) a b := by
  rcases aPole with aFirst | aSecond <;> rcases bPole with bFirst | bSecond
  · exact (aFirst.trans bFirst.symm) ▸ Reach.refl
  · have poleRoute : electionOriginalTwoBoundaryRoute parent embed first second first second := by
      simpa only [aFirst,bSecond] using route
    exact reach_edge (Or.inr (Or.inl ⟨forwardComplete poleRoute,aFirst,bSecond⟩))
  · have poleRoute : electionOriginalTwoBoundaryRoute parent embed first second second first := by
      simpa only [aSecond,bFirst] using route
    exact reach_edge (Or.inr (Or.inr ⟨backwardComplete poleRoute,aSecond,bFirst⟩))
  · exact (aSecond.trans bSecond.symm) ▸ Reach.refl

/-- The COMPLETE original strong graph projects through every actual
exterior excursion to the literal two-pole child completion. Every child
strongness clause is DERIVED from actual incoming/outgoing incidence. -/
theorem election_factor_ENTIRE_original_STRONG_PROJECTS_TO_WHOLE_completed_child {U V : Type}
    (parent : V→V→Prop) (child : U→U→Prop) (embed : U→V)
    (injective : ∀ a b,embed a=embed b→a=b) (first second : U)
    (outgoing : ∀ w v,parent (embed w) v→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child w z)
    (incoming : ∀ v w,parent v (embed w)→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child z w)
    (forward backward : Bool)
    (forwardComplete : electionOriginalTwoBoundaryRoute parent embed first second first second→forward=true)
    (backwardComplete : electionOriginalTwoBoundaryRoute parent embed first second second first→backward=true)
    (strong : Strong parent) : Strong (electionOriginalPoleClosure child first second forward backward) := by
  let closed := electionOriginalPoleClosure child first second forward backward
  have poleAllowed : ∀ w,w=first ∨ w=second→electionOriginalTwoBoundaryExterior embed first second (embed w) := by
    intro w pole
    exact pole.elim (fun same => Or.inl (congrArg embed same)) (fun same => Or.inr (Or.inl (congrArg embed same)))
  have poleStep := election_factor_ENTIRE_exterior_pole_route_PROJECTS_to_actual_child parent child embed first second forward backward forwardComplete backwardComplete
  have localStep : ∀ a b,parent (embed a) (embed b)→Reach closed a b := by
    intro a b edge
    rcases outgoing a (embed b) edge with aFirst | aSecond | ⟨z,same,arc⟩
    · rcases incoming (embed a) b edge with bFirst | bSecond | ⟨z,same,arc⟩
      · exact poleStep a b (Or.inl aFirst) (Or.inl bFirst)
          (reach_edge ⟨poleAllowed a (Or.inl aFirst),poleAllowed b (Or.inl bFirst),edge⟩)
      · exact poleStep a b (Or.inl aFirst) (Or.inr bSecond)
          (reach_edge ⟨poleAllowed a (Or.inl aFirst),poleAllowed b (Or.inr bSecond),edge⟩)
      · exact reach_edge (Or.inl (injective z a same ▸ arc))
    · rcases incoming (embed a) b edge with bFirst | bSecond | ⟨z,same,arc⟩
      · exact poleStep a b (Or.inr aSecond) (Or.inl bFirst)
          (reach_edge ⟨poleAllowed a (Or.inr aSecond),poleAllowed b (Or.inl bFirst),edge⟩)
      · exact poleStep a b (Or.inr aSecond) (Or.inr bSecond)
          (reach_edge ⟨poleAllowed a (Or.inr aSecond),poleAllowed b (Or.inr bSecond),edge⟩)
      · exact reach_edge (Or.inl (injective z a same ▸ arc))
    · exact reach_edge (Or.inl (injective z b same ▸ arc))
  intro root target
  have project : ∀ v,Reach parent (embed root) v→
      (∃ w,embed w=v ∧ Reach closed root w) ∨
      ((¬∃ w,embed w=v) ∧ ∃ pole,(pole=first ∨ pole=second) ∧ Reach closed root pole ∧
        Reach (inside parent (electionOriginalTwoBoundaryExterior embed first second)) (embed pole) v) := by
    intro v path
    induction path with
    | refl => exact Or.inl ⟨root,rfl,.refl⟩
    | @tail before after prior edge ih =>
      by_cases retained : ∃ w,embed w=after
      · obtain ⟨w,same⟩ := retained
        subst after
        rcases ih with ⟨u,same,pre⟩ | ⟨outside,pole,poleMember,pre,route⟩
        · subst before
          exact Or.inl ⟨w,rfl,reach_trans pre (localStep u w edge)⟩
        · have wPole : w=first ∨ w=second := by
            rcases incoming before w edge with atFirst | atSecond | ⟨z,same,arc⟩
            · exact Or.inl atFirst
            · exact Or.inr atSecond
            · exact False.elim (outside ⟨z,same⟩)
          have extension := Reach.tail route ⟨Or.inr (Or.inr outside),poleAllowed w wPole,edge⟩
          exact Or.inl ⟨w,rfl,reach_trans pre (poleStep pole w poleMember wPole extension)⟩
      · rcases ih with ⟨u,same,pre⟩ | ⟨outside,pole,poleMember,pre,route⟩
        · subst before
          have uPole : u=first ∨ u=second := by
            rcases outgoing u after edge with atFirst | atSecond | ⟨z,same,arc⟩
            · exact Or.inl atFirst
            · exact Or.inr atSecond
            · exact False.elim (retained ⟨z,same⟩)
          exact Or.inr ⟨retained,u,uPole,pre,reach_edge ⟨poleAllowed u uPole,Or.inr (Or.inr retained),edge⟩⟩
        · exact Or.inr ⟨retained,pole,poleMember,pre,.tail route ⟨Or.inr (Or.inr outside),Or.inr (Or.inr retained),edge⟩⟩
  rcases project (embed target) (strong (embed root) (embed target)) with ⟨w,same,path⟩ | ⟨outside,rest⟩
  · exact injective w target same ▸ path
  · exact False.elim (outside ⟨target,rfl⟩)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual canonical parallel class has precisely TWO outgoing
attachment vertices; every nonpole outgoing arc remains a real local arc. -/
theorem election_factor_ENTIRE_actual_parallel_OUTGOING_incidence {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (w : Sum (Fin 2) (PartitionBlock data.partition C)) (v : Sum (Fin 2) U)
    (edge : electionPhysicalParallelAssemble data (electionPhysicalParallelBranchEmbedding _ C w) v) :
    w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,electionPhysicalParallelBranchEmbedding _ C z=v ∧
      electionPhysicalParallelLocalBranch data C w z := by
  cases w with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | inr value =>
    cases v with
    | inl pole =>
      exact Or.inr (Or.inr ⟨Sum.inl pole,rfl,
        (election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨edge,trivial⟩⟩)
    | inr next =>
      have same := election_physical_child_ENTIRE_actual_interior_class data (Or.inl edge)
      have member : Quotient.mk data.partition next=C := same.symm.trans value.property
      exact Or.inr (Or.inr ⟨Sum.inr ⟨next,member⟩,rfl,
        (election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨edge,trivial⟩⟩)

/-- The dual actual incoming class-incidence law retains every local
physical arc and derives the two attachment poles from the original stock. -/
theorem election_factor_ENTIRE_actual_parallel_INCOMING_incidence {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (v : Sum (Fin 2) U) (w : Sum (Fin 2) (PartitionBlock data.partition C))
    (edge : electionPhysicalParallelAssemble data v (electionPhysicalParallelBranchEmbedding _ C w)) :
    w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,electionPhysicalParallelBranchEmbedding _ C z=v ∧
      electionPhysicalParallelLocalBranch data C z w := by
  cases w with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | inr value =>
    cases v with
    | inl pole =>
      exact Or.inr (Or.inr ⟨Sum.inl pole,rfl,
        (election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨edge,trivial⟩⟩)
    | inr previous =>
      have same := election_physical_child_ENTIRE_actual_interior_class data (Or.inl edge)
      have member : Quotient.mk data.partition previous=C := same.trans value.property
      exact Or.inr (Or.inr ⟨Sum.inr ⟨previous,member⟩,rfl,
        (election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨edge,trivial⟩⟩)

/-- Exact physical exterior reachability determines the child pole flags.
These are derived from the accepted parent, not chosen from a factor grammar. -/
noncomputable def electionOriginalParallelFactorExteriorFlags {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) : Bool×Bool := by
  classical
  exact (decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data)
      (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1)),
    decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data)
      (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 1) (Sum.inl 0)))

def electionOriginalParallelFactorExteriorCompletion {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) :=
  electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    (electionOriginalParallelFactorExteriorFlags data C).1 (electionOriginalParallelFactorExteriorFlags data C).2

/-- A genuine nonempty parent reference arc is an actual exterior route
for EVERY original parallel factor; hence its derived flags are nonempty. -/
theorem election_factor_ENTIRE_actual_parallel_exterior_FLAGS_nonempty {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (reference : data.forward=true ∨ data.backward=true) :
    (electionOriginalParallelFactorExteriorFlags data C).1=true ∨
      (electionOriginalParallelFactorExteriorFlags data C).2=true := by
  rcases reference with forward | backward
  · apply Or.inl
    change decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data)
      (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1))=true
    apply decide_eq_true
    exact reach_edge ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inl (Or.inl ⟨rfl,rfl,forward⟩)⟩
  · apply Or.inr
    change decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data)
      (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 1) (Sum.inl 0))=true
    apply decide_eq_true
    exact reach_edge ⟨Or.inr (Or.inl rfl),Or.inl rfl,Or.inl (Or.inr ⟨rfl,rfl,backward⟩)⟩

/-- Every nonempty pole completion has EXACTLY the full virtual-edge
support; no independent physical edge or private vertex is added. -/
theorem election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT {V : Type}
    (network : V→V→Prop) (first second : V) (forward backward : Bool)
    (nonempty : forward=true ∨ backward=true) :
    UndirectedSupport (electionOriginalPoleClosure network first second forward backward)=
      UndirectedSupport (electionOriginalPoleClosure network first second true true) := by
  cases forward <;> cases backward
  · exact False.elim (nonempty.elim Bool.false_ne_true Bool.false_ne_true)
  · have swapped := election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT network second first
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange network first second true false,
      election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange network first second true true] at swapped
    exact swapped
  · exact election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT network first second
  · rfl

/-- EVERY actual canonical parallel branch of the original accepted
reference graph has its own original accepted exterior completion. Original
root reductions/strongness/looplessness/robust support/nontriviality are all
DERIVED on the SAME physical child. No child-acceptance premise occurs. -/
theorem election_factor_ENTIRE_ALL_actual_parallel_children_ORIGINAL_exterior_completion_ACCEPTED {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble data))
    (reference : data.forward=true ∨ data.backward=true) (C : Quotient data.partition) :
    ElectionOriginalProperBlockCondition (electionOriginalParallelFactorExteriorCompletion data C) := by
  let parent := electionPhysicalParallelAssemble data
  let child := electionPhysicalParallelLocalBranch data C
  let embed := electionPhysicalParallelBranchEmbedding data.partition C
  let first : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inl 0
  let second : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inl 1
  let flags := electionOriginalParallelFactorExteriorFlags data C
  have injective := election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C
  have edges : ∀ a b,child a b→parent (embed a) (embed b) := by
    intro a b edge
    exact ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1
  have outgoing := election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C
  have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence data C
  have forwardSound : flags.1=true→electionOriginalTwoBoundaryRoute parent embed first second first second :=
    fun yes => of_decide_eq_true yes
  have backwardSound : flags.2=true→electionOriginalTwoBoundaryRoute parent embed first second second first :=
    fun yes => of_decide_eq_true yes
  have forwardComplete : electionOriginalTwoBoundaryRoute parent embed first second first second→flags.1=true :=
    fun route => decide_eq_true route
  have backwardComplete : electionOriginalTwoBoundaryRoute parent embed first second second first→flags.2=true :=
    fun route => decide_eq_true route
  have strong : Strong (electionOriginalPoleClosure child first second flags.1 flags.2) :=
    election_factor_ENTIRE_original_STRONG_PROJECTS_TO_WHOLE_completed_child parent child embed injective first second outgoing incoming flags.1 flags.2 forwardComplete backwardComplete accepted.1.2.1
  have toPole := election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole parent child embed injective first second outgoing accepted.1.2.1
  have nonempty := election_factor_ENTIRE_actual_parallel_exterior_FLAGS_nonempty data C reference
  have loopless : Loopless (electionOriginalPoleClosure child first second flags.1 flags.2) := by
    intro v edge
    rcases edge with old | added | added
    · exact election_physical_parallel_ENTIRE_local_loopless data C v old
    · have same : first=second := added.2.1.symm.trans added.2.2
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
    · have same : first=second := added.2.2.symm.trans added.2.1
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
  have robust : RobustSupport (electionOriginalPoleClosure child first second flags.1 flags.2) (fun _ => True) := by
    unfold RobustSupport
    rw [election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT child first second flags.1 flags.2 nonempty]
    exact election_physical_child_ENTIRE_augmented_robust data accepted.1.2.2.1 C
  refine ⟨⟨loopless,strong,robust,?_⟩,first,second,?_⟩
  · intro root
    let childListing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
    apply (finite_collapse_iff_hu childListing.elements childListing.complete (strong root)).mpr
    exact election_factor_ENTIRE_WHOLE_original_parent_HU_TO_actual_closed_child_HU (sumListing (finListing 2) vertices)
      parent child embed injective edges first second flags.1 flags.2 forwardSound backwardSound root (toPole root) (collapse_hu (accepted.1.2.2.2 (embed root)))
  · intro same
    have values := congrArg Fin.val (Sum.inl.inj same)
    omega

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A genuine nonempty original pole completion exists EXACTLY when the
complete original native closure tag is nonzero. All three actual tests
are retained, including the bidirected test and original graph domain. -/
theorem election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) :
    (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second forward backward)) ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))≠0 := by
  have bits : ∀ forward backward bidirected : Bool,
      electionOriginalNetworkClosureTag (forward,backward,bidirected)≠0 ↔
        forward=true ∨ backward=true ∨ bidirected=true := by
    intro forward backward bidirected
    cases forward <;> cases backward <;> cases bidirected <;> simp [electionOriginalNetworkClosureTag]
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices,bits]
  simp only [electionOriginalActualClosureSignature,decide_eq_true_eq]
  constructor
  · rintro ⟨forward,backward,nonempty,accepted⟩
    cases forward <;> cases backward
    · exact False.elim (nonempty.elim Bool.false_ne_true Bool.false_ne_true)
    · exact Or.inr (Or.inl accepted)
    · exact Or.inl accepted
    · exact Or.inr (Or.inr accepted)
  · rintro (forward | backward | bidirected)
    · exact ⟨true,false,Or.inl rfl,forward⟩
    · exact ⟨false,true,Or.inr rfl,backward⟩
    · exact ⟨true,true,Or.inl rfl,bidirected⟩

/-- Every actual factor's derived nonempty exterior completion is accepted,
so its SAME complete original native graph tag is nonzero. -/
theorem election_factor_ENTIRE_ALL_actual_parallel_children_native_NONZERO {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble data))
    (reference : data.forward=true ∨ data.backward=true) (C : Quotient data.partition) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))≠0 := by
  apply (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) _ (Sum.inl 0) (Sum.inl 1)).mp
  exact ⟨(electionOriginalParallelFactorExteriorFlags data C).1,(electionOriginalParallelFactorExteriorFlags data C).2,
    election_factor_ENTIRE_actual_parallel_exterior_FLAGS_nonempty data C reference,
    election_factor_ENTIRE_ALL_actual_parallel_children_ORIGINAL_exterior_completion_ACCEPTED vertices data accepted reference C⟩

/-- The FIVE original base signatures of EVERY real P factor follow from
its actual accepted parent and raw stock connectivity, for ALL quotient
classes and physical labels. No accepted-factor hypothesis is assumed. -/
theorem election_factor_ENTIRE_ALL_actual_parallel_children_native_IN_original_FIVE_tags {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble data))
    (reference : data.forward=true ∨ data.backward=true) (C : Quotient data.partition) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  have domain := election_physical_child_ENTIRE_original_reference_domain (sumListing (finListing 2) vertices)
    (electionPhysicalParallelAssemble data) accepted
    ((election_sp_parallel_domain_ENTIRE_actual_reference_IFF_flags data).mpr reference)
  exact election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) _ (Sum.inl 0) (Sum.inl 1)
    (election_physical_child_ENTIRE_domain_raw_connected data domain C _ _)
    (election_factor_ENTIRE_ALL_actual_parallel_children_native_NONZERO vertices data accepted reference C)

/-- Adding the ACTUAL parent completion flags leaves all independent
physical branches and their private populations literally unchanged. -/
def electionOriginalParallelClosureData {U : Type} (data : ElectionPhysicalParallelData U)
    (forward backward : Bool) : ElectionPhysicalParallelData U :=
  {data with forward:=data.forward || forward,backward:=data.backward || backward}

theorem election_factor_ENTIRE_parallel_PARENT_completion_IS_actual_flag_patch {U : Type}
    (data : ElectionPhysicalParallelData U) (forward backward : Bool) :
    electionPhysicalParallelAssemble (electionOriginalParallelClosureData data forward backward)=
      electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) forward backward := by
  have polePatch : ∀ a b : Sum (Fin 2) U,
      electionPhysicalParallelPoleArcs (data.forward || forward) (data.backward || backward) a b ↔
        electionPhysicalParallelPoleArcs data.forward data.backward a b ∨
        (forward=true ∧ a=Sum.inl 0 ∧ b=Sum.inl 1) ∨ (backward=true ∧ a=Sum.inl 1 ∧ b=Sum.inl 0) := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    all_goals try rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl
    all_goals try rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
    all_goals simp [electionPhysicalParallelPoleArcs,Bool.or_eq_true]
  funext a b
  apply propext
  change (electionPhysicalParallelPoleArcs (data.forward || forward) (data.backward || backward) a b ∨ ∃ anchor,data.branch anchor a b) ↔ _
  rw [polePatch]
  unfold electionOriginalPoleClosure electionPhysicalParallelAssemble
  simp only [or_assoc,or_comm]

/-- The accepted-parent completion keeps each actual child graph and its
full independent private carrier, rather than choosing a replacement factor. -/
theorem election_factor_ENTIRE_parallel_PARENT_patch_ALL_actual_children_unchanged {U : Type}
    (data : ElectionPhysicalParallelData U) (forward backward : Bool) (C : Quotient data.partition) :
    electionPhysicalParallelLocalBranch (electionOriginalParallelClosureData data forward backward) C=
      electionPhysicalParallelLocalBranch data C := rfl

/-- END-TO-END canonical P accepted-factor closure: ANY actually closable
original parent has ALL actual canonical physical children closable, and
EVERY child's SAME full native graph code is one of the FIVE original tags.
The parent's accepted completion is used to DERIVE each exterior completion;
no factor-acceptance, grammar, child-count or output-model premise occurs. -/
theorem election_factor_ENTIRE_ANY_original_accepted_PARALLEL_parent_ALL_native_children_FIVE {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (parentAccepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0) :
    ∀ C : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  obtain ⟨forward,backward,nonempty,accepted⟩ :=
    (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO (sumListing (finListing 2) vertices)
      (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)).mpr parentAccepted
  let patched := electionOriginalParallelClosureData data forward backward
  have patchedAccepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble patched) := by
    rw [election_factor_ENTIRE_parallel_PARENT_completion_IS_actual_flag_patch]
    exact accepted
  have reference : patched.forward=true ∨ patched.backward=true := by
    rcases nonempty with yes | yes
    · exact Or.inl (by simp [patched,electionOriginalParallelClosureData,yes])
    · exact Or.inr (by simp [patched,electionOriginalParallelClosureData,yes])
  intro C
  exact election_factor_ENTIRE_ALL_actual_parallel_children_native_IN_original_FIVE_tags vertices patched patchedAccepted reference C

/-- The WHOLE actual independent P-source list can be filtered by EVERY
child's genuine FIVE-tag acceptance without losing a SINGLE accepted parent.
This preserves all multiplicities, repeated list entries and physical data. -/
theorem election_factor_ENTIRE_WHOLE_original_PARALLEL_SOURCE_filter_ALL_children_exact {U : Type}
    (vertices : FiniteListing U) (source : List (ElectionPhysicalParallelData U)) :
    source.filter (fun data => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0 ∧
      ∀ C : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14]))=
    source.filter (fun data => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0)) := by
  induction source with
  | nil => rfl
  | cons data rest ih =>
    have same : (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0 ∧
        ∀ C : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14]) ↔
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0 :=
      ⟨And.left,fun accepted => ⟨accepted,election_factor_ENTIRE_ANY_original_accepted_PARALLEL_parent_ALL_native_children_FIVE vertices data accepted⟩⟩
    simp only [List.filter_cons,propext same,ih]

/-- Every original weighted WHOLE P-source sum keeps its exact value
under the derived actual-child acceptance filter, with arbitrary genuine
physical weights and multiplicities. -/
theorem election_factor_ENTIRE_WHOLE_original_PARALLEL_SOURCE_WEIGHTED_SUM_children_exact {U : Type}
    (vertices : FiniteListing U) (source : List (ElectionPhysicalParallelData U))
    (weight : ElectionPhysicalParallelData U→Nat) :
    ((source.filter (fun data => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0 ∧
      ∀ C : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14]))).map weight).sum=
    ((source.filter (fun data => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0))).map weight).sum := by
  rw [election_factor_ENTIRE_WHOLE_original_PARALLEL_SOURCE_filter_ALL_children_exact vertices source]

/-- The conclusion applies to EVERY canonical class extracted from the
SAME original graph, with the genuine graph/data roundtrip supplying the
parent code. No separate parent encoding or factor population is substituted. -/
theorem election_factor_ENTIRE_original_GRAPH_ALL_extracted_parallel_children_FIVE {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (loopless : Loopless network)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0) :
    ∀ C : Quotient (electionPhysicalParallelPartition network),
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch
          (electionPhysicalParallelExtract network loopless) C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  apply election_factor_ENTIRE_ANY_original_accepted_PARALLEL_parent_ALL_native_children_FIVE vertices
    (electionPhysicalParallelExtract network loopless)
  rw [election_physical_parallel_ENTIRE_graph_roundtrip]
  exact accepted

/-- The actual independent P-source native evaluator is joined to ALL
child acceptance predicates on its actual local-domain stock. Full-code
congruence and the original graph theorem discharge the factor condition. -/
theorem election_factor_ENTIRE_actual_PARALLEL_SOURCE_native_parent_ALL_child_codes_FIVE {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ∀ C,ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelLocalBranch data C))
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPIndependentParallelNativeEvaluate vertices data))≠0) :
    ∀ C : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  rw [election_sp_parallel_domain_ENTIRE_native_SAME_actual_graph vertices data domain] at accepted
  exact election_factor_ENTIRE_ANY_original_accepted_PARALLEL_parent_ALL_native_children_FIVE vertices data accepted

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ANY genuine accepted pole-completion code derives the entire physical
two-terminal support domain of the SAME raw network. -/
theorem election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0) :
    ElectionPhysicalTwoTerminalDomain network := by
  obtain ⟨forward,backward,nonempty,proper⟩ :=
    (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO (sumListing (finListing 2) vertices)
      network (Sum.inl 0) (Sum.inl 1)).mpr accepted
  refine ⟨(fun v edge => proper.1.1 v (Or.inl edge)),?_,?_⟩
  · unfold RobustSupport
    rw [←election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT network (Sum.inl 0) (Sum.inl 1) forward backward nonempty]
    exact proper.1.2.2.1
  · rw [←election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT network (Sum.inl 0) (Sum.inl 1) forward backward nonempty]
    exact everywhere_strong_no_k4_minor (sumListing (finListing 2) vertices).elements
      (sumListing (finListing 2) vertices).complete proper.1.2.1 proper.1.2.2.2

/-- EVERY accepted connected original network has a genuine accepted
ONE-way completion. The bidirected case is reduced by the verified original
path/HU theorem, rather than assuming a five-state accepted grammar. -/
theorem election_factor_ENTIRE_native_ACCEPTED_connected_HAS_original_ONE_way_completion {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))≠0) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) ∨
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) := by
  obtain ⟨forward,backward,nonempty,proper⟩ :=
    (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO vertices network first second).mpr accepted
  cases forward <;> cases backward
  · exact False.elim (nonempty.elim Bool.false_ne_true Bool.false_ne_true)
  · exact Or.inr proper
  · exact Or.inl proper
  · exact election_eleven_closure_ENTIRE_connected_original_BIDIRECTED_accept_IMPLIES_one_way_accept vertices network first second connected proper

/-- An original strong forward completion already contains an ORIGINAL
return route from its head to its tail. -/
theorem election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true false)) :
    Reach network second first := by
  exact (election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route network first second second first (strong second first)).elim id And.left

/-- First entrance into the physical side is reached with an ENTIRE
prePath outside that side. The actual raw return path is preserved. -/
theorem election_factor_ENTIRE_first_SIDE_entry_has_WHOLE_outside_prefix {V : Type}
    (edges : V→V→Prop) (side : V→Prop) (start finish : V)
    (outside : ¬side start) (finishInside : side finish) (path : Reach edges start finish) :
    ∃ u v,¬side u ∧ side v ∧ edges u v ∧ Reach (inside edges (fun w => ¬side w)) start u := by
  have remains : ∀ v,Reach (inside edges (fun w => ¬side w)) start v→¬side v := by
    intro v reach
    induction reach with
    | refl => exact outside
    | tail prior edge ih => exact edge.2.1
  have travel : ∀ v,Reach edges start v→
      Reach (inside edges (fun w => ¬side w)) start v ∨
      ∃ u w,¬side u ∧ side w ∧ edges u w ∧ Reach (inside edges (fun v => ¬side v)) start u := by
    intro v reach
    induction reach with
    | refl => exact Or.inl .refl
    | @tail before after prior edge ih =>
      rcases ih with prePath | entered
      · by_cases member : side after
        · exact Or.inr ⟨before,after,remains before prePath,member,edge,prePath⟩
        · exact Or.inl (.tail prePath ⟨remains before prePath,member,edge⟩)
      · exact Or.inr entered
  exact (travel finish path).elim (fun reach => False.elim (remains finish reach finishInside)) id

/-- On an actual series side, entering the side from its complement
forces the source to be the ORIGINAL joint. Thus its raw prePath reaches
the joint entirely in the actual complement. -/
theorem election_factor_ENTIRE_series_SIDE_return_path_reaches_joint_IN_complement {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (start finish : Sum (Fin 2) U)
    (outside : ¬cut.side start) (finishInside : cut.side finish) (path : Reach edges start finish) :
    Reach (inside edges (fun v => ¬cut.side v)) start (Sum.inr joint) := by
  obtain ⟨u,v,outU,inV,edge,prePath⟩ := election_factor_ENTIRE_first_SIDE_entry_has_WHOLE_outside_prefix edges cut.side start finish outside finishInside path
  have same : u=Sum.inr joint := Classical.byContradiction (fun different => (cut.no_cross v u inV outU different).2 edge)
  exact same ▸ prePath

/-- The dual raw exit route reaches the opposite outer pole entirely
inside the ORIGINAL complement of the physical series side. -/
theorem election_factor_ENTIRE_series_SIDE_exit_path_FROM_joint_IN_complement {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (start finish : Sum (Fin 2) U)
    (startInside : cut.side start) (outside : ¬cut.side finish) (path : Reach edges start finish) :
    Reach (inside edges (fun v => ¬cut.side v)) (Sum.inr joint) finish := by
  obtain ⟨u,v,outU,inV,edge,prePath⟩ := election_factor_ENTIRE_first_SIDE_entry_has_WHOLE_outside_prefix
    (fun a b => edges b a) cut.side finish start outside startInside (reach_reverse path)
  have same : u=Sum.inr joint := Classical.byContradiction (fun different => (cut.no_cross v u inV outU different).1 edge)
  have moved := reach_reverse (same ▸ prePath)
  exact reach_mono (fun _ _ arc => ⟨arc.2.1,arc.1,arc.2.2⟩) moved

/-- Every nonpole outgoing child arc of an ACTUAL side stays on that
SAME child, even after either original parent completion is added. -/
theorem election_factor_ENTIRE_actual_series_SIDE_OUTGOING_incidence {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool)
    (w : Sum (Fin 2) (ElectionPhysicalSeriesSideInterior cut)) (v : Sum (Fin 2) U)
    (edge : electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward
      (electionPhysicalSeriesSideEmbedding cut w) v) :
    w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,electionPhysicalSeriesSideEmbedding cut z=v ∧ electionPhysicalSeriesSideGraph cut w z := by
  cases w with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | inr value =>
    rcases edge with old | added | added
    · have retained : cut.side v ∨ v=Sum.inr joint := by
        by_cases member : cut.side v
        · exact Or.inl member
        by_cases same : v=Sum.inr joint
        · exact Or.inr same
        exact False.elim ((cut.no_cross _ _ value.property member same).1 old)
      let z := electionPhysicalSeriesSideRetraction cut 0 v
      have same := election_series_child_ENTIRE_retraction_retains_side cut 0 v retained
      refine Or.inr (Or.inr ⟨z,same,?_⟩)
      change edges _ _
      rw [same]
      exact old
    · cases added.2.1
    · cases added.2.1

/-- The actual incoming side-incidence law also survives the original
parent completion and retains every original physical arc. -/
theorem election_factor_ENTIRE_actual_series_SIDE_INCOMING_incidence {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool)
    (v : Sum (Fin 2) U) (w : Sum (Fin 2) (ElectionPhysicalSeriesSideInterior cut))
    (edge : electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward v
      (electionPhysicalSeriesSideEmbedding cut w)) :
    w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,electionPhysicalSeriesSideEmbedding cut z=v ∧ electionPhysicalSeriesSideGraph cut z w := by
  cases w with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | inr value =>
    rcases edge with old | added | added
    · have retained : cut.side v ∨ v=Sum.inr joint := by
        by_cases member : cut.side v
        · exact Or.inl member
        by_cases same : v=Sum.inr joint
        · exact Or.inr same
        exact False.elim ((cut.no_cross _ _ value.property member same).2 old)
      let z := electionPhysicalSeriesSideRetraction cut 0 v
      have same := election_series_child_ENTIRE_retraction_retains_side cut 0 v retained
      refine Or.inr (Or.inr ⟨z,same,?_⟩)
      change edges _ _
      rw [same]
      exact old
    · cases added.2.2
    · cases added.2.2

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every actual complement vertex is exterior to the physical child,
except for the joint, which is precisely one of its named poles. -/
theorem election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (v : Sum (Fin 2) U) (outside : ¬cut.side v) :
    electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1) v := by
  by_cases same : v=Sum.inr joint
  · rcases election_mso_series_ENTIRE_two_pole_cases outer with rfl | rfl
    · exact Or.inr (Or.inl same)
    · exact Or.inl same
  · apply Or.inr
    apply Or.inr
    rintro ⟨w,equal⟩
    rcases election_series_child_ENTIRE_embedding_side_or_joint cut w with member | atJoint
    · exact outside (equal ▸ member)
    · exact same (equal.symm.trans atJoint)

/-- Every entire raw complement path is a real exterior path in the SAME
completed original parent, with no retained child-interior vertex. -/
theorem election_factor_ENTIRE_series_WHOLE_complement_PATH_is_actual_exterior {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool)
    {a b : Sum (Fin 2) U} (path : Reach (inside edges (fun v => ¬cut.side v)) a b) :
    Reach (inside (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward)
      (electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1))) a b := by
  exact reach_mono (fun u v edge =>
    ⟨election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut u edge.1,
      election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut v edge.2.1,Or.inl edge.2.2⟩) path

/-- Exact actual parent-completion exterior reachability supplies the
original child pole flags, uniformly for BOTH actual physical series sides. -/
noncomputable def electionOriginalSeriesFactorExteriorFlags {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool) : Bool×Bool := by
  classical
  let parent := electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward
  let embed := electionPhysicalSeriesSideEmbedding cut
  exact (decide (electionOriginalTwoBoundaryRoute parent embed (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1)),
    decide (electionOriginalTwoBoundaryRoute parent embed (Sum.inl 0) (Sum.inl 1) (Sum.inl 1) (Sum.inl 0)))

def electionOriginalSeriesFactorExteriorCompletion {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool) :=
  electionOriginalPoleClosure (electionPhysicalSeriesSideGraph cut) (Sum.inl 0) (Sum.inl 1)
    (electionOriginalSeriesFactorExteriorFlags cut forward backward).1
    (electionOriginalSeriesFactorExteriorFlags cut forward backward).2

/-- A real forward parent completion DERIVES a genuine forward exterior
route for EVERY actual series side. The raw return path crosses the joint
in the actual complement, and its closure arc is retained physically. -/
theorem election_factor_ENTIRE_series_forward_PARENT_STRONG_DERIVES_child_FORWARD_exterior {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer)
    (strong : Strong (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true false)) :
    (electionOriginalSeriesFactorExteriorFlags cut true false).1=true := by
  have returnPath := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH edges (Sum.inl 0) (Sum.inl 1) strong
  change decide (electionOriginalTwoBoundaryRoute (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true false)
    (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1))=true
  apply decide_eq_true
  rcases election_mso_series_ENTIRE_two_pole_cases outer with rfl | rfl
  · have outside : ¬cut.side (Sum.inl 1) := fun member => by
      have same := (cut.poles 1).mp member
      have values := congrArg Fin.val same
      omega
    have insideFirst := (cut.poles 0).mpr rfl
    have raw := election_factor_ENTIRE_series_SIDE_return_path_reaches_joint_IN_complement cut (Sum.inl 1) (Sum.inl 0) outside insideFirst returnPath
    have exterior := election_factor_ENTIRE_series_WHOLE_complement_PATH_is_actual_exterior cut true false raw
    have added : inside (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true false)
        (electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1)) (Sum.inl 0) (Sum.inl 1) :=
      ⟨Or.inl rfl,election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut _ outside,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    exact reach_trans (reach_edge added) exterior
  · have outside : ¬cut.side (Sum.inl 0) := fun member => by
      have same := (cut.poles 0).mp member
      have values := congrArg Fin.val same
      omega
    have insideLast := (cut.poles 1).mpr rfl
    have raw := election_factor_ENTIRE_series_SIDE_exit_path_FROM_joint_IN_complement cut (Sum.inl 1) (Sum.inl 0) insideLast outside returnPath
    have exterior := election_factor_ENTIRE_series_WHOLE_complement_PATH_is_actual_exterior cut true false raw
    have added : inside (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true false)
        (electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1)) (Sum.inl 0) (Sum.inl 1) :=
      ⟨election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut _ outside,Or.inr (Or.inl rfl),Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    exact reach_trans exterior (reach_edge added)

/-- The mirror backward parent completion DERIVES a genuine backward
exterior route for EVERY actual series side, over the same raw graph. -/
theorem election_factor_ENTIRE_series_backward_PARENT_STRONG_DERIVES_child_BACKWARD_exterior {U : Type}
    {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer)
    (strong : Strong (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) false true)) :
    (electionOriginalSeriesFactorExteriorFlags cut false true).2=true := by
  have swappedStrong : Strong (electionOriginalPoleClosure edges (Sum.inl 1) (Sum.inl 0) true false) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact strong
  have returnPath := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH edges (Sum.inl 1) (Sum.inl 0) swappedStrong
  change decide (electionOriginalTwoBoundaryRoute (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) false true)
    (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1) (Sum.inl 1) (Sum.inl 0))=true
  apply decide_eq_true
  rcases election_mso_series_ENTIRE_two_pole_cases outer with rfl | rfl
  · have outside : ¬cut.side (Sum.inl 1) := fun member => by
      have same := (cut.poles 1).mp member
      have values := congrArg Fin.val same
      omega
    have insideFirst := (cut.poles 0).mpr rfl
    have raw := election_factor_ENTIRE_series_SIDE_exit_path_FROM_joint_IN_complement cut (Sum.inl 0) (Sum.inl 1) insideFirst outside returnPath
    have exterior := election_factor_ENTIRE_series_WHOLE_complement_PATH_is_actual_exterior cut false true raw
    have added : inside (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) false true)
        (electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1)) (Sum.inl 1) (Sum.inl 0) :=
      ⟨election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut _ outside,Or.inl rfl,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
    exact reach_trans exterior (reach_edge added)
  · have outside : ¬cut.side (Sum.inl 0) := fun member => by
      have same := (cut.poles 0).mp member
      have values := congrArg Fin.val same
      omega
    have insideLast := (cut.poles 1).mpr rfl
    have raw := election_factor_ENTIRE_series_SIDE_return_path_reaches_joint_IN_complement cut (Sum.inl 0) (Sum.inl 1) outside insideLast returnPath
    have exterior := election_factor_ENTIRE_series_WHOLE_complement_PATH_is_actual_exterior cut false true raw
    have added : inside (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) false true)
        (electionOriginalTwoBoundaryExterior (electionPhysicalSeriesSideEmbedding cut) (Sum.inl 0) (Sum.inl 1)) (Sum.inl 1) (Sum.inl 0) :=
      ⟨Or.inr (Or.inl rfl),election_factor_ENTIRE_series_COMPLEMENT_IN_actual_exterior cut _ outside,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
    exact reach_trans (reach_edge added) exterior

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A real accepted parent completion and its DERIVED actual nonempty
exterior flags give the SAME physical series child a complete original
proper-block predicate, including EVERY original root reduction. -/
theorem election_factor_ENTIRE_actual_SERIES_SIDE_exterior_completion_ORIGINAL_ACCEPTED {U : Type}
    (vertices : FiniteListing U) {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer) (forward backward : Bool)
    (domain : ElectionPhysicalTwoTerminalDomain edges)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward))
    (nonempty : (electionOriginalSeriesFactorExteriorFlags cut forward backward).1=true ∨
      (electionOriginalSeriesFactorExteriorFlags cut forward backward).2=true) :
    ElectionOriginalProperBlockCondition (electionOriginalSeriesFactorExteriorCompletion cut forward backward) := by
  let parent := electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) forward backward
  let child := electionPhysicalSeriesSideGraph cut
  let embed := electionPhysicalSeriesSideEmbedding cut
  let first : Sum (Fin 2) (ElectionPhysicalSeriesSideInterior cut) := Sum.inl 0
  let second : Sum (Fin 2) (ElectionPhysicalSeriesSideInterior cut) := Sum.inl 1
  let flags := electionOriginalSeriesFactorExteriorFlags cut forward backward
  have injective := election_series_child_ENTIRE_embedding_injective cut
  have localEdges : ∀ a b,child a b→parent (embed a) (embed b) := fun _ _ edge => Or.inl edge
  have outgoing := election_factor_ENTIRE_actual_series_SIDE_OUTGOING_incidence cut forward backward
  have incoming := election_factor_ENTIRE_actual_series_SIDE_INCOMING_incidence cut forward backward
  have forwardSound : flags.1=true→electionOriginalTwoBoundaryRoute parent embed first second first second := fun yes => of_decide_eq_true yes
  have backwardSound : flags.2=true→electionOriginalTwoBoundaryRoute parent embed first second second first := fun yes => of_decide_eq_true yes
  have forwardComplete : electionOriginalTwoBoundaryRoute parent embed first second first second→flags.1=true := fun path => decide_eq_true path
  have backwardComplete : electionOriginalTwoBoundaryRoute parent embed first second second first→flags.2=true := fun path => decide_eq_true path
  have strong : Strong (electionOriginalPoleClosure child first second flags.1 flags.2) :=
    election_factor_ENTIRE_original_STRONG_PROJECTS_TO_WHOLE_completed_child parent child embed injective first second outgoing incoming flags.1 flags.2 forwardComplete backwardComplete accepted.1.2.1
  have toPole := election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole parent child embed injective first second outgoing accepted.1.2.1
  have loopless : Loopless (electionOriginalPoleClosure child first second flags.1 flags.2) := by
    intro v edge
    rcases edge with old | added | added
    · exact domain.1 (embed v) old
    · have same : first=second := added.2.1.symm.trans added.2.2
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
    · have same : first=second := added.2.2.symm.trans added.2.1
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
  have robust : RobustSupport (electionOriginalPoleClosure child first second flags.1 flags.2) (fun _ => True) := by
    unfold RobustSupport
    rw [election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT child first second flags.1 flags.2 nonempty]
    exact election_series_child_ENTIRE_augmented_robust cut domain.2.1
  refine ⟨⟨loopless,strong,robust,?_⟩,first,second,?_⟩
  · intro root
    let childListing := sumListing (finListing 2) (subtypeListing vertices (fun v => cut.side (Sum.inr v)))
    apply (finite_collapse_iff_hu childListing.elements childListing.complete (strong root)).mpr
    exact election_factor_ENTIRE_WHOLE_original_parent_HU_TO_actual_closed_child_HU (sumListing (finListing 2) vertices)
      parent child embed injective localEdges first second flags.1 flags.2 forwardSound backwardSound root (toPole root)
      (collapse_hu (accepted.1.2.2.2 (embed root)))
  · intro same
    have values := congrArg Fin.val (Sum.inl.inj same)
    omega

/-- END-TO-END series-factor acceptance for ANY actual physical side:
original parent closability DERIVES the full child completion and its exact
FIVE-tag native code. No child validity or accepted-factor grammar is assumed. -/
theorem election_factor_ENTIRE_ANY_original_accepted_SERIES_SIDE_native_child_FIVE {U : Type}
    (vertices : FiniteListing U) {edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop} {joint : U} {outer : Fin 2}
    (cut : ElectionPhysicalSeriesSide edges joint outer)
    (parentAccepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))≠0) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesSideGraph cut) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices edges parentAccepted
  have rawConnected := election_series_cut_ENTIRE_domain_raw_connected edges domain joint
  have oneWay := election_factor_ENTIRE_native_ACCEPTED_connected_HAS_original_ONE_way_completion
    (sumListing (finListing 2) vertices) edges (Sum.inl 0) (Sum.inl 1) (rawConnected _ _) parentAccepted
  have childListing := sumListing (finListing 2) (subtypeListing vertices (fun v => cut.side (Sum.inr v)))
  apply election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags childListing
    (electionPhysicalSeriesSideGraph cut) (Sum.inl 0) (Sum.inl 1) (election_series_child_ENTIRE_raw_support_connected cut _ _)
  apply (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO childListing
    (electionPhysicalSeriesSideGraph cut) (Sum.inl 0) (Sum.inl 1)).mp
  rcases oneWay with forward | backward
  · have nonempty : (electionOriginalSeriesFactorExteriorFlags cut true false).1=true ∨
        (electionOriginalSeriesFactorExteriorFlags cut true false).2=true :=
      Or.inl (election_factor_ENTIRE_series_forward_PARENT_STRONG_DERIVES_child_FORWARD_exterior cut forward.1.2.1)
    exact ⟨_,_,nonempty,election_factor_ENTIRE_actual_SERIES_SIDE_exterior_completion_ORIGINAL_ACCEPTED vertices cut true false domain forward nonempty⟩
  · have nonempty : (electionOriginalSeriesFactorExteriorFlags cut false true).1=true ∨
        (electionOriginalSeriesFactorExteriorFlags cut false true).2=true :=
      Or.inr (election_factor_ENTIRE_series_backward_PARENT_STRONG_DERIVES_child_BACKWARD_exterior cut backward.1.2.1)
    exact ⟨_,_,nonempty,election_factor_ENTIRE_actual_SERIES_SIDE_exterior_completion_ORIGINAL_ACCEPTED vertices cut false true domain backward nonempty⟩

/-- BOTH actual canonical children of ANY accepted original physical
series parent have full native codes in the original FIVE base tags. -/
theorem election_factor_ENTIRE_ANY_original_accepted_SERIES_parent_BOTH_native_children_FIVE {U : Type}
    (vertices : FiniteListing U) {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (parentAccepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesCutAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  have first := election_factor_ENTIRE_ANY_original_accepted_SERIES_SIDE_native_child_FIVE vertices (electionPhysicalSeriesFirstSide data) parentAccepted
  have second := election_factor_ENTIRE_ANY_original_accepted_SERIES_SIDE_native_child_FIVE vertices (electionPhysicalSeriesSecondSide data) parentAccepted
  rw [election_series_child_ENTIRE_first_graph_physical] at first
  rw [election_series_child_ENTIRE_second_graph_physical] at second
  exact ⟨first,second⟩

/-- The ACTUAL native series source/glue result is joined to BOTH child
acceptance predicates, on the complete original independent physical stock. -/
theorem election_factor_ENTIRE_actual_SERIES_SOURCE_native_parent_BOTH_child_codes_FIVE {U : Type}
    (vertices : FiniteListing U) {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalExecutableGlueState true
        (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1))
        (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1))))≠0) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  rw [←election_series_cut_ENTIRE_native_series_code] at accepted
  exact election_factor_ENTIRE_ANY_original_accepted_SERIES_parent_BOTH_native_children_FIVE vertices data accepted

/-- EVERY original graph and actual separator inherit accepted children
through the SAME canonical cut extraction; the raw support domain is
DERIVED from the original parent code rather than supplied as a premise. -/
theorem election_factor_ENTIRE_original_GRAPH_BOTH_extracted_SERIES_children_FIVE {U : Type}
    (vertices : FiniteListing U) (edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (joint : U)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))≠0)
    (separates : ElectionPhysicalTerminalSeparator edges joint) :
    let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices edges accepted
    let data := electionPhysicalSeriesCutExtract edges domain joint separates
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
  dsimp only
  apply election_factor_ENTIRE_ANY_original_accepted_SERIES_parent_BOTH_native_children_FIVE vertices
  rw [election_series_cut_ENTIRE_graph_roundtrip]
  exact accepted

/-- The complete actual series recursive interface now includes BOTH
children's derived acceptance, alongside real domains/raw connectivity,
strict physical descent and the exact original native glue identity. -/
theorem election_factor_ENTIRE_actual_SERIES_SOURCE_WHOLE_recursive_interface {U : Type}
    (vertices : FiniteListing U) {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesCutAssemble data) (Sum.inl 0) (Sum.inl 1)))≠0) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    ElectionPhysicalTwoTerminalDomain (electionPhysicalSeriesFirstGraph data) ∧
    ElectionPhysicalTwoTerminalDomain (electionPhysicalSeriesSecondGraph data) ∧
    Strong (UndirectedSupport (electionPhysicalSeriesFirstGraph data)) ∧
    Strong (UndirectedSupport (electionPhysicalSeriesSecondGraph data)) ∧
    2+(subtypeListing vertices (fun v => data.left (Sum.inr v))).elements.length<2+vertices.elements.length ∧
    2+(subtypeListing vertices (fun v => v≠joint ∧ ¬data.left (Sum.inr v))).elements.length<2+vertices.elements.length ∧
    electionOriginalBlockFiniteCode (electionPhysicalSeriesCutAssemble data) (Sum.inl 0) (Sum.inl 1)=
      electionOriginalExecutableGlueState true
        (electionOriginalBlockFiniteCode (electionPhysicalSeriesFirstGraph data) (Sum.inl 0) (Sum.inl 1))
        (electionOriginalBlockFiniteCode (electionPhysicalSeriesSecondGraph data) (Sum.inl 0) (Sum.inl 1)) := by
  have five := election_factor_ENTIRE_ANY_original_accepted_SERIES_parent_BOTH_native_children_FIVE vertices data accepted
  exact ⟨five.1,five.2,election_series_child_ENTIRE_BOTH_actual_children_recursive_interface vertices data
    (election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices (electionPhysicalSeriesCutAssemble data) accepted)⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every strict original P/S factor in the SAME canonical physical tree
has its actual native closure tag in the five displayed base tags. This
records a graph property of existing codes, not an assumed accepted grammar.
Auxiliary edgeless root UNIT is not asserted to be a physical connected factor. -/
def electionSPCanonicalAllOriginalFactorTags : {U : Type}→ElectionSPCanonicalPhysicalCode U→Prop
  | _,.node frame first second => ∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalSeriesAssemble frame C
        (electionSPCanonicalPhysicalEvaluate (first C)) (electionSPCanonicalPhysicalEvaluate (second C))) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (first C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (second C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionSPCanonicalAllOriginalFactorTags (first C) ∧ electionSPCanonicalAllOriginalFactorTags (second C)

/-- ENTIRE original canonical P/S accepted-factor closure at arbitrary
depth. The exact actual parent graph yields EVERY immediate P/S factor,
then recursively ALL descendants, retaining each original physical carrier.
No accepted-child, grammar, count, depth-bound or finite-prefix premise occurs. -/
theorem election_factor_ENTIRE_ALL_original_canonical_RECURSIVE_factors_DERIVED_ACCEPTED {U : Type}
    (vertices : FiniteListing U) (code : ElectionSPCanonicalPhysicalCode U)
    (valid : ElectionSPCanonicalPhysicalValid code)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0) (Sum.inl 1)))≠0) :
    electionSPCanonicalAllOriginalFactorTags code := by
  have nonzero : ∀ tag : Nat,tag∈[2,4,10,12,14]→tag≠0 := by
    intro tag member same
    subst tag
    simp at member
  suffices claim : ∀ {T : Type} (tree : ElectionSPCanonicalPhysicalCode T),ElectionSPCanonicalPhysicalValid tree→
      ∀ listing : FiniteListing T,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate tree) (Sum.inl 0) (Sum.inl 1)))≠0→
      electionSPCanonicalAllOriginalFactorTags tree from claim code valid vertices accepted
  intro T tree allowed
  induction allowed with
  | @node T data first second firstValid secondValid firstGraph secondGraph firstIH secondIH =>
    intro listing parentAccepted
    have nativeParent : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data.parallel) (Sum.inl 0) (Sum.inl 1)))≠0 := by
      rw [election_sp_canonical_ENTIRE_valid_node_evaluates data first second firstGraph secondGraph] at parentAccepted
      exact parentAccepted
    have branchFive := election_factor_ENTIRE_ANY_original_accepted_PARALLEL_parent_ALL_native_children_FIVE listing data.parallel nativeParent
    intro C
    change Quotient data.parallel.partition at C
    let localListing := partitionBlockListing listing data.parallel.partition C
    have splitAccepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalSeriesCutAssemble (data.split C).snd) (Sum.inl 0) (Sum.inl 1)))≠0 := by
      rw [data.rebuilt C]
      exact nonzero _ (branchFive C)
    have childFive := election_factor_ENTIRE_ANY_original_accepted_SERIES_parent_BOTH_native_children_FIVE localListing (data.split C).snd splitAccepted
    have firstFive : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (first C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
      rw [firstGraph C]
      exact childFive.1
    have secondFive : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (second C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] := by
      rw [secondGraph C]
      exact childFive.2
    refine ⟨?_,firstFive,secondFive,?_,?_⟩
    · have firstChange := congrArg (fun
          (f : Sum (Fin 2) (ElectionPhysicalSeriesLeftInterior (data.split C).snd)→
            Sum (Fin 2) (ElectionPhysicalSeriesLeftInterior (data.split C).snd)→Prop) =>
          electionSPCanonicalSeriesAssemble (electionSPCanonicalNodeFrame data) C f
            (electionSPCanonicalPhysicalEvaluate (second C))) (firstGraph C)
      have secondChange := congrArg (fun
          (g : Sum (Fin 2) (ElectionPhysicalSeriesRightInterior (data.split C).snd)→
            Sum (Fin 2) (ElectionPhysicalSeriesRightInterior (data.split C).snd)→Prop) =>
          electionSPCanonicalSeriesAssemble (electionSPCanonicalNodeFrame data) C
            (electionPhysicalSeriesFirstGraph (data.split C).snd) g) (secondGraph C)
      have graphSame := firstChange.trans (secondChange.trans
        ((election_sp_canonical_ENTIRE_series_literal_reconstruction data C).trans (data.rebuilt C)))
      have nativeSame := congrArg (fun E => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode E (Sum.inl 0) (Sum.inl 1)))) graphSame
      exact Eq.mpr (congrArg (fun tag => tag∈[2,4,10,12,14]) nativeSame) (branchFive C)
    · exact firstIH C (subtypeListing localListing (fun v => (data.split C).snd.left (Sum.inr v))) (nonzero _ firstFive)
    · exact secondIH C (subtypeListing localListing (fun v => v≠(data.split C).fst ∧ ¬(data.split C).snd.left (Sum.inr v))) (nonzero _ secondFive)

/-- The genuine whole canonical native recursion discharges acceptance
of ALL recursive factors, through its SAME actual graph-code theorem. -/
theorem election_factor_ENTIRE_actual_CANONICAL_NATIVE_SOURCE_ALL_recursive_factors_ACCEPTED {U : Type}
    (vertices : FiniteListing U) (code : ElectionSPCanonicalPhysicalCode U)
    (valid : ElectionSPCanonicalPhysicalValid code)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPCanonicalNativeEvaluate code vertices))≠0) :
    electionSPCanonicalAllOriginalFactorTags code := by
  rw [election_sp_native_ENTIRE_ALL_canonical_codes_same_actual_graph vertices code valid] at accepted
  exact election_factor_ENTIRE_ALL_original_canonical_RECURSIVE_factors_DERIVED_ACCEPTED vertices code valid accepted

/-- EVERY accepted original graph obtains ALL factor acceptances through
its SAME canonical physical source extraction and original graph inverses.
The support domain is DERIVED from the genuine original native code. -/
theorem election_factor_ENTIRE_original_GRAPH_SOURCE_ALL_recursive_factors_ACCEPTED {U : Type}
    (vertices : FiniteListing U) (edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))≠0) :
    let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices edges accepted
    electionSPCanonicalAllOriginalFactorTags
      ((electionSPCanonicalPhysicalLabels vertices).forward ⟨edges,domain⟩).val := by
  let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices edges accepted
  let graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain E} := ⟨edges,domain⟩
  apply election_factor_ENTIRE_actual_CANONICAL_NATIVE_SOURCE_ALL_recursive_factors_ACCEPTED vertices
    ((electionSPCanonicalPhysicalLabels vertices).forward graph).val ((electionSPCanonicalPhysicalLabels vertices).forward graph).property
  change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPCanonicalSourceNativeEvaluate vertices graph))≠0
  rw [election_sp_native_ENTIRE_actual_canonical_source_getter]
  exact accepted

/-- WHOLE actual validated canonical source lists are unchanged by adding
EVERY recursive child acceptance to the true root-native filter. All code
multiplicities and independent original physical label stocks remain. -/
theorem election_factor_ENTIRE_WHOLE_CANONICAL_SOURCE_filter_ALL_recursive_factors_exact {U : Type}
    (vertices : FiniteListing U) (source : List (ElectionSPCanonicalValidatedCode U)) :
    source.filter (fun code => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPCanonicalNativeEvaluate code.val vertices))≠0 ∧ electionSPCanonicalAllOriginalFactorTags code.val))=
    source.filter (fun code => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPCanonicalNativeEvaluate code.val vertices))≠0)) := by
  induction source with
  | nil => rfl
  | cons code rest ih =>
    have same : (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPCanonicalNativeEvaluate code.val vertices))≠0 ∧ electionSPCanonicalAllOriginalFactorTags code.val) ↔
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPCanonicalNativeEvaluate code.val vertices))≠0 :=
      ⟨And.left,fun accepted => ⟨accepted,election_factor_ENTIRE_actual_CANONICAL_NATIVE_SOURCE_ALL_recursive_factors_ACCEPTED vertices code.val code.property accepted⟩⟩
    simp only [List.filter_cons,propext same,ih]

/-- Every complete weighted original canonical native source sum retains
its EXACT value under the DERIVED all-depth accepted-factor filter. No
unproved eleven-state congruence or compressed source loop is invoked. -/
theorem election_factor_ENTIRE_WHOLE_CANONICAL_NATIVE_SOURCE_WEIGHTED_SUM_ALL_factors_exact {U : Type}
    (vertices : FiniteListing U) (source : List (ElectionSPCanonicalValidatedCode U))
    (weight : ElectionSPCanonicalValidatedCode U→Nat) :
    ((source.filter (fun code => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPCanonicalNativeEvaluate code.val vertices))≠0 ∧ electionSPCanonicalAllOriginalFactorTags code.val))).map weight).sum=
    ((source.filter (fun code => decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPCanonicalNativeEvaluate code.val vertices))≠0))).map weight).sum := by
  rw [election_factor_ENTIRE_WHOLE_CANONICAL_SOURCE_filter_ALL_recursive_factors_exact vertices source]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The manuscript's opposite directed prefix: its new first pole is
fresh and the old first pole points into it. The old second pole remains. -/
def electionOriginalOppositeDirectedPrefix {V : Type} (network : V→V→Prop) (first : V) :=
  freshSinkRelation network (fun v => v=first)

/-- The actual forward closure of that prefix is the literal old graph
with the single two-edge return first→fresh→second. -/
theorem election_prefix_ENTIRE_actual_FORWARD_graph_IS_original_RETURN {V : Type}
    (network : V→V→Prop) (first second : V) :
    electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true false=
      entryReturnRelation network second (fun v => v=first) := by
  funext a b
  apply propext
  cases a <;> cases b <;>
    simp [electionOriginalPoleClosure,electionOriginalOppositeDirectedPrefix,freshSinkRelation,entryReturnRelation,hubRelation]

/-- Every original virtual forward arc expands through the SAME fresh
physical prefix vertex, preserving the entire original path endpoints. -/
theorem election_prefix_ENTIRE_child_FORWARD_REACH_expands_THROUGH_fresh {V : Type}
    (network : V→V→Prop) (first second a b : V)
    (path : Reach (electionOriginalPoleClosure network first second true false) a b) :
    Reach (entryReturnRelation network second (fun v => v=first)) (some a) (some b) := by
  apply reach_lift some (path:=path)
  intro x y edge
  rcases edge with old | added | impossible
  · exact reach_edge old
  · have through : Reach (entryReturnRelation network second (fun v => v=first)) (some first) (some second) :=
      .tail (reach_edge (show entryReturnRelation network second (fun v => v=first) (some first) none from rfl)) rfl
    simpa only [added.2.1,added.2.2] using through
  · cases impossible.1

/-- The complete original return graph is strong EXACTLY when the old
network's forward closure is strong, with every original vertex retained. -/
theorem election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG {V : Type}
    (network : V→V→Prop) (first second : V) :
    Strong (entryReturnRelation network second (fun v => v=first)) ↔
      Strong (electionOriginalPoleClosure network first second true false) := by
  constructor
  · intro strong a b
    have projected := reach_map_skipping (fun v : Option V => v.getD second)
      (F:=electionOriginalPoleClosure network first second true false)
      (fun x y (edge : entryReturnRelation network second (fun v => v=first) x y) => by
        cases x with
        | none =>
          cases y with
          | none => exact False.elim edge
          | some y => exact Or.inl edge.symm
        | some x =>
          cases y with
          | none => exact Or.inr (Or.inr (Or.inl ⟨rfl,edge,rfl⟩))
          | some y => exact Or.inr (Or.inl edge)) (strong (some a) (some b))
    exact projected
  · intro strong a b
    have old := fun x y => election_prefix_ENTIRE_child_FORWARD_REACH_expands_THROUGH_fresh network first second x y (strong x y)
    cases a with
    | none =>
      cases b with
      | none => exact .refl
      | some b => exact reach_trans (reach_edge (show entryReturnRelation network second (fun v => v=first) none (some second) from rfl)) (old second b)
    | some a =>
      cases b with
      | none => exact .tail (old a first) rfl
      | some b => exact old a b

/-- Original raw support connectivity is DERIVED from a strong forward
completion; the closing edge is replaced by its actual original return path. -/
theorem election_prefix_ENTIRE_child_FORWARD_STRONG_DERIVES_RAW_support_connected {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true false)) : Strong (UndirectedSupport network) := by
  have returnPath := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network first second strong
  intro a b
  rcases election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route network first second a b (strong a b) with old | through
  · exact directed_reach_support old
  · exact reach_trans (directed_reach_support through.1)
      (reach_trans (support_reach_symmetric (directed_reach_support returnPath)) (directed_reach_support through.2))

/-- Project either fresh-vertex pole choice onto the exact old forward
support. Every original arc and both fresh incident edges are retained. -/
theorem election_prefix_ENTIRE_RETURN_support_projection_either_pole {V : Type}
    (network : V→V→Prop) (first second fallback : V) (pole : fallback=first ∨ fallback=second)
    (a b : Option V) (edge : UndirectedSupport (entryReturnRelation network second (fun v => v=first)) a b) :
    a.getD fallback=b.getD fallback ∨
      UndirectedSupport (electionOriginalPoleClosure network first second true false) (a.getD fallback) (b.getD fallback) := by
  have poles (x y : V) (xPole : x=first ∨ x=second) (yPole : y=first ∨ y=second) :
      x=y ∨ UndirectedSupport (electionOriginalPoleClosure network first second true false) x y := by
    by_cases same : x=y
    · exact Or.inl same
    apply Or.inr
    refine ⟨same,?_⟩
    rcases xPole with xf | xs <;> rcases yPole with yf | ys
    · exact False.elim (same (xf.trans yf.symm))
    · exact Or.inl (Or.inr (Or.inl ⟨rfl,xf,ys⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,yf,xs⟩))
    · exact False.elim (same (xs.trans ys.symm))
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (edge.1 rfl)
    | some b => exact poles fallback b pole (edge.2.elim (fun same => Or.inr same) (fun same => Or.inl same))
  | some a =>
    cases b with
    | none => exact poles a fallback (edge.2.elim (fun same => Or.inl same) (fun same => Or.inr same)) pole
    | some b =>
      exact Or.inr ⟨(fun same => edge.1 (congrArg some same)),
        edge.2.elim (fun old => Or.inl (Or.inl old)) (fun old => Or.inr (Or.inl old))⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original return vertex can be projected to either surviving pole,
so EVERY old-vertex-deleted support path lifts to the exact old forward
closure. The fallback is chosen to survive the actual deletion. -/
theorem election_prefix_ENTIRE_RETURN_robust_IMPLIES_child_FORWARD_robust {V : Type}
    (network : V→V→Prop) (first second : V) (distinct : first≠second)
    (robust : RobustSupport (entryReturnRelation network second (fun v => v=first)) (fun _ => True)) :
    RobustSupport (electionOriginalPoleClosure network first second true false) (fun _ => True) := by
  refine ⟨⟨first,trivial⟩,?_,?_⟩
  · intro a b
    have path := reach_map Subtype.val (fun _ _ edge => edge)
      (robust.2.1 ⟨some a.val,trivial⟩ ⟨some b.val,trivial⟩)
    have projected := reach_map_skipping (fun v : Option V => v.getD first)
      (election_prefix_ENTIRE_RETURN_support_projection_either_pole network first second first (Or.inl rfl)) path
    exact (reach_induced_iff a b).mpr (reach_mono (fun _ _ edge => ⟨trivial,trivial,edge⟩) projected)
  · intro deleted _ a b
    have choice : ∃ fallback : V,(fallback=first ∨ fallback=second) ∧ fallback≠deleted := by
      by_cases safe : first≠deleted
      · exact ⟨first,Or.inl rfl,safe⟩
      · have same : first=deleted := Classical.byContradiction safe
        exact ⟨second,Or.inr rfl,fun equal => distinct (same.trans equal.symm)⟩
    obtain ⟨fallback,pole,safe⟩ := choice
    have survives : ∀ v : Option V,v≠some deleted→v.getD fallback≠deleted := by
      intro v allowed
      cases v with
      | none => exact safe
      | some v => exact fun same => allowed (congrArg some same)
    let parentFirst : {v : Option V // True ∧ v≠some deleted} :=
      ⟨some a.val,trivial,fun same => a.property.2 (Option.some.inj same)⟩
    let parentLast : {v : Option V // True ∧ v≠some deleted} :=
      ⟨some b.val,trivial,fun same => b.property.2 (Option.some.inj same)⟩
    have path : Reach (deleteVertex (UndirectedSupport (entryReturnRelation network second (fun v => v=first))) (some deleted)) (some a.val) (some b.val) :=
      reach_map Subtype.val (fun x y edge => ⟨x.property.2,y.property.2,edge⟩)
        (robust.2.2 (some deleted) trivial parentFirst parentLast)
    have projected := reach_map_skipping (fun v : Option V => v.getD fallback)
      (F:=deleteVertex (UndirectedSupport (electionOriginalPoleClosure network first second true false)) deleted)
      (fun x y edge => (election_prefix_ENTIRE_RETURN_support_projection_either_pole network first second fallback pole x y edge.2.2).elim
        Or.inl (fun step => Or.inr ⟨survives x edge.1,survives y edge.2.1,step⟩)) path
    exact (reach_induced_iff a b).mpr
      (reach_mono (fun _ _ edge => ⟨⟨trivial,edge.1⟩,⟨trivial,edge.2.1⟩,edge.2.2⟩) projected)

/-- A whole old-deleted forward-support path expands through the actual
fresh prefix vertex. All original endpoints and the deleted old vertex
are retained exactly; the fresh vertex is never confused with an old one. -/
theorem election_prefix_ENTIRE_child_FORWARD_deleted_SUPPORT_expands {V : Type}
    (network : V→V→Prop) (first second deleted a b : V)
    (path : Reach (deleteVertex (UndirectedSupport (electionOriginalPoleClosure network first second true false)) deleted) a b) :
    Reach (deleteVertex (UndirectedSupport (entryReturnRelation network second (fun v => v=first))) (some deleted)) (some a) (some b) := by
  have directed (x y : V) (xNe : x≠deleted) (yNe : y≠deleted)
      (edge : electionOriginalPoleClosure network first second true false x y) :
      Reach (deleteVertex (entryReturnRelation network second (fun v => v=first)) (some deleted)) (some x) (some y) := by
    rcases edge with old | added | impossible
    · exact reach_edge ⟨(fun same => xNe (Option.some.inj same)),(fun same => yNe (Option.some.inj same)),old⟩
    · have firstNe : first≠deleted := by simpa only [added.2.1] using xNe
      have secondNe : second≠deleted := by simpa only [added.2.2] using yNe
      have through : Reach (deleteVertex (entryReturnRelation network second (fun v => v=first)) (some deleted)) (some first) (some second) := by
        have enter : deleteVertex (entryReturnRelation network second (fun v => v=first)) (some deleted) (some first) none :=
          ⟨(fun same => firstNe (Option.some.inj same)),(fun same => by cases same),rfl⟩
        have leave : deleteVertex (entryReturnRelation network second (fun v => v=first)) (some deleted) none (some second) :=
          ⟨(fun same => by cases same),(fun same => secondNe (Option.some.inj same)),rfl⟩
        exact .tail (reach_edge enter) leave
      simpa only [added.2.1,added.2.2] using through
    · cases impossible.1
  apply reach_lift some (path:=path)
  intro x y edge
  rcases edge.2.2.2 with forward | backward
  · exact reach_mono (fun _ _ arc => support_deleted_edge arc) (directed_reach_support (directed x y edge.1 edge.2.1 forward))
  · exact deleted_support_reach_symmetric
      (reach_mono (fun _ _ arc => support_deleted_edge arc) (directed_reach_support (directed y x edge.2.1 edge.1 backward)))

/-- Subdividing the actual forward closing edge by the fresh prefix
preserves the ENTIRE original robust-support predicate. Deleting the fresh
vertex uses the DERIVED raw connectivity; deleting an old vertex uses the
full original child deletion and a surviving pole. -/
theorem election_prefix_ENTIRE_child_FORWARD_robust_STRONG_IMPLIES_RETURN_robust {V : Type}
    (network : V→V→Prop) (first second : V) (distinct : first≠second)
    (strong : Strong (electionOriginalPoleClosure network first second true false))
    (robust : RobustSupport (electionOriginalPoleClosure network first second true false) (fun _ => True)) :
    RobustSupport (entryReturnRelation network second (fun v => v=first)) (fun _ => True) := by
  let parent := entryReturnRelation network second (fun v => v=first)
  have raw := election_prefix_ENTIRE_child_FORWARD_STRONG_DERIVES_RAW_support_connected network first second strong
  have rawEdge : ∀ a b,UndirectedSupport network a b→UndirectedSupport parent (some a) (some b) := by
    intro a b edge
    exact ⟨(fun same => edge.1 (Option.some.inj same)),edge.2⟩
  have attach : ∀ pole : V,(pole=first ∨ pole=second)→UndirectedSupport parent none (some pole) := by
    intro pole member
    refine ⟨(fun same => by cases same),?_⟩
    exact member.elim (fun same => Or.inr same) (fun same => Or.inl same)
  have connect : ∀ v : Option V,Reach (UndirectedSupport parent) v (some first) := by
    intro v
    cases v with
    | none => exact reach_edge (attach first (Or.inl rfl))
    | some v => exact reach_map some rawEdge (raw v first)
  have deletedPath : ∀ deleted a b : Option V,a≠deleted→b≠deleted→
      Reach (deleteVertex (UndirectedSupport parent) deleted) a b := by
    intro deleted a b aNe bNe
    cases deleted with
    | none =>
      cases a with
      | none => exact False.elim (aNe rfl)
      | some a =>
        cases b with
        | none => exact False.elim (bNe rfl)
        | some b =>
          exact reach_map some (fun x y edge => ⟨(fun same => by cases same),(fun same => by cases same),rawEdge x y edge⟩) (raw a b)
    | some deleted =>
      have choice : ∃ fallback : V,(fallback=first ∨ fallback=second) ∧ fallback≠deleted := by
        by_cases safe : first≠deleted
        · exact ⟨first,Or.inl rfl,safe⟩
        · have same : first=deleted := Classical.byContradiction safe
          exact ⟨second,Or.inr rfl,fun equal => distinct (same.trans equal.symm)⟩
      obtain ⟨fallback,pole,safe⟩ := choice
      have toBase : ∀ v : Option V,v≠some deleted→
          Reach (deleteVertex (UndirectedSupport parent) (some deleted)) v (some fallback) := by
        intro v survives
        cases v with
        | none => exact reach_edge ⟨(fun same => by cases same),(fun same => safe (Option.some.inj same)),attach fallback pole⟩
        | some v =>
          have vNe : v≠deleted := fun same => survives (congrArg some same)
          let childFirst : {x : V // True ∧ x≠deleted} := ⟨v,trivial,vNe⟩
          let childLast : {x : V // True ∧ x≠deleted} := ⟨fallback,trivial,safe⟩
          have oldPath : Reach (deleteVertex (UndirectedSupport (electionOriginalPoleClosure network first second true false)) deleted) v fallback :=
            reach_map Subtype.val (fun x y edge => ⟨x.property.2,y.property.2,edge⟩)
              (robust.2.2 deleted trivial childFirst childLast)
          exact election_prefix_ENTIRE_child_FORWARD_deleted_SUPPORT_expands network first second deleted v fallback oldPath
      exact reach_trans (toBase a aNe) (deleted_support_reach_symmetric (toBase b bNe))
  refine ⟨⟨none,trivial⟩,?_,?_⟩
  · intro a b
    exact (reach_induced_iff a b).mpr (reach_mono (fun _ _ edge => ⟨trivial,trivial,edge⟩)
      (reach_trans (connect a.val) (support_reach_symmetric (connect b.val))))
  · intro deleted _ a b
    exact (reach_induced_iff a b).mpr (reach_mono (fun _ _ edge => ⟨⟨trivial,edge.1⟩,⟨trivial,edge.2.1⟩,edge.2.2⟩)
      (deletedPath deleted a.val b.val a.property.2 b.property.2))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The legal T2 contraction of the ACTUAL fresh return vertex yields
all old forward-closure arcs, without assuming that the raw old graph is
strong. Reachability to the removed vertex is taken from the actual parent. -/
theorem election_prefix_ENTIRE_actual_RETURN_HU_DERIVES_child_FORWARD_HU {V : Type}
    (network : V→V→Prop) (first second root : V)
    (strong : Strong (entryReturnRelation network second (fun v => v=first)))
    (valid : HUreducible (entryReturnRelation network second (fun v => v=first)) (some root)) :
    HUreducible (electionOriginalPoleClosure network first second true false) root := by
  let predecessor := entry_return_unique_predecessor (E:=network) (e:=second) (u:=first)
    (exits:=fun v => v=first) rfl (fun _ same => same)
  let lift : V→Survivors (none : Option V) := fun v => ⟨some v,by simp⟩
  have mapped : ∀ v,mergeMap (some first) none predecessor.2.1 (some v)=lift v :=
    fun v => mergeMap_survivor _ _ _ (lift v)
  have removed : mergeMap (some first) none predecessor.2.1 none=lift first := mergeMap_removed _ _ _
  have contracted := hu_contract_forward predecessor (lift root) (strong (some root) none) valid
  apply hu_injective_pullback lift (fun _ _ same => Option.some.inj (congrArg Subtype.val same)) _ contracted
  intro a b edge
  rcases edge with old | added | impossible
  · exact ⟨some a,some b,old,mapped a,mapped b⟩
  · rcases added with ⟨flag,fromEq,toEq⟩
    subst a
    subst b
    exact ⟨none,some second,rfl,removed,mapped second⟩
  · cases impossible.1

/-- EVERY original root, including the fresh prefix pole, is literally
T1/T2 valid when the old forward closure is. The old direct shortcut is
added using the verified allowed-return theorem, then deleted with a
DERIVED strongness proof for the actual subdivided graph. -/
theorem election_prefix_ENTIRE_child_FORWARD_every_root_DERIVES_actual_RETURN_every_root {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure network first second true false))
    (valid : ∀ root,T1T2Collapse (electionOriginalPoleClosure network first second true false) root) :
    ∀ root,T1T2Collapse (entryReturnRelation network second (fun v => v=first)) root := by
  let closed := electionOriginalPoleClosure network first second true false
  have larger : ∀ root,T1T2Collapse (entryReturnRelation closed second (fun v => v=first)) root :=
    allowed_return_every_header vertices strong valid (u:=first) rfl (fun _ same => same)
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  have subset : ∀ a b,entryReturnRelation network second (fun v => v=first) a b→
      entryReturnRelation closed second (fun v => v=first) a b := by
    intro a b edge
    cases a with
    | none => cases b with
      | none => exact False.elim edge
      | some b => exact edge
    | some a => cases b with
      | none => exact edge
      | some b => exact Or.inl edge
  exact election_eleven_closure_ENTIRE_every_root_STRONG_spanning_edge_subgraph (optionVertexListing vertices) _ _ subset
    ((election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG network first second).mpr strong) larger

/-- ENTIRE original proper-block acceptance of the real forward prefix
is EXACTLY original forward acceptance of the unchanged old network.
Both implications retain every original root, robust-support deletion,
physical vertex, pole distinction and strongness clause. -/
theorem election_prefix_ENTIRE_actual_FORWARD_original_ACCEPTANCE_IFF_child_FORWARD {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) (distinct : first≠second) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true false) ↔
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) := by
  rw [election_prefix_ENTIRE_actual_FORWARD_graph_IS_original_RETURN]
  constructor
  · intro parent
    have strong := (election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG network first second).mp parent.1.2.1
    have loopless : Loopless (electionOriginalPoleClosure network first second true false) := by
      intro v edge
      rcases edge with old | added | impossible
      · exact parent.1.1 (some v) old
      · exact distinct (added.2.1.symm.trans added.2.2)
      · cases impossible.1
    refine ⟨⟨loopless,strong,election_prefix_ENTIRE_RETURN_robust_IMPLIES_child_FORWARD_robust network first second distinct parent.1.2.2.1,?_⟩,first,second,distinct⟩
    intro root
    exact (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr
      (election_prefix_ENTIRE_actual_RETURN_HU_DERIVES_child_FORWARD_HU network first second root parent.1.2.1
        (collapse_hu (parent.1.2.2.2 (some root))))
  · intro child
    have rawLoopless : Loopless network := fun v edge => child.1.1 v (Or.inl edge)
    exact ⟨⟨entry_return_loopless rawLoopless second (fun v => v=first),
      (election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG network first second).mpr child.1.2.1,
      election_prefix_ENTIRE_child_FORWARD_robust_STRONG_IMPLIES_RETURN_robust network first second distinct child.1.2.1 child.1.2.2.1,
      election_prefix_ENTIRE_child_FORWARD_every_root_DERIVES_actual_RETURN_every_root vertices network first second child.1.2.1 child.1.2.2.2⟩,
      none,some second,fun same => by cases same⟩

/-- The new first pole is a genuine sink under backward-only closure;
therefore that actual original acceptance test ALWAYS fails. -/
theorem election_prefix_ENTIRE_actual_BACKWARD_original_ACCEPTANCE_FALSE {V : Type}
    (network : V→V→Prop) (first second : V) :
    ¬ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) false true) := by
  intro accepted
  have sink : ∀ v,¬electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) false true none v := by
    intro v edge
    rcases edge with old | impossible | added
    · exact old
    · cases impossible.1
    · cases added.2.1
  have impossible := option_sink_reach_from_none sink (accepted.1.2.1 none (some second))
  cases impossible

/-- The bidirected prefix projects to the OLD forward closure, with its
fresh-second two-cycle skipped. Thus its strongness cannot create a false
positive for the old forward test. -/
theorem election_prefix_ENTIRE_actual_BIDIRECTED_STRONG_DERIVES_child_FORWARD_STRONG {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true true)) :
    Strong (electionOriginalPoleClosure network first second true false) := by
  intro a b
  have project : ∀ x y,electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true true x y→
      (x.getD second=y.getD second ∨ electionOriginalPoleClosure network first second true false (x.getD second) (y.getD second)) := by
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none =>
        rcases edge with old | added | added
        · exact False.elim old
        · cases added.2.2
        · cases added.2.1
      | some y =>
        rcases edge with old | added | added
        · exact False.elim old
        · exact Or.inl (Option.some.inj added.2.2).symm
        · cases added.2.1
    | some x =>
      cases y with
      | none =>
        rcases edge with old | added | added
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,old,rfl⟩))
        · cases added.2.1
        · exact Or.inl (Option.some.inj added.2.1)
      | some y =>
        rcases edge with old | added | added
        · exact Or.inr (Or.inl old)
        · cases added.2.1
        · cases added.2.2
  exact reach_map_skipping (fun v : Option V => v.getD second) project (strong (some a) (some b))

/-- Actual bidirected-prefix acceptance IMPLIES actual forward-prefix
acceptance, by full original strongness, support and root-reduction clauses. -/
theorem election_prefix_ENTIRE_actual_BIDIRECTED_ACCEPTANCE_IMPLIES_FORWARD {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (accepted : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true true)) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true false) := by
  apply election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK (optionVertexListing vertices)
    (electionOriginalOppositeDirectedPrefix network first) none (some second) accepted
  rw [election_prefix_ENTIRE_actual_FORWARD_graph_IS_original_RETURN]
  exact (election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG network first second).mpr
    (election_prefix_ENTIRE_actual_BIDIRECTED_STRONG_DERIVES_child_FORWARD_STRONG network first second accepted.1.2.1)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The THREE actual nonempty bare prefix edges on the same fresh pole:
forward, backward and bidirected. No child graph or old label is changed. -/
def electionOriginalBareEdgePrefix {V : Type} (mode : Fin 3) (network : V→V→Prop) (first : V) :
    Option V→Option V→Prop
  | none,none => False
  | none,some v => v=first ∧ (mode.val=0 ∨ mode.val=2)
  | some v,none => v=first ∧ (mode.val=1 ∨ mode.val=2)
  | some a,some b => network a b

theorem election_prefix_ENTIRE_actual_BACKWARD_bare_prefix_IS_opposite_prefix {V : Type}
    (network : V→V→Prop) (first : V) :
    electionOriginalBareEdgePrefix 1 network first=electionOriginalOppositeDirectedPrefix network first := by
  funext a b
  cases a <;> cases b <;> simp [electionOriginalBareEdgePrefix,electionOriginalOppositeDirectedPrefix,freshSinkRelation]

/-- Actual fresh and old physical vertices are mapped bijectively to the
existing native THREE-boundary series carrier. Both outer pins and the
old first-pole joint are literal coordinates. -/
def electionOriginalBarePrefixSeriesLabels (U : Type) :
    LabelIso (Option (Sum (Fin 2) U)) (ElectionMSOSeriesCarrier (Fin 0) U) where
  forward vertex := match vertex with
    | none => Sum.inl 0
    | some (Sum.inl pole) => if pole.val=0 then Sum.inl 1 else Sum.inl 2
    | some (Sum.inr value) => Sum.inr (Sum.inr value)
  backward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then none else if pole.val=1 then some (Sum.inl 0) else some (Sum.inl 1)
    | Sum.inr (Sum.inl absent) => Fin.elim0 absent
    | Sum.inr (Sum.inr value) => some (Sum.inr value)
  left_inverse vertex := by
    rcases vertex with _ | (pole | value)
    · rfl
    · rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
    · rfl
  right_inverse vertex := by
    rcases vertex with pole | (absent | value)
    · rcases election_mso_series_ENTIRE_three_boundary_cases pole with rfl | rfl | rfl <;> rfl
    · exact Fin.elim0 absent
    · rfl

/-- Complete original physical graph equality for EVERY bare prefix
mode and EVERY original old network, under the exact actual series labels. -/
theorem election_prefix_ENTIRE_ALL_modes_physical_GRAPH_IS_native_series_union {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (mode : Fin 3) :
    transportedRelation (electionOriginalBarePrefixSeriesLabels U) (electionOriginalBareEdgePrefix mode network (Sum.inl 0))=
      electionMSOSeriesEdges (fun a b => electionSPSeedBoolRelation (some mode) a b=true) network := by
  funext a b
  apply propext
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  all_goals try exact Fin.elim0 a
  all_goals try exact Fin.elim0 b
  all_goals try rcases election_mso_series_ENTIRE_three_boundary_cases a with rfl | rfl | rfl
  all_goals try rcases election_mso_series_ENTIRE_three_boundary_cases b with rfl | rfl | rfl
  all_goals simp [transportedRelation,electionOriginalBarePrefixSeriesLabels,electionOriginalBareEdgePrefix,
    electionMSOSeriesEdges,electionMSOSeriesLeftActive,electionMSOSeriesRightActive,
    electionMSOSeriesLeftProjection,electionMSOSeriesRightProjection,electionSPSeedBoolRelation]

/-- Literal existing complete native series operation with a real bare
edge seed. This uses the FULL proved code, not an assumed eleven-state map. -/
def electionOriginalBarePrefixNative (mode : Fin 3) (state : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionOriginalExecutableGlueState true (electionSPExecutableSeedState (some mode)) state

/-- End-to-end actual bare-prefix native code equals the ORIGINAL finite
code of its exact physical graph, for ALL three edge modes and ALL sizes. -/
theorem election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (mode : Fin 3) :
    electionOriginalBarePrefixNative mode (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=
      electionOriginalBlockFiniteCode (electionOriginalBareEdgePrefix mode network (Sum.inl 0)) none (some (Sum.inl 1)) := by
  let seed : Sum (Fin 2) (Fin 0)→Sum (Fin 2) (Fin 0)→Prop := fun a b => electionSPSeedBoolRelation (some mode) a b=true
  have seedCode := election_sp_states_ENTIRE_every_expression_actual_graph (.edge mode)
  change electionSPExecutableSeedState (some mode)=electionOriginalBlockFiniteCode seed (Sum.inl 0) (Sum.inl 1) at seedCode
  have relabel := election_mso_type_ENTIRE_actual_pole_code_relabel (electionOriginalBarePrefixSeriesLabels U)
    (electionOriginalBareEdgePrefix mode network (Sum.inl 0)) none (some (Sum.inl 1))
  rw [election_prefix_ENTIRE_ALL_modes_physical_GRAPH_IS_native_series_union] at relabel
  change electionOriginalBlockFiniteCode (electionOriginalBareEdgePrefix mode network (Sum.inl 0)) none (some (Sum.inl 1))=
    electionOriginalBlockFiniteCode (electionMSOSeriesEdges seed network) (Sum.inl 0) (Sum.inl 2) at relabel
  unfold electionOriginalBarePrefixNative
  rw [seedCode,election_mso_native_glue_ENTIRE_original_block_code]
  exact relabel.symm

/-- EVERY actual native closure query of EVERY bare prefix mode is its
full original graph/root/support predicate. This binds both promotion and
bidirected-prefix survival to actual original physical graphs. -/
theorem election_prefix_ENTIRE_ALL_modes_NATIVE_closure_TEST_IFF_original_GRAPH {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (mode : Fin 3) (forward backward : Bool) :
    electionOriginalExecutableClosureAccept forward backward
      (electionOriginalBarePrefixNative mode (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=true ↔
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix mode network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward) := by
  rw [election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE]
  exact election_mso_native_poles_ENTIRE_ALL_original_closure_acceptance
    (optionVertexListing (sumListing (finListing 2) vertices)) _ _ _ _ _

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The full native opposite prefix is exactly the SAME physical fresh
sink prefix, with its original ordered outer pins. -/
theorem election_prefix_ENTIRE_native_OPPOSITE_IS_complete_original_GRAPH_CODE {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=
      electionOriginalBlockFiniteCode (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) := by
  rw [election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE,
    election_prefix_ENTIRE_actual_BACKWARD_bare_prefix_IS_opposite_prefix]

/-- ALL THREE actual native prefix bits: its forward bit is the unchanged
child's forward bit; its backward bit is FALSE; its last bit is the
GENUINE original bidirected physical-prefix acceptance predicate. -/
theorem election_prefix_ENTIRE_native_OPPOSITE_WHOLE_three_BITS {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=
    ((electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1,false,
      decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true))) := by
  rw [election_prefix_ENTIRE_native_OPPOSITE_IS_complete_original_GRAPH_CODE,
    election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (optionVertexListing (sumListing (finListing 2) vertices))]
  apply Prod.ext
  · rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
    change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true false))=
      decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false))
    apply congrArg (fun p : Prop => decide p)
    apply propext
    exact election_prefix_ENTIRE_actual_FORWARD_original_ACCEPTANCE_IFF_child_FORWARD (sumListing (finListing 2) vertices)
      network (Sum.inl 0) (Sum.inl 1) (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega)
  · apply Prod.ext
    · change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) false true))=false
      exact decide_eq_false (election_prefix_ENTIRE_actual_BACKWARD_original_ACCEPTANCE_FALSE network (Sum.inl 0) (Sum.inl 1))
    · rfl

/-- Actual native prefix promotion cannot manufacture old forward
acceptance. This follows from the original bidirected-to-forward prefix
graph implication and the exact native graph predicates. -/
theorem election_prefix_ENTIRE_native_OPPOSITE_bidirected_BIT_IMPLIES_child_FORWARD {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2=true→
    (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1=true := by
  intro yes
  rw [election_prefix_ENTIRE_native_OPPOSITE_WHOLE_three_BITS vertices network] at yes
  have bidirected := of_decide_eq_true yes
  have forward := election_prefix_ENTIRE_actual_BIDIRECTED_ACCEPTANCE_IMPLIES_FORWARD (sumListing (finListing 2) vertices)
    network (Sum.inl 0) (Sum.inl 1) bidirected
  have child := (election_prefix_ENTIRE_actual_FORWARD_original_ACCEPTANCE_IFF_child_FORWARD (sumListing (finListing 2) vertices)
    network (Sum.inl 0) (Sum.inl 1) (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega)).mp forward
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
  change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false))=true
  exact decide_eq_true child

/-- ENTIRE native opposite-prefix output is the exact original zero/A/C
case distinction, with the genuine whole-graph promotion bit evaluated
by the full native code. No arbitrary residual oracle is supplied. -/
theorem election_prefix_ENTIRE_native_OPPOSITE_WHOLE_original_TAG_exact {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))=
    if (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1 then
      (if (electionOriginalNetworkClosureSignature
        (electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2 then 10 else 2) else 0 := by
  have bits := election_prefix_ENTIRE_native_OPPOSITE_WHOLE_three_BITS vertices network
  have first := congrArg Prod.fst bits
  have backward := congrArg (fun s : Bool×Bool×Bool => s.2.1) bits
  have finiteBits : ∀ a b c d : Bool,a=d→b=false→(c=true→d=true)→
      electionOriginalNetworkClosureTag (a,b,c)=(if d then (if c then 10 else 2) else 0) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [electionOriginalNetworkClosureTag]
  exact finiteBits _ _ _ _ first backward (election_prefix_ENTIRE_native_OPPOSITE_bidirected_BIT_IMPLIES_child_FORWARD vertices network)

/-- Every actual full native opposite prefix has only zero/A/C output,
for ALL original old graphs and ALL orders, rather than a bounded scan. -/
theorem election_prefix_ENTIRE_native_OPPOSITE_original_TAG_IN_zero_A_C {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 1 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))∈[0,2,10] := by
  rw [election_prefix_ENTIRE_native_OPPOSITE_WHOLE_original_TAG_exact vertices network]
  cases (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1 <;>
    cases (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 1
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2 <;> simp

/-- Promotion and survival are native queries on the proved FULL source
state. Their graph semantics below are mandatory; these definitions alone
do not establish an eleven-state classifier or constructor congruence. -/
noncomputable def electionOriginalOneWayPrefixPromotion (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 1 state))=10)

noncomputable def electionOriginalBidirectedPrefixSurvival (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 2 state))≠0)

/-- Opposite-prefix promotion is EXACTLY the original whole physical
bidirected-prefix proper-block/root predicate at every graph size. -/
theorem election_prefix_ENTIRE_native_PROMOTION_IFF_original_WHOLE_graph {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true) := by
  unfold electionOriginalOneWayPrefixPromotion
  rw [decide_eq_true_eq,election_prefix_ENTIRE_native_OPPOSITE_WHOLE_original_TAG_exact vertices network]
  have bits := election_prefix_ENTIRE_native_OPPOSITE_WHOLE_three_BITS vertices network
  have promotion := congrArg (fun s : Bool×Bool×Bool => s.2.2) bits
  have implication := election_prefix_ENTIRE_native_OPPOSITE_bidirected_BIT_IMPLIES_child_FORWARD vertices network
  have arithmetic : ∀ old promoted : Bool,(promoted=true→old=true)→
      ((if old then (if promoted then 10 else 2) else 0)=10 ↔ promoted=true) := by
    intro old promoted
    cases old <;> cases promoted <;> simp
  rw [arithmetic _ _ implication,promotion]
  exact ⟨fun yes => of_decide_eq_true yes,fun proper => decide_eq_true proper⟩

/-- One bidirected-prefix survival is EXACTLY existence of an original
nonempty proper completion of THAT actual graph on its full physical stock. -/
theorem election_prefix_ENTIRE_native_BIDIRECTED_SURVIVAL_IFF_original_WHOLE_graph {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=true ↔
      ∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
        ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
          (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward) := by
  unfold electionOriginalBidirectedPrefixSurvival
  rw [decide_eq_true_eq,election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE]
  exact (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
    (optionVertexListing (sumListing (finListing 2) vertices)) _ none (some (Sum.inl 1))).symm

/-- Actual canonical native child results can be prefixed in ANY of the
three physical modes and queried with ANY original closure flags. The whole
source/graph query is exact, without a residual-state or child-count model. -/
theorem election_prefix_ENTIRE_CANONICAL_NATIVE_SOURCE_ALL_prefix_queries_original_GRAPH {U : Type}
    (vertices : FiniteListing U) (code : ElectionSPCanonicalPhysicalCode U)
    (valid : ElectionSPCanonicalPhysicalValid code) (mode : Fin 3) (forward backward : Bool) :
    electionOriginalExecutableClosureAccept forward backward
      (electionOriginalBarePrefixNative mode (electionSPCanonicalNativeEvaluate code vertices))=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix mode (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0))
          none (some (Sum.inl 1)) forward backward) := by
  rw [election_sp_native_ENTIRE_ALL_canonical_codes_same_actual_graph vertices code valid]
  exact election_prefix_ENTIRE_ALL_modes_NATIVE_closure_TEST_IFF_original_GRAPH vertices _ mode forward backward

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The mirror bare forward prefix with backward closure is the SAME
single-return construction, now exiting at the old second pole. -/
theorem election_prefix_ENTIRE_actual_MIRROR_BACKWARD_graph_IS_original_RETURN {V : Type}
    (network : V→V→Prop) (first second : V) :
    electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) false true=
      entryReturnRelation network first (fun v => v=second) := by
  funext a b
  apply propext
  cases a <;> cases b <;>
    simp [electionOriginalPoleClosure,electionOriginalBareEdgePrefix,entryReturnRelation,hubRelation]

/-- Exact original backward acceptance is preserved by the MIRROR
opposite edge prefix, including the original whole robust/root clauses. -/
theorem election_prefix_ENTIRE_actual_MIRROR_BACKWARD_ACCEPTANCE_IFF_child_BACKWARD {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) (distinct : first≠second) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) false true) ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) := by
  rw [election_prefix_ENTIRE_actual_MIRROR_BACKWARD_graph_IS_original_RETURN]
  have law := election_prefix_ENTIRE_actual_FORWARD_original_ACCEPTANCE_IFF_child_FORWARD vertices network second first (Ne.symm distinct)
  rw [election_prefix_ENTIRE_actual_FORWARD_graph_IS_original_RETURN,
    election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at law
  exact law

/-- A mirror prefix has a genuine fresh source under forward-only
closure, so that original strong proper-block test ALWAYS fails. -/
theorem election_prefix_ENTIRE_actual_MIRROR_FORWARD_ACCEPTANCE_FALSE {V : Type}
    (network : V→V→Prop) (first second : V) :
    ¬ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true false) := by
  intro accepted
  have source : ∀ v,¬electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true false v none := by
    intro v edge
    rcases edge with old | added | impossible
    · cases v <;> simp [electionOriginalBareEdgePrefix] at old
    · cases added.2.2
    · cases impossible.1
  have impossible := option_sink_reach_from_none (F:=fun a b =>
      electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true false b a)
    source (reach_reverse (accepted.1.2.1 (some second) none))
  cases impossible

/-- The actual mirror bidirected prefix projects to the old BACKWARD
closure; its fresh-second two-cycle is skipped on that same original stock. -/
theorem election_prefix_ENTIRE_actual_MIRROR_BIDIRECTED_STRONG_DERIVES_child_BACKWARD {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true true)) :
    Strong (electionOriginalPoleClosure network first second false true) := by
  intro a b
  have project : ∀ x y,electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true true x y→
      (x.getD second=y.getD second ∨ electionOriginalPoleClosure network first second false true (x.getD second) (y.getD second)) := by
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none =>
        rcases edge with old | added | added
        · exact False.elim old
        · cases added.2.2
        · cases added.2.1
      | some y =>
        rcases edge with old | added | added
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,old.1⟩))
        · exact Or.inl (Option.some.inj added.2.2).symm
        · cases added.2.1
    | some x =>
      cases y with
      | none =>
        rcases edge with old | added | added
        · simp [electionOriginalBareEdgePrefix] at old
        · cases added.2.1
        · exact Or.inl (Option.some.inj added.2.1)
      | some y =>
        rcases edge with old | added | added
        · exact Or.inr (Or.inl old)
        · cases added.2.1
        · cases added.2.2
  exact reach_map_skipping (fun v : Option V => v.getD second) project (strong (some a) (some b))

/-- The mirror bidirected test implies its genuine backward test, with
EVERY original root/support/nontriviality condition preserved. -/
theorem election_prefix_ENTIRE_actual_MIRROR_BIDIRECTED_ACCEPTANCE_IMPLIES_BACKWARD {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (accepted : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) true true)) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) false true) := by
  have oldStrong := election_prefix_ENTIRE_actual_MIRROR_BIDIRECTED_STRONG_DERIVES_child_BACKWARD network first second accepted.1.2.1
  have swappedOld : Strong (electionOriginalPoleClosure network second first true false) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact oldStrong
  have returnStrong := (election_prefix_ENTIRE_actual_RETURN_STRONG_IFF_child_FORWARD_STRONG network second first).mpr swappedOld
  have smallStrong : Strong (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) none (some second) false true) := by
    rw [election_prefix_ENTIRE_actual_MIRROR_BACKWARD_graph_IS_original_RETURN]
    exact returnStrong
  have swappedAccepted : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) (some second) none true true) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact accepted
  have swappedStrong : Strong (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 0 network first) (some second) none true false) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact smallStrong
  have result := election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK (optionVertexListing vertices)
    (electionOriginalBareEdgePrefix 0 network first) (some second) none swappedAccepted swappedStrong
  rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at result
  exact result

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ALL THREE actual native prefix bits: its forward bit is FALSE; its backward bit is the unchanged
child's backward bit; its last bit is the
GENUINE original bidirected physical-prefix acceptance predicate. -/
theorem election_prefix_ENTIRE_native_MIRROR_WHOLE_three_BITS {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 0 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=
    (false,(electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1,
      decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true))) := by
  rw [election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE,
    election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (optionVertexListing (sumListing (finListing 2) vertices))]
  apply Prod.ext
  · change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true false))=false
    exact decide_eq_false (election_prefix_ENTIRE_actual_MIRROR_FORWARD_ACCEPTANCE_FALSE network (Sum.inl 0) (Sum.inl 1))
  · apply Prod.ext
    · rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) false true))=
        decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) false true))
      apply congrArg (fun p : Prop => decide p)
      apply propext
      exact election_prefix_ENTIRE_actual_MIRROR_BACKWARD_ACCEPTANCE_IFF_child_BACKWARD (sumListing (finListing 2) vertices)
        network (Sum.inl 0) (Sum.inl 1) (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega)
    · rfl

/-- Actual native prefix promotion cannot manufacture old backward
acceptance. This follows from the original bidirected-to-forward prefix
graph implication and the exact native graph predicates. -/
theorem election_prefix_ENTIRE_native_MIRROR_bidirected_BIT_IMPLIES_child_BACKWARD {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 0 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2=true→
    (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1=true := by
  intro yes
  rw [election_prefix_ENTIRE_native_MIRROR_WHOLE_three_BITS vertices network] at yes
  have bidirected := of_decide_eq_true yes
  have forward := election_prefix_ENTIRE_actual_MIRROR_BIDIRECTED_ACCEPTANCE_IMPLIES_BACKWARD (sumListing (finListing 2) vertices)
    network (Sum.inl 0) (Sum.inl 1) bidirected
  have child := (election_prefix_ENTIRE_actual_MIRROR_BACKWARD_ACCEPTANCE_IFF_child_BACKWARD (sumListing (finListing 2) vertices)
    network (Sum.inl 0) (Sum.inl 1) (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega)).mp forward
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
  change decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) false true))=true
  exact decide_eq_true child

/-- ENTIRE native mirror-prefix output is the exact original zero/B/D
case distinction, with the genuine whole-graph promotion bit evaluated
by the full native code. No arbitrary residual oracle is supplied. -/
theorem election_prefix_ENTIRE_native_MIRROR_WHOLE_original_TAG_exact {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 0 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))=
    if (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1 then
      (if (electionOriginalNetworkClosureSignature
        (electionOriginalBarePrefixNative 0 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2 then 12 else 4) else 0 := by
  have bits := election_prefix_ENTIRE_native_MIRROR_WHOLE_three_BITS vertices network
  have first := congrArg Prod.fst bits
  have backward := congrArg (fun s : Bool×Bool×Bool => s.2.1) bits
  have finiteBits : ∀ a b c d : Bool,a=false→b=d→(c=true→d=true)→
      electionOriginalNetworkClosureTag (a,b,c)=(if d then (if c then 12 else 4) else 0) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [electionOriginalNetworkClosureTag]
  exact finiteBits _ _ _ _ first backward (election_prefix_ENTIRE_native_MIRROR_bidirected_BIT_IMPLIES_child_BACKWARD vertices network)

/-- Every actual full native mirror prefix has only zero/B/D output,
for ALL original old graphs and ALL orders, rather than a bounded scan. -/
theorem election_prefix_ENTIRE_native_MIRROR_original_TAG_IN_zero_B_D {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 0 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))∈[0,4,12] := by
  rw [election_prefix_ENTIRE_native_MIRROR_WHOLE_original_TAG_exact vertices network]
  cases (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1 <;>
    cases (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 0
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))).2.2 <;> simp

/-- The MIRROR one-way promotion query uses the actual forward bare
prefix and its D output, independently of the A-side orientation. -/
noncomputable def electionOriginalMirrorOneWayPrefixPromotion (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 0 state))=12)

/-- Mirror promotion is EXACTLY the original bidirected completion of
its genuine fresh forward prefix, at every original physical graph size. -/
theorem election_prefix_ENTIRE_native_MIRROR_PROMOTION_IFF_original_WHOLE_graph {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true) := by
  unfold electionOriginalMirrorOneWayPrefixPromotion
  rw [decide_eq_true_eq,election_prefix_ENTIRE_native_MIRROR_WHOLE_original_TAG_exact vertices network]
  have bits := election_prefix_ENTIRE_native_MIRROR_WHOLE_three_BITS vertices network
  have promotion := congrArg (fun s : Bool×Bool×Bool => s.2.2) bits
  have implication := election_prefix_ENTIRE_native_MIRROR_bidirected_BIT_IMPLIES_child_BACKWARD vertices network
  have arithmetic : ∀ old promoted : Bool,(promoted=true→old=true)→
      ((if old then (if promoted then 12 else 4) else 0)=12 ↔ promoted=true) := by
    intro old promoted
    cases old <;> cases promoted <;> simp
  rw [arithmetic _ _ implication,promotion]
  exact ⟨fun yes => of_decide_eq_true yes,fun proper => decide_eq_true proper⟩

/-- BOTH genuine residual promotion tests and bidirected survival of the
SAME actual canonical native source are the original full physical graph
predicates. No refinement classifier, transition model or size bound is
assumed; all original robust support and every-root reduction clauses remain. -/
theorem election_prefix_ENTIRE_CANONICAL_NATIVE_SOURCE_BOTH_promotions_AND_survival_original_GRAPH {U : Type}
    (vertices : FiniteListing U) (code : ElectionSPCanonicalPhysicalCode U)
    (valid : ElectionSPCanonicalPhysicalValid code) :
    (electionOriginalOneWayPrefixPromotion (electionSPCanonicalNativeEvaluate code vertices)=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalOppositeDirectedPrefix (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0))
          none (some (Sum.inl 1)) true true)) ∧
    (electionOriginalMirrorOneWayPrefixPromotion (electionSPCanonicalNativeEvaluate code vertices)=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 0 (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0))
          none (some (Sum.inl 1)) true true)) ∧
    (electionOriginalBidirectedPrefixSurvival (electionSPCanonicalNativeEvaluate code vertices)=true ↔
      ∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
        ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
          (electionOriginalBareEdgePrefix 2 (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0))
            none (some (Sum.inl 1)) forward backward)) := by
  rw [election_sp_native_ENTIRE_ALL_canonical_codes_same_actual_graph vertices code valid]
  exact ⟨election_prefix_ENTIRE_native_PROMOTION_IFF_original_WHOLE_graph vertices _,
    election_prefix_ENTIRE_native_MIRROR_PROMOTION_IFF_original_WHOLE_graph vertices _,
    election_prefix_ENTIRE_native_BIDIRECTED_SURVIVAL_IFF_original_WHOLE_graph vertices _⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual two-cycle has no original header when both its vertices
are reachable from the root while avoiding the other. -/
theorem election_prefix_ENTIRE_two_CYCLE_independent_ROOT_paths_FORBID_HU {V : Type}
    (edges : V→V→Prop) (root first second : V) (distinct : first≠second)
    (rootFirst : first≠root) (rootSecond : second≠root)
    (forward : edges first second) (backward : edges second first)
    (avoidFirst : Reach (deleteVertex edges first) root second)
    (avoidSecond : Reach (deleteVertex edges second) root first) : ¬HUreducible edges root := by
  intro valid
  have cycle : SimpleCycle edges first [first,second] :=
    ⟨.cons forward (.cons backward .nil),by simp,by simp [distinct]⟩
  obtain ⟨header,member,dominates⟩ := hu_has_cycle_headers valid first [first,second] cycle
  rcases List.mem_cons.mp member with rfl | member
  · rcases dominates second (by simp) with same | same | noPath
    · exact rootFirst same
    · exact distinct same
    · exact noPath avoidFirst
  · have same : header=second := by simpa using member
    subst header
    rcases dominates first (by simp) with same | same | noPath
    · exact rootSecond same
    · exact distinct same.symm
    · exact noPath avoidSecond

/-- The original root-deleted SCC contains both old poles. Two actual
fresh-root arcs into it contradict the unique-entry theorem. No grammar,
SCC-entry oracle or bounded scan is used. -/
theorem election_prefix_ENTIRE_original_mutual_POLES_two_FRESH_entries_FORBID_PROPER {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (distinct : first≠second) (poleSCC : SameSCC network first second)
    (parent : Option V→Option V→Prop)
    (oldEdges : ∀ a b,network a b→parent (some a) (some b))
    (firstEntry : parent none (some first)) (secondEntry : parent none (some second)) :
    ¬ElectionOriginalProperBlockCondition parent := by
  intro accepted
  let listing := optionVertexListing vertices
  have deleted : SameSCC (deleteVertex parent none) (some first) (some second) :=
    ⟨reach_map some (fun a b edge => ⟨(by simp),(by simp),oldEdges a b edge⟩) poleSCC.1,
     reach_map some (fun a b edge => ⟨(by simp),(by simp),oldEdges a b edge⟩) poleSCC.2⟩
  have firstInside : DeletedSCC parent none (some first) (some first) := ⟨(by simp),sameSCC_refl _ _⟩
  have secondInside : DeletedSCC parent none (some first) (some second) := ⟨(by simp),deleted⟩
  have outside : ¬DeletedSCC parent none (some first) none := fun h => h.1 rfl
  obtain ⟨entry,_,_,unique⟩ := hu_deleted_scc_unique_entry listing.elements listing.complete
    (accepted.1.2.1 none) (collapse_hu (accepted.1.2.2.2 none)) (show some first≠none by simp)
  have same : some first=some second := (unique none (some first) outside firstInside firstEntry).trans
    (unique none (some second) outside secondInside secondEntry).symm
  exact distinct (Option.some.inj same)

/-- Any real forward/bidirected bare prefix with a forward completion
would give two distinct entries into the original poleSCC-pole SCC. -/
theorem election_prefix_ENTIRE_mutual_POLES_FORBID_actual_FRESH_FORWARD_completion {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (distinct : first≠second) (poleSCC : SameSCC network first second)
    (mode : Fin 3) (pointsForward : mode.val=0 ∨ mode.val=2) (backward : Bool) :
    ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix mode network first) none (some second) true backward) := by
  apply election_prefix_ENTIRE_original_mutual_POLES_two_FRESH_entries_FORBID_PROPER vertices network first second distinct poleSCC
  · intro a b edge
    exact Or.inl edge
  · exact Or.inl ⟨rfl,pointsForward⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

/-- The backward completion of the real bidirected prefix has the
fresh/first two-cycle and two original root routes, so has no HU header. -/
theorem election_prefix_ENTIRE_original_RETURN_FORBIDS_actual_BIDIRECTED_prefix_BACKWARD {V : Type}
    (network : V→V→Prop) (first second : V) (distinct : first≠second)
    (returnPath : Reach network second first) (forward : Bool) :
    ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 2 network first) none (some second) forward true) := by
  intro accepted
  let parent := electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 network first) none (some second) forward true
  have avoidFresh : Reach (deleteVertex parent none) (some second) (some first) :=
    reach_map some (fun a b edge => ⟨(by simp),(by simp),Or.inl edge⟩) returnPath
  have avoidFirst : Reach (deleteVertex parent (some first)) (some second) none :=
    reach_edge ⟨(fun same => distinct (Option.some.inj same).symm),(by simp),Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  apply election_prefix_ENTIRE_two_CYCLE_independent_ROOT_paths_FORBID_HU parent (some second) none (some first)
    (by simp) (by simp) (fun same => distinct (Option.some.inj same))
    (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inl ⟨rfl,Or.inr rfl⟩) avoidFresh avoidFirst
    (collapse_hu (accepted.1.2.2.2 (some second)))

/-- A genuine original first-to-second route already forbids promotion
by the opposite directed prefix: its fresh/second cycle has no header. -/
theorem election_prefix_ENTIRE_original_FORWARD_path_FORBIDS_OPPOSITE_promotion {V : Type}
    (network : V→V→Prop) (first second : V) (distinct : first≠second)
    (forwardPath : Reach network first second) :
    ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network first) none (some second) true true) := by
  intro accepted
  let parent := electionOriginalPoleClosure (electionOriginalOppositeDirectedPrefix network first) none (some second) true true
  have avoidFresh : Reach (deleteVertex parent none) (some first) (some second) :=
    reach_map some (fun a b edge => ⟨(by simp),(by simp),Or.inl edge⟩) forwardPath
  have avoidSecond : Reach (deleteVertex parent (some second)) (some first) none :=
    reach_edge ⟨(fun same => distinct (Option.some.inj same)),(by simp),Or.inl rfl⟩
  apply election_prefix_ENTIRE_two_CYCLE_independent_ROOT_paths_FORBID_HU parent (some first) none (some second)
    (by simp) (by simp) (fun same => distinct (Option.some.inj same).symm)
    (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) avoidFresh avoidSecond
    (collapse_hu (accepted.1.2.2.2 (some first)))

/-- EVERY nonempty original completion of a real bidirected prefix is
excluded on the SAME stock when both old pole routes actually exist. -/
theorem election_prefix_ENTIRE_original_MUTUAL_POLES_FORBID_WHOLE_bidirected_SURVIVAL {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (distinct : first≠second) (poleSCC : SameSCC network first second) :
    ¬∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 2 network first) none (some second) forward backward) := by
  rintro ⟨forward,backward,nonempty,accepted⟩
  rcases nonempty with rfl | rfl
  · exact election_prefix_ENTIRE_mutual_POLES_FORBID_actual_FRESH_FORWARD_completion vertices network first second
      distinct poleSCC 2 (Or.inr rfl) backward accepted
  · exact election_prefix_ENTIRE_original_RETURN_FORBIDS_actual_BIDIRECTED_prefix_BACKWARD network first second distinct poleSCC.2 forward accepted

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A literal original A/B tag entails the corresponding full original
proper completion; no accepted-factor or source-output oracle is assumed. -/
theorem election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=2) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false) := by
  have bit : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=2→a=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have yes := bit _ _ _ tag
  have physical := congrArg (fun bits : Bool×Bool×Bool => bits.1)
    (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1))
  exact of_decide_eq_true (physical.symm.trans yes)

theorem election_prefix_ENTIRE_actual_B_native_TAG_DERIVES_original_BACKWARD {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=4) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) false true) := by
  have bit : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=4→b=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have yes := bit _ _ _ tag
  have physical := congrArg (fun bits : Bool×Bool×Bool => bits.2.1)
    (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1))
  exact of_decide_eq_true (physical.symm.trans yes)

/-- Exact FULL native bidirected-prefix output is zero on every original
network whose actual poles are in the same original SCC. -/
theorem election_prefix_ENTIRE_actual_MUTUAL_POLES_native_BIDIRECTED_PREFIX_TAG_ZERO {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (poleSCC : SameSCC network (Sum.inl 0) (Sum.inl 1)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 2 (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))=0 := by
  rw [election_prefix_ENTIRE_ALL_modes_NATIVE_IS_complete_original_physical_CODE]
  apply Classical.byContradiction
  intro nonzero
  have accepted := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
    (optionVertexListing (sumListing (finListing 2) vertices))
    (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1))).mpr nonzero
  exact election_prefix_ENTIRE_original_MUTUAL_POLES_FORBID_WHOLE_bidirected_SURVIVAL (sumListing (finListing 2) vertices)
    network (Sum.inl 0) (Sum.inl 1) (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega) poleSCC accepted

/-- BOTH native promotion flags and the survival flag are FALSE, derived
from original SCC paths and all original graph/root predicates. -/
theorem election_prefix_ENTIRE_actual_MUTUAL_POLES_BOTH_promotions_AND_survival_FALSE {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (poleSCC : SameSCC network (Sum.inl 0) (Sum.inl 1)) :
    electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false ∧
    electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false ∧
    electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false := by
  have distinct : (Sum.inl 0 : Sum (Fin 2) U)≠Sum.inl 1 := by
    intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega
  constructor
  · cases yes : electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)) with
    | false => rfl
    | true =>
      exact False.elim (election_prefix_ENTIRE_original_FORWARD_path_FORBIDS_OPPOSITE_promotion network _ _ distinct poleSCC.1
        ((election_prefix_ENTIRE_native_PROMOTION_IFF_original_WHOLE_graph vertices network).mp yes))
  · constructor
    · cases yes : electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)) with
      | false => rfl
      | true =>
        exact False.elim (election_prefix_ENTIRE_mutual_POLES_FORBID_actual_FRESH_FORWARD_completion
          (sumListing (finListing 2) vertices) network _ _ distinct poleSCC 0 (Or.inl rfl) true
          ((election_prefix_ENTIRE_native_MIRROR_PROMOTION_IFF_original_WHOLE_graph vertices network).mp yes))
    · unfold electionOriginalBidirectedPrefixSurvival
      rw [election_prefix_ENTIRE_actual_MUTUAL_POLES_native_BIDIRECTED_PREFIX_TAG_ZERO vertices network poleSCC]
      simp

/-- A's ACTUAL forward reference plus its native tag produces both
original pole routes, rather than assuming a raw-strong P grammar. -/
theorem election_prefix_ENTIRE_original_A_FORWARD_reference_DERIVES_mutual_POLES {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=2)
    (reference : network (Sum.inl 0) (Sum.inl 1)) : SameSCC network (Sum.inl 0) (Sum.inl 1) := by
  have accepted := election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD vertices network tag
  exact ⟨reach_edge reference,election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network _ _ accepted.1.2.1⟩

/-- The mirror B reference obtains the SAME genuine mutual-pole routes
by the original backward completion and literal pole exchange. -/
theorem election_prefix_ENTIRE_original_B_BACKWARD_reference_DERIVES_mutual_POLES {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=4)
    (reference : network (Sum.inl 1) (Sum.inl 0)) : SameSCC network (Sum.inl 0) (Sum.inl 1) := by
  have accepted := election_prefix_ENTIRE_actual_B_native_TAG_DERIVES_original_BACKWARD vertices network tag
  have strong : Strong (electionOriginalPoleClosure network (Sum.inl 1) (Sum.inl 0) true false) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact accepted.1.2.1
  exact ⟨election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network _ _ strong,reach_edge reference⟩

/-- Original canonical nodes retain their literal physical forward and
backward references under the COMPLETE recursive graph evaluator. -/
theorem election_prefix_ENTIRE_CANONICAL_NODE_actual_DIRECTED_references {U : Type}
    (frame : ElectionSPCanonicalNodeFrame U)
    (first : (C : Quotient frame.partition)→ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalFirstInterior frame C))
    (second : (C : Quotient frame.partition)→ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalSecondInterior frame C)) :
    (frame.forward=true→electionSPCanonicalPhysicalEvaluate (.node frame first second) (Sum.inl 0) (Sum.inl 1)) ∧
    (frame.backward=true→electionSPCanonicalPhysicalEvaluate (.node frame first second) (Sum.inl 1) (Sum.inl 0)) := by
  exact ⟨fun yes => Or.inl (Or.inl ⟨rfl,rfl,yes⟩),fun yes => Or.inl (Or.inr ⟨rfl,rfl,yes⟩)⟩

/-- End-to-end actual canonical P-reference subcase: an A output with
its real forward reference, or mirror B with its real backward reference,
DERIVES the old SCC routes and ALL three genuine residual-query exclusions.
The unflagged multiple-branch P case is not assumed or claimed here. -/
theorem election_prefix_ENTIRE_CANONICAL_NATIVE_SOURCE_A_B_actual_REFERENCE_BOTH_promotions_survival_ZERO {U : Type}
    (vertices : FiniteListing U) (frame : ElectionSPCanonicalNodeFrame U)
    (first : (C : Quotient frame.partition)→ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalFirstInterior frame C))
    (second : (C : Quotient frame.partition)→ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalSecondInterior frame C))
    (valid : ElectionSPCanonicalPhysicalValid (.node frame first second))
    (reference :
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPCanonicalNativeEvaluate (.node frame first second) vertices))=2 ∧ frame.forward=true) ∨
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPCanonicalNativeEvaluate (.node frame first second) vertices))=4 ∧ frame.backward=true)) :
    SameSCC (electionSPCanonicalPhysicalEvaluate (.node frame first second)) (Sum.inl 0) (Sum.inl 1) ∧
    electionOriginalOneWayPrefixPromotion (electionSPCanonicalNativeEvaluate (.node frame first second) vertices)=false ∧
    electionOriginalMirrorOneWayPrefixPromotion (electionSPCanonicalNativeEvaluate (.node frame first second) vertices)=false ∧
    electionOriginalBidirectedPrefixSurvival (electionSPCanonicalNativeEvaluate (.node frame first second) vertices)=false ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 2 (electionSPCanonicalNativeEvaluate (.node frame first second) vertices)))=0 := by
  rw [election_sp_native_ENTIRE_ALL_canonical_codes_same_actual_graph vertices _ valid] at reference ⊢
  have edges := election_prefix_ENTIRE_CANONICAL_NODE_actual_DIRECTED_references frame first second
  have poleSCC : SameSCC (electionSPCanonicalPhysicalEvaluate (.node frame first second)) (Sum.inl 0) (Sum.inl 1) := by
    rcases reference with ⟨tag,forward⟩ | ⟨tag,backward⟩
    · exact election_prefix_ENTIRE_original_A_FORWARD_reference_DERIVES_mutual_POLES vertices _ tag (edges.1 forward)
    · exact election_prefix_ENTIRE_original_B_BACKWARD_reference_DERIVES_mutual_POLES vertices _ tag (edges.2 backward)
  have flags := election_prefix_ENTIRE_actual_MUTUAL_POLES_BOTH_promotions_AND_survival_FALSE vertices _ poleSCC
  exact ⟨poleSCC,flags.1,flags.2.1,flags.2.2,election_prefix_ENTIRE_actual_MUTUAL_POLES_native_BIDIRECTED_PREFIX_TAG_ZERO vertices _ poleSCC⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An actual one-way reference case derives its own original support
domain, canonical physical extraction and native source result. BOTH
promotion flags and bidirected-prefix output vanish on THAT actual getter,
with no code, SCC, accepted-child or source-model premise. -/
theorem election_prefix_ENTIRE_original_GRAPH_actual_REFERENCE_SOURCE_BOTH_promotions_survival_ZERO {U : Type}
    (vertices : FiniteListing U) (edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (reference :
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))=2 ∧ edges (Sum.inl 0) (Sum.inl 1)) ∨
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))=4 ∧ edges (Sum.inl 1) (Sum.inl 0))) :
    let nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)))≠0 := by
      rcases reference with ⟨tag,_⟩ | ⟨tag,_⟩ <;> simp [tag]
    let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices edges nonzero
    let graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain E} := ⟨edges,domain⟩
    SameSCC edges (Sum.inl 0) (Sum.inl 1) ∧
    electionOriginalOneWayPrefixPromotion (electionSPCanonicalSourceNativeEvaluate vertices graph)=false ∧
    electionOriginalMirrorOneWayPrefixPromotion (electionSPCanonicalSourceNativeEvaluate vertices graph)=false ∧
    electionOriginalBidirectedPrefixSurvival (electionSPCanonicalSourceNativeEvaluate vertices graph)=false ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBarePrefixNative 2 (electionSPCanonicalSourceNativeEvaluate vertices graph)))=0 := by
  dsimp only
  rw [election_sp_native_ENTIRE_actual_canonical_source_getter]
  have poleSCC : SameSCC edges (Sum.inl 0) (Sum.inl 1) := by
    rcases reference with ⟨tag,forward⟩ | ⟨tag,backward⟩
    · exact election_prefix_ENTIRE_original_A_FORWARD_reference_DERIVES_mutual_POLES vertices edges tag forward
    · exact election_prefix_ENTIRE_original_B_BACKWARD_reference_DERIVES_mutual_POLES vertices edges tag backward
  have flags := election_prefix_ENTIRE_actual_MUTUAL_POLES_BOTH_promotions_AND_survival_FALSE vertices edges poleSCC
  exact ⟨poleSCC,flags.1,flags.2.1,flags.2.2,election_prefix_ENTIRE_actual_MUTUAL_POLES_native_BIDIRECTED_PREFIX_TAG_ZERO vertices edges poleSCC⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every DISTINCT ordered pair of actual child poles is a genuine
DIRECTED edge in its original bidirected completion. -/
theorem election_parallel_ENTIRE_augmented_child_ALL_directed_POLE_edges {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (a b : Fin 2) (different : a≠b) :
    electionPhysicalParallelAugmentedChild data C (Sum.inl a) (Sum.inl b) := by
  rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl <;>
    rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
  · exact False.elim (different rfl)
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · exact False.elim (different rfl)

/-- The complete retained physical induced graph equals the SAME
original child with its real bidirected reference; all pole and private
arcs, including independent parent pole flags, are retained exactly. -/
theorem election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    electionPhysicalParallelAugmentedChild data C a b ↔
      electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
        (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) := by
  constructor
  · intro edge
    rcases edge with old | added | added
    · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp old).1
    · exact Or.inr (Or.inl ⟨rfl,congrArg (electionPhysicalParallelBranchEmbedding _ C) added.2.1,
        congrArg (electionPhysicalParallelBranchEmbedding _ C) added.2.2⟩)
    · exact Or.inr (Or.inr ⟨rfl,congrArg (electionPhysicalParallelBranchEmbedding _ C) added.2.1,
        congrArg (electionPhysicalParallelBranchEmbedding _ C) added.2.2⟩)
  · intro edge
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have different : a≠b := by
          intro same
          subst b
          exact (election_physical_parallel_ENTIRE_assemble_loopless (electionPhysicalParallelAugmentData data)) (Sum.inl a)
            (Eq.mpr (congrArg (fun E => E (Sum.inl a) (Sum.inl a)) (election_physical_child_ENTIRE_augment_data_graph data)) edge)
        exact election_parallel_ENTIRE_augmented_child_ALL_directed_POLE_edges data C a b different
      | inr b =>
        rcases edge with old | added | added
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases added.2.2
        · cases added.2.2
    | inr a =>
      cases b with
      | inl b =>
        rcases edge with old | added | added
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases added.2.1
        · cases added.2.1
      | inr b =>
        rcases edge with old | added | added
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases added.2.1
        · cases added.2.1

/-- The existing physical retraction preserves every DIRECTED parent
arc, or collapses its endpoints. The full bidirected boundary is used
only for actual exterior pole-to-pole steps. -/
theorem election_parallel_ENTIRE_WHOLE_bidirected_parent_DIRECTED_retraction_STEP {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (fallback : Fin 2)
    (a b : Sum (Fin 2) U)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true a b) :
    electionPhysicalParallelChildRetraction data C fallback a=electionPhysicalParallelChildRetraction data C fallback b ∨
      electionPhysicalParallelAugmentedChild data C
        (electionPhysicalParallelChildRetraction data C fallback a) (electionPhysicalParallelChildRetraction data C fallback b) := by
  have poles (a b : Fin 2) : (Sum.inl a : Sum (Fin 2) (PartitionBlock data.partition C))=Sum.inl b ∨
      electionPhysicalParallelAugmentedChild data C (Sum.inl a) (Sum.inl b) := by
    by_cases same : a=b
    · exact Or.inl (congrArg Sum.inl same)
    · exact Or.inr (election_parallel_ENTIRE_augmented_child_ALL_directed_POLE_edges data C a b same)
  have old : electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data) a b :=
    Eq.mpr (congrArg (fun E => E a b) (election_physical_child_ENTIRE_augment_data_graph data)) edge
  rcases a with a | a <;> rcases b with b | b
  · exact poles a b
  · by_cases member : Quotient.mk data.partition b=C
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_left member]
      exact Or.inr ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C (Sum.inl a) (Sum.inr ⟨b,member⟩)).mpr edge)
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_right member]
      exact poles a fallback
  · by_cases member : Quotient.mk data.partition a=C
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_left member]
      exact Or.inr ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C (Sum.inr ⟨a,member⟩) (Sum.inl b)).mpr edge)
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_right member]
      exact poles fallback b
  · have same := election_physical_child_ENTIRE_actual_interior_class (electionPhysicalParallelAugmentData data) (Or.inl old)
    by_cases first : Quotient.mk data.partition a=C <;> by_cases second : Quotient.mk data.partition b=C
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_left first,dite_eq_left second]
      exact Or.inr ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C
        (Sum.inr ⟨a,first⟩) (Sum.inr ⟨b,second⟩)).mpr edge)
    · exact False.elim (second (same.symm.trans first))
    · exact False.elim (first (same.trans second))
    · simp only [electionPhysicalParallelChildRetraction,dite_eq_right first,dite_eq_right second]
      exact Or.inl trivial

/-- BOTH original directed deleted-path maps: every whole parent route
between retained vertices projects to the real child at the SAME deletion;
every actual child route embeds back. Every original root is permitted. -/
theorem election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_REACH_IFF_actual_child {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    Reach (deleteVertex
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (electionPhysicalParallelBranchEmbedding _ C deleted))
      (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) ↔
    Reach (deleteVertex (electionPhysicalParallelAugmentedChild data C) deleted) a b := by
  constructor
  · intro path
    have other : ∃ fallback : Fin 2,(Sum.inl fallback : Sum (Fin 2) (PartitionBlock data.partition C))≠deleted := by
      cases deleted with
      | inr _ => exact ⟨0,by simp⟩
      | inl pole =>
        rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
        · exact ⟨1,by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega⟩
        · exact ⟨0,by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega⟩
    obtain ⟨fallback,safe⟩ := other
    have projected := reach_map_skipping (F:=deleteVertex (electionPhysicalParallelAugmentedChild data C) deleted)
      (electionPhysicalParallelChildRetraction data C fallback)
      (fun x y edge => (election_parallel_ENTIRE_WHOLE_bidirected_parent_DIRECTED_retraction_STEP data C fallback x y edge.2.2).elim
        Or.inl (fun step => Or.inr ⟨election_physical_child_ENTIRE_retraction_avoids_deleted data C fallback deleted safe x edge.1,
          election_physical_child_ENTIRE_retraction_avoids_deleted data C fallback deleted safe y edge.2.1,step⟩)) path
    rw [election_physical_child_ENTIRE_retraction_fixes_embedding,election_physical_child_ENTIRE_retraction_fixes_embedding] at projected
    exact projected
  · intro path
    exact reach_map (electionPhysicalParallelBranchEmbedding _ C)
      (fun x y edge => ⟨(fun same => edge.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
        (fun same => edge.2.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
        (election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C x y).mp edge.2.2⟩) path

/-- Exact SCC membership after EVERY retained deletion, in BOTH
physical directions, with no strong/accepted-child premise. -/
theorem election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted anchor vertex : Sum (Fin 2) (PartitionBlock data.partition C)) :
    DeletedSCC
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (electionPhysicalParallelBranchEmbedding _ C deleted) (electionPhysicalParallelBranchEmbedding _ C anchor)
      (electionPhysicalParallelBranchEmbedding _ C vertex) ↔
    DeletedSCC (electionPhysicalParallelAugmentedChild data C) deleted anchor vertex := by
  unfold DeletedSCC SameSCC
  rw [election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_REACH_IFF_actual_child,
    election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_REACH_IFF_actual_child]
  exact and_congr ⟨fun ne same => ne (congrArg (electionPhysicalParallelBranchEmbedding _ C) same),
    fun ne same => ne (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)⟩ Iff.rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- At a deleted PRIVATE root, every vertex outside its actual P branch
is in the original pole SCC. These paths use the genuine accepted OTHER
children on their full independent stocks, and avoid that actual root. -/
theorem election_parallel_ENTIRE_private_ROOT_ALL_other_BRANCH_vertices_IN_original_POLE_SCC {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted : PartitionBlock data.partition C)
    (children : ∀ D,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D))
    (vertex : Sum (Fin 2) U)
    (outside : ¬∃ localVertex : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C localVertex=vertex) :
    DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) (Sum.inl 0) vertex := by
  cases vertex with
  | inl pole => exact False.elim (outside ⟨Sum.inl pole,rfl⟩)
  | inr value =>
    let D := Quotient.mk data.partition value
    have different : D≠C := fun same => outside ⟨Sum.inr ⟨value,same⟩,rfl⟩
    let localVertex : PartitionBlock data.partition D := ⟨value,rfl⟩
    have safe (w : Sum (Fin 2) (PartitionBlock data.partition D)) :
        electionPhysicalParallelBranchEmbedding _ D w≠Sum.inr deleted.val := by
      cases w with
      | inl _ => exact fun same => by cases same
      | inr w =>
        intro same
        exact different (w.property.symm.trans ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same)).trans deleted.property))
    have lift (a b : Sum (Fin 2) (PartitionBlock data.partition D))
        (path : Reach (electionPhysicalParallelAugmentedChild data D) a b) :
        Reach (deleteVertex
          (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
          (Sum.inr deleted.val)) (electionPhysicalParallelBranchEmbedding _ D a) (electionPhysicalParallelBranchEmbedding _ D b) :=
      reach_map (electionPhysicalParallelBranchEmbedding _ D)
        (fun a b edge => ⟨safe a,safe b,(election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data D a b).mp edge⟩) path
    exact ⟨safe (Sum.inr localVertex),lift (Sum.inl 0) (Sum.inr localVertex) ((children D).1.2.1 _ _),
      lift (Sum.inr localVertex) (Sum.inl 0) ((children D).1.2.1 _ _)⟩

/-- EVERY actual entry into EVERY root-deleted original SCC localizes
to the deleted private root's SAME P branch. Other physical branches
are the common pole SCC; no child-entry or parent-SEM oracle is supplied. -/
theorem election_parallel_ENTIRE_private_ROOT_ALL_original_SCC_ENTRY_edges_localize {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted : PartitionBlock data.partition C)
    (children : ∀ D,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D))
    (anchor u v : Sum (Fin 2) U)
    (outside : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) anchor u)
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) anchor v)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v) :
    ∃ a b : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C a=u ∧ electionPhysicalParallelBranchEmbedding _ C b=v := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
  let core := DeletedSCC parent (Sum.inr deleted.val) (Sum.inl 0)
  have poles (pole : Fin 2) : core (Sum.inl pole) := by
    have safe : ∀ p : Fin 2,(Sum.inl p : Sum (Fin 2) U)≠Sum.inr deleted.val := fun _ same => by cases same
    have paths (a b : Fin 2) : Reach (deleteVertex parent (Sum.inr deleted.val)) (Sum.inl a) (Sum.inl b) := by
      by_cases same : a=b
      · subst b;exact .refl
      · apply reach_edge
        refine ⟨safe a,safe b,?_⟩
        rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl <;>
          rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
        · exact False.elim (same rfl)
        · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
        · exact False.elim (same rfl)
    exact ⟨safe pole,paths 0 pole,paths pole 0⟩
  have other (w : Sum (Fin 2) U) (notLocal : ¬∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C a=w) : core w :=
    election_parallel_ENTIRE_private_ROOT_ALL_other_BRANCH_vertices_IN_original_POLE_SCC data C deleted children w notLocal
  have patched : electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data) u v :=
    Eq.mpr (congrArg (fun E => E u v) (election_physical_child_ENTIRE_augment_data_graph data)) edge
  by_cases vCore : core v
  · have uNotCore : ¬core u := fun member => outside ⟨member.1,sameSCC_trans inside.2
        (sameSCC_trans (sameSCC_symm vCore.2) member.2)⟩
    have localU : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C a=u := by
      apply Classical.byContradiction
      intro absent
      exact uNotCore (other u absent)
    obtain ⟨a,ha⟩ := localU
    have notFirst : a≠Sum.inl 0 := fun same => uNotCore (ha ▸ (same ▸ poles 0))
    have notSecond : a≠Sum.inl 1 := fun same => uNotCore (ha ▸ (same ▸ poles 1))
    have incoming := election_factor_ENTIRE_actual_parallel_OUTGOING_incidence (electionPhysicalParallelAugmentData data) C a v
      (ha ▸ patched)
    rcases incoming with same | same | ⟨b,hb,_⟩
    · exact False.elim (notFirst same)
    · exact False.elim (notSecond same)
    · exact ⟨a,b,ha,hb⟩
  · have localV : ∃ b : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C b=v := by
      apply Classical.byContradiction
      intro absent
      exact vCore (other v absent)
    obtain ⟨b,hb⟩ := localV
    have notFirst : b≠Sum.inl 0 := fun same => vCore (hb ▸ (same ▸ poles 0))
    have notSecond : b≠Sum.inl 1 := fun same => vCore (hb ▸ (same ▸ poles 1))
    have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C u b
      (hb ▸ patched)
    rcases incoming with same | same | ⟨a,ha,_⟩
    · exact False.elim (notFirst same)
    · exact False.elim (notSecond same)
    · exact ⟨a,b,ha,hb⟩

/-- Complete original SEM entry equality after EVERY PRIVATE deletion of
the assembled P graph, DERIVED from actual accepted branch graphs. Every
original parent SCC, exterior source and physical entry arc is quantified. -/
theorem election_parallel_ENTIRE_WHOLE_parent_original_SEM_at_EVERY_PRIVATE_root {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D))
    (deleted : U) (anchor : Sum (Fin 2) U)
    (_notRoot : anchor≠Sum.inr deleted) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true p q) : v=q := by
  let C := Quotient.mk data.partition deleted
  let localDeleted : PartitionBlock data.partition C := ⟨deleted,rfl⟩
  obtain ⟨a,b,ha,hb⟩ := election_parallel_ENTIRE_private_ROOT_ALL_original_SCC_ENTRY_edges_localize data C localDeleted children anchor u v outsideU insideV firstEdge
  obtain ⟨c,d,hc,hd⟩ := election_parallel_ENTIRE_private_ROOT_ALL_original_SCC_ENTRY_edges_localize data C localDeleted children anchor p q outsideP insideQ secondEdge
  have reanchor (w : Sum (Fin 2) U) :
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) (Sum.inr deleted) v w ↔
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) (Sum.inr deleted) anchor w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b b := by
    apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b b).mp
    rw [hb]
    exact (reanchor v).mpr insideV
  have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b a := by
    intro member
    have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b a).mpr member
    rw [hb,ha] at parent
    exact outsideU ((reanchor u).mp parent)
  have outC : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b c := by
    intro member
    have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b c).mpr member
    rw [hb,hc] at parent
    exact outsideP ((reanchor p).mp parent)
  have inD : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b d := by
    apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b d).mp
    rw [hb,hd]
    exact (reanchor q).mpr insideQ
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
  have sem := all_root_hu_implies_sem listing.elements listing.complete (children C).1.2.1
    (fun root => collapse_hu ((children C).1.2.2.2 root))
  have localSame := sem (Sum.inr localDeleted) b inB.1 a b c d outA inB outC inD
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha,hb];exact firstEdge))
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C c d).mpr (by rw [hc,hd];exact secondEdge))
  exact hb.symm.trans ((congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame).trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- General endpoint version of the actual directed deleted-path
projection; the fallback is a surviving physical pole. -/
theorem election_parallel_ENTIRE_ALL_deleted_ROOTS_ALL_endpoint_DIRECTED_projection {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (fallback : Fin 2)
    (safe : Sum.inl fallback≠deleted) (a b : Sum (Fin 2) U)
    (path : Reach (deleteVertex
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (electionPhysicalParallelBranchEmbedding _ C deleted)) a b) :
    Reach (deleteVertex (electionPhysicalParallelAugmentedChild data C) deleted)
      (electionPhysicalParallelChildRetraction data C fallback a) (electionPhysicalParallelChildRetraction data C fallback b) := by
  exact reach_map_skipping (F:=deleteVertex (electionPhysicalParallelAugmentedChild data C) deleted)
    (electionPhysicalParallelChildRetraction data C fallback)
    (fun x y edge => (election_parallel_ENTIRE_WHOLE_bidirected_parent_DIRECTED_retraction_STEP data C fallback x y edge.2.2).elim
      Or.inl (fun step => Or.inr ⟨election_physical_child_ENTIRE_retraction_avoids_deleted data C fallback deleted safe x edge.1,
        election_physical_child_ENTIRE_retraction_avoids_deleted data C fallback deleted safe y edge.2.1,step⟩)) path

/-- With a pole deleted, EVERY actual entry into the surviving-pole SCC
lands at that SAME surviving pole, by the actual child's original SEM. -/
theorem election_parallel_ENTIRE_deleted_POLE_core_SCC_ENTRIES_ARE_surviving_POLE {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D))
    (deleted survivor : Fin 2) (different : deleted≠survivor) (u v : Sum (Fin 2) U)
    (outside : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) (Sum.inl survivor) u)
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) (Sum.inl survivor) v)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v) :
    v=Sum.inl survivor := by
  cases v with
  | inl pole =>
    have ne : pole≠deleted := fun same => inside.1 (congrArg Sum.inl same)
    have same : pole=survivor := by
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases deleted with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases survivor with rfl | rfl <;> simp_all
    exact congrArg Sum.inl same
  | inr value =>
    let C := Quotient.mk data.partition value
    let b : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
    have patched := Eq.mpr (congrArg (fun E => E u (Sum.inr value)) (election_physical_child_ENTIRE_augment_data_graph data)) edge
    have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C u b patched
    rcases incoming with same | same | ⟨a,ha,_⟩
    · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ C) same
      change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 0 at impossible
      cases impossible
    · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ C) same
      change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 1 at impossible
      cases impossible
    · change electionPhysicalParallelBranchEmbedding data.partition C a=u at ha
      have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) (Sum.inl survivor) b :=
        (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp inside
      have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) (Sum.inl survivor) a := by
        intro member
        have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
        rw [ha] at parent
        exact outside parent
      let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
      have sem := all_root_hu_implies_sem listing.elements listing.complete (children C).1.2.1
        (fun root => collapse_hu ((children C).1.2.2.2 root))
      have different' : (Sum.inl survivor : Sum (Fin 2) (PartitionBlock data.partition C))≠Sum.inl deleted :=
        fun same => different (Sum.inl.inj same).symm
      have localSame := sem (Sum.inl deleted) (Sum.inl survivor) different' a b (Sum.inl deleted) (Sum.inl survivor)
        outA inB (fun member => member.1 rfl) ⟨different',sameSCC_refl _ _⟩
        ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha];exact edge))
        (election_parallel_ENTIRE_augmented_child_ALL_directed_POLE_edges data C deleted survivor different)
      exact congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame

/-- Complete SEM after EITHER actual pole deletion. The surviving pole
class is handled separately; every other SCC is recovered inside ONE
actual branch by the whole directed retraction, not a guessed grammar. -/
theorem election_parallel_ENTIRE_WHOLE_parent_original_SEM_at_EVERY_POLE_root {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D))
    (deleted survivor : Fin 2) (different : deleted≠survivor) (anchor : Sum (Fin 2) U)
    (_notRoot : anchor≠Sum.inl deleted) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true p q) : v=q := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
  let region := DeletedSCC parent (Sum.inl deleted) anchor
  have reanchor (w : Sum (Fin 2) U) : DeletedSCC parent (Sum.inl deleted) v w ↔ region w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  by_cases core : region (Sum.inl survivor)
  · have equalCore (w : Sum (Fin 2) U) : DeletedSCC parent (Sum.inl deleted) (Sum.inl survivor) w ↔ region w :=
      ⟨fun member => ⟨member.1,sameSCC_trans core.2 member.2⟩,
       fun member => ⟨member.1,sameSCC_trans (sameSCC_symm core.2) member.2⟩⟩
    exact (election_parallel_ENTIRE_deleted_POLE_core_SCC_ENTRIES_ARE_surviving_POLE vertices data children deleted survivor different u v
      (fun member => outsideU ((equalCore u).mp member)) ((equalCore v).mpr insideV) firstEdge).trans
      (election_parallel_ENTIRE_deleted_POLE_core_SCC_ENTRIES_ARE_surviving_POLE vertices data children deleted survivor different p q
        (fun member => outsideP ((equalCore p).mp member)) ((equalCore q).mpr insideQ) secondEdge).symm
  · have notPole (w : Sum (Fin 2) U) (member : region w) : ∃ value : U,Sum.inr value=w := by
      cases w with
      | inr value => exact ⟨value,rfl⟩
      | inl pole =>
        have ne : pole≠deleted := fun same => member.1 (congrArg Sum.inl same)
        have same : pole=survivor := by
          rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;>
            rcases election_mso_series_ENTIRE_two_pole_cases deleted with rfl | rfl <;>
            rcases election_mso_series_ENTIRE_two_pole_cases survivor with rfl | rfl <;> simp_all
        exact False.elim (core (same ▸ member))
    obtain ⟨value,hv⟩ := notPole v insideV
    let C := Quotient.mk data.partition value
    let b : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
    have hb : electionPhysicalParallelBranchEmbedding _ C b=v := hv
    have allLocal (w : Sum (Fin 2) U) (member : region w) :
        ∃ z : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C z=w := by
      apply Classical.byContradiction
      intro absent
      have collapsed : electionPhysicalParallelChildRetraction data C survivor w=Sum.inl survivor :=
        (election_physical_child_ENTIRE_retraction_fiber data C survivor w).elim id
          (fun retained => False.elim (absent ⟨_,retained⟩))
      have safe : (Sum.inl survivor : Sum (Fin 2) (PartitionBlock data.partition C))≠Sum.inl deleted :=
        fun same => different (Sum.inl.inj same).symm
      have between : SameSCC (deleteVertex parent (Sum.inl deleted)) v w := sameSCC_trans (sameSCC_symm insideV.2) member.2
      have fwd := election_parallel_ENTIRE_ALL_deleted_ROOTS_ALL_endpoint_DIRECTED_projection data C (Sum.inl deleted) survivor safe v w between.1
      have back := election_parallel_ENTIRE_ALL_deleted_ROOTS_ALL_endpoint_DIRECTED_projection data C (Sum.inl deleted) survivor safe w v between.2
      rw [←hb,election_physical_child_ENTIRE_retraction_fixes_embedding,collapsed] at fwd back
      have localMember : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b (Sum.inl survivor) := ⟨safe,fwd,back⟩
      have global := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr localMember
      rw [hb] at global
      exact core ((reanchor _).mp global)
    obtain ⟨d,hd⟩ := allLocal q insideQ
    have sourceLocal (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
        (hy : region (electionPhysicalParallelBranchEmbedding _ C y))
        (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) :
        ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C a=x := by
      have patched := Eq.mpr (congrArg (fun E => E x (electionPhysicalParallelBranchEmbedding _ C y))
        (election_physical_child_ENTIRE_augment_data_graph data)) edge
      rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C x y patched with same | same | ⟨a,ha,_⟩
      · obtain ⟨value,privateEq⟩ := notPole _ hy
        rw [same] at privateEq
        cases privateEq
      · obtain ⟨value,privateEq⟩ := notPole _ hy
        rw [same] at privateEq
        cases privateEq
      · exact ⟨a,ha⟩
    obtain ⟨a,ha⟩ := sourceLocal u b (hb ▸ insideV) (hb ▸ firstEdge)
    obtain ⟨c,hc⟩ := sourceLocal p d (hd ▸ insideQ) (hd ▸ secondEdge)
    have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b b := by
      apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp
      rw [hb];exact (reanchor v).mpr insideV
    have inD : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b d := by
      apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp
      rw [hb,hd];exact (reanchor q).mpr insideQ
    have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b a := by
      intro member
      have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
      rw [hb,ha] at parent;exact outsideU ((reanchor u).mp parent)
    have outC : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b c := by
      intro member
      have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
      rw [hb,hc] at parent;exact outsideP ((reanchor p).mp parent)
    let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
    have sem := all_root_hu_implies_sem listing.elements listing.complete (children C).1.2.1
      (fun root => collapse_hu ((children C).1.2.2.2 root))
    have localSame := sem (Sum.inl deleted) b inB.1 a b c d outA inB outC inD
      ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha,hb];exact firstEdge))
      ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C c d).mpr (by rw [hc,hd];exact secondEdge))
    exact hb.symm.trans ((congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame).trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The ENTIRE original bidirected P completion is proper EXACTLY when
EVERY actual physical branch's bidirected completion is proper. This
includes strongness, every deletion, EVERY root's T1/T2 reduction and both
physical poles. It is not an assumed P grammar or an output-count model. -/
theorem election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) ↔
    ∀ C,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data C) := by
  constructor
  · intro accepted C
    have patched : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data)) :=
      Eq.mpr (congrArg ElectionOriginalProperBlockCondition (election_physical_child_ENTIRE_augment_data_graph data)) accepted
    have flags : electionOriginalParallelFactorExteriorFlags (electionPhysicalParallelAugmentData data) C=(true,true) := by
      apply Prod.ext
      · change decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data))
          (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1))=true
        apply decide_eq_true
        exact reach_edge ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)⟩
      · change decide (electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data))
          (electionPhysicalParallelBranchEmbedding _ C) (Sum.inl 0) (Sum.inl 1) (Sum.inl 1) (Sum.inl 0))=true
        apply decide_eq_true
        exact reach_edge ⟨Or.inr (Or.inl rfl),Or.inl rfl,Or.inl (Or.inr ⟨rfl,rfl,rfl⟩)⟩
    have child := election_factor_ENTIRE_ALL_actual_parallel_children_ORIGINAL_exterior_completion_ACCEPTED
      vertices (electionPhysicalParallelAugmentData data) patched (Or.inl rfl) C
    unfold electionOriginalParallelFactorExteriorCompletion at child
    rw [flags] at child
    exact child
  · intro children
    let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
    have poles (a b : Fin 2) : Reach parent (Sum.inl a) (Sum.inl b) := by
      rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
      · exact .refl
      · exact reach_edge (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
      · exact reach_edge (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
      · exact .refl
    have routes (v : Sum (Fin 2) U) : Reach parent v (Sum.inl 0) ∧ Reach parent (Sum.inl 0) v := by
      cases v with
      | inl pole => exact ⟨poles pole 0,poles 0 pole⟩
      | inr value =>
        let C := Quotient.mk data.partition value
        let localVertex : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
        have lift (a b : Sum (Fin 2) (PartitionBlock data.partition C))
            (path : Reach (electionPhysicalParallelAugmentedChild data C) a b) :
            Reach parent (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) :=
          reach_map (electionPhysicalParallelBranchEmbedding _ C)
            (fun a b edge => (election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mp edge) path
        exact ⟨lift localVertex (Sum.inl 0) ((children C).1.2.1 _ _),lift (Sum.inl 0) localVertex ((children C).1.2.1 _ _)⟩
    have strong : Strong parent := fun a b => reach_trans (routes a).1 (routes b).2
    have sem : SingleEntryAfterDeletion parent := by
      intro root anchor different u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
      cases root with
      | inr deleted =>
        exact election_parallel_ENTIRE_WHOLE_parent_original_SEM_at_EVERY_PRIVATE_root vertices data children
          deleted anchor different u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
      | inl pole =>
        rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
        · exact election_parallel_ENTIRE_WHOLE_parent_original_SEM_at_EVERY_POLE_root vertices data children
            0 1 (by intro same;have values:=congrArg Fin.val same;omega) anchor different u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
        · exact election_parallel_ENTIRE_WHOLE_parent_original_SEM_at_EVERY_POLE_root vertices data children
            1 0 (by intro same;have values:=congrArg Fin.val same;omega) anchor different u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
    have loopless : Loopless parent :=
      Eq.mp (congrArg Loopless (election_physical_child_ENTIRE_augment_data_graph data))
        (election_physical_parallel_ENTIRE_assemble_loopless (electionPhysicalParallelAugmentData data))
    have robust : RobustSupport parent (fun _ => True) :=
      election_sp_parallel_domain_ENTIRE_parent_robust_from_children data (fun C => (children C).1.2.2.1)
    let listing := sumListing (finListing 2) vertices
    refine ⟨⟨loopless,strong,robust,?_⟩,Sum.inl 0,Sum.inl 1,?_⟩
    · intro root
      exact (finite_collapse_iff_hu listing.elements listing.complete (strong root)).mpr
        (sem_implies_all_root_hu listing.elements listing.complete strong sem root)
    · intro same
      have values:=congrArg Fin.val (Sum.inl.inj same)
      omega

/-- ALL actual complete native P-source folds, under ANY whole quotient
listing, have their original bidirected acceptance bit EXACTLY when all
actual branch native bits pass. The source uses the original independent
physical factors and pole flags; no compressed state table is assumed. -/
theorem election_parallel_ENTIRE_actual_NATIVE_P_SOURCE_ALL_class_WORDS_BIDIRECTED_IFF_ALL_CHILD_BITS {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) :
    electionOriginalExecutableClosureAccept true true
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements))=true ↔
    ∀ C,electionOriginalExecutableClosureAccept true true
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1))=true := by
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes,
    election_mso_native_poles_ENTIRE_ALL_original_closure_acceptance (sumListing (finListing 2) vertices)]
  apply (election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).trans
  constructor
  · intro children C
    exact (election_mso_native_poles_ENTIRE_ALL_original_closure_acceptance
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) _ _ _ true true).mpr (children C)
  · intro children C
    exact (election_mso_native_poles_ENTIRE_ALL_original_closure_acceptance
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) _ _ _ true true).mp (children C)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A real accepted parent and its exact two-attachment incidence laws
supply the full original child completion. The forward flag is forced by
a GENUINE exterior route; the backward flag is its actual exterior query.
Every root/support/reduction clause is derived, not an acceptance oracle. -/
theorem election_prefix_factor_ENTIRE_actual_exterior_FORWARD_DERIVES_original_CHILD_completion {A V : Type}
    (childVertices : FiniteListing A) (parentVertices : FiniteListing V)
    (child : A→A→Prop) (parent : V→V→Prop) (embed : A→V)
    (injective : ∀ a b,embed a=embed b→a=b) (first second : A) (distinct : first≠second)
    (loopless : Loopless child)
    (robust : RobustSupport (electionOriginalPoleClosure child first second true true) (fun _ => True))
    (edges : ∀ a b,child a b→parent (embed a) (embed b))
    (outgoing : ∀ w v,parent (embed w) v→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child w z)
    (incoming : ∀ v w,parent v (embed w)→w=first ∨ w=second ∨ ∃ z,embed z=v ∧ child z w)
    (forwardRoute : electionOriginalTwoBoundaryRoute parent embed first second first second)
    (accepted : ElectionOriginalProperBlockCondition parent) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure child first second true
      (decide (electionOriginalTwoBoundaryRoute parent embed first second second first))) := by
  let backward := decide (electionOriginalTwoBoundaryRoute parent embed first second second first)
  have strong : Strong (electionOriginalPoleClosure child first second true backward) :=
    election_factor_ENTIRE_original_STRONG_PROJECTS_TO_WHOLE_completed_child parent child embed injective first second outgoing incoming
      true backward (fun _ => rfl) (fun route => decide_eq_true route) accepted.1.2.1
  have toPole := election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole parent child embed injective first second outgoing accepted.1.2.1
  have closedLoopless : Loopless (electionOriginalPoleClosure child first second true backward) := by
    intro v edge
    rcases edge with old | added | added
    · exact loopless v old
    · exact distinct (added.2.1.symm.trans added.2.2)
    · exact distinct (added.2.2.symm.trans added.2.1)
  have closedRobust : RobustSupport (electionOriginalPoleClosure child first second true backward) (fun _ => True) := by
    unfold RobustSupport
    rw [election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT child first second true backward (Or.inl rfl)]
    exact robust
  refine ⟨⟨closedLoopless,strong,closedRobust,?_⟩,first,second,distinct⟩
  intro root
  apply (finite_collapse_iff_hu childVertices.elements childVertices.complete (strong root)).mpr
  exact election_factor_ENTIRE_WHOLE_original_parent_HU_TO_actual_closed_child_HU parentVertices parent child embed injective edges
    first second true backward (fun _ => forwardRoute) (fun yes => of_decide_eq_true yes) root (toPole root)
    (collapse_hu (accepted.1.2.2.2 (embed root)))

/-- An actual connected accepted completion with its real forward route,
when no original forward pole path exists, gives an ORIGINAL reverse path.
The bidirected case uses the proved full-graph one-way theorem. -/
theorem election_prefix_factor_ENTIRE_original_completed_CHILD_DERIVES_reverse_PATH {A : Type}
    (vertices : FiniteListing A) (child : A→A→Prop) (first second : A)
    (connected : Reach (UndirectedSupport child) first second)
    (noForward : ¬Reach child first second) (backward : Bool)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure child first second true backward)) :
    Reach child second first := by
  cases backward with
  | false => exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH child first second accepted.1.2.1
  | true =>
    rcases election_eleven_closure_ENTIRE_connected_original_BIDIRECTED_accept_IMPLIES_one_way_accept vertices child first second connected accepted with forward | reverse
    · exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH child first second forward.1.2.1
    · have strong : Strong (electionOriginalPoleClosure child second first true false) := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact reverse.1.2.1
      exact False.elim (noForward (election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH child second first strong))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual old branch edges embed in EVERY literal bare-prefix graph,
with all old physical populations/pins fixed and all closure flags allowed. -/
theorem election_prefix_factor_ENTIRE_ALL_actual_P_CHILD_edges_IN_every_PREFIX {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (mode : Fin 3) (forward backward : Bool)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C))
    (edge : electionPhysicalParallelLocalBranch data C a b) :
    electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0))
      none (some (Sum.inl 1)) forward backward
      (some (electionPhysicalParallelBranchEmbedding _ C a)) (some (electionPhysicalParallelBranchEmbedding _ C b)) :=
  Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1

/-- A prefix adds arcs ONLY at the two original poles. EVERY nonpole
outgoing/incoming arc of every actual old P child stays on that child. -/
theorem election_prefix_factor_ENTIRE_ALL_actual_P_CHILD_PREFIX_TWO_boundary_INCIDENCES {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (mode : Fin 3) (forward backward : Bool) :
    (∀ w v,electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0))
        none (some (Sum.inl 1)) forward backward (some (electionPhysicalParallelBranchEmbedding _ C w)) v→
      w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,some (electionPhysicalParallelBranchEmbedding _ C z)=v ∧ electionPhysicalParallelLocalBranch data C w z) ∧
    (∀ v w,electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0))
        none (some (Sum.inl 1)) forward backward v (some (electionPhysicalParallelBranchEmbedding _ C w))→
      w=Sum.inl 0 ∨ w=Sum.inl 1 ∨ ∃ z,some (electionPhysicalParallelBranchEmbedding _ C z)=v ∧ electionPhysicalParallelLocalBranch data C z w) := by
  constructor
  · intro w v edge
    cases w with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr value =>
      rcases edge with old | added | added
      · cases v with
        | none => exact False.elim (by cases old.1)
        | some v =>
          rcases election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C (Sum.inr value) v old with same | same | ⟨z,hz,arc⟩
          · cases same
          · cases same
          · exact Or.inr (Or.inr ⟨z,congrArg some hz,arc⟩)
      · cases added.2.1
      · cases added.2.1
  · intro v w edge
    cases w with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr value =>
      rcases edge with old | added | added
      · cases v with
        | none => exact False.elim (by cases old.1)
        | some v =>
          rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence data C v (Sum.inr value) old with same | same | ⟨z,hz,arc⟩
          · cases same
          · cases same
          · exact Or.inr (Or.inr ⟨z,congrArg some hz,arc⟩)
      · cases added.2.2
      · cases added.2.2

/-- The fresh vertex gives a real forward exterior route for EVERY old
P child for modes1/2 and the actual forward closure. -/
theorem election_prefix_factor_ENTIRE_actual_OPPOSITE_FORWARD_exterior_ROUTE {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (mode : Fin 3) (pointsBackward : mode.val=1 ∨ mode.val=2) (backward : Bool) :
    electionOriginalTwoBoundaryRoute
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) true backward)
      (fun w => some (electionPhysicalParallelBranchEmbedding _ C w)) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1) := by
  have fresh : electionOriginalTwoBoundaryExterior
      (fun w => some (electionPhysicalParallelBranchEmbedding _ C w)) (Sum.inl 0) (Sum.inl 1) none :=
    Or.inr (Or.inr (by rintro ⟨w,same⟩;cases same))
  exact reach_trans (reach_edge ⟨Or.inl rfl,fresh,Or.inl ⟨rfl,pointsBackward⟩⟩)
    (reach_edge ⟨fresh,Or.inr (Or.inl rfl),Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩)

/-- The mirror has the GENUINE reverse exterior route through fresh,
for modes0/2 and the actual backward closure, without edge reversal. -/
theorem election_prefix_factor_ENTIRE_actual_MIRROR_BACKWARD_exterior_ROUTE {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (mode : Fin 3) (pointsForward : mode.val=0 ∨ mode.val=2) (forward : Bool) :
    electionOriginalTwoBoundaryRoute
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward true)
      (fun w => some (electionPhysicalParallelBranchEmbedding _ C w)) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) := by
  have fresh : electionOriginalTwoBoundaryExterior
      (fun w => some (electionPhysicalParallelBranchEmbedding _ C w)) (Sum.inl 1) (Sum.inl 0) none :=
    Or.inr (Or.inr (by rintro ⟨w,same⟩;cases same))
  exact reach_trans (reach_edge ⟨Or.inl rfl,fresh,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩)
    (reach_edge ⟨fresh,Or.inr (Or.inl rfl),Or.inl ⟨rfl,pointsForward⟩⟩)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- For the actual multi-branch P graph, an accepted REAL prefix and an
exterior route in one original orientation force ALL old branches to pass
the bidirected test if the same raw pole path does not already exist.
Each return route is derived in one branch and then routed OUTSIDE every
other branch. Both orientations and ALL original populations are covered. -/
theorem election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_ALL_original_BIDIRECTED_CHILDREN {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (multiple : ∃ C D : Quotient data.partition,C≠D)
    (mode : Fin 3) (forward backward : Bool)
    (first second : Fin 2) (distinct : first≠second)
    (noForward : ¬Reach (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second))
    (routes : ∀ C : Quotient data.partition,electionOriginalTwoBoundaryRoute
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)
      (fun w => some (electionPhysicalParallelBranchEmbedding data.partition C w)) (Sum.inl first) (Sum.inl second) (Sum.inl first) (Sum.inl second))
    (accepted : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)) :
    ∀ C,ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data C) := by
  let parent := electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward
  have order : (first=0 ∧ second=1) ∨ (first=1 ∧ second=0) := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl <;> simp_all
  have covers (p : Fin 2) : p=first ∨ p=second := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases election_mso_series_ENTIRE_two_pole_cases p with rfl | rfl <;> simp
  have graphs (C : Quotient data.partition) :
      electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) true true=
        electionPhysicalParallelAugmentedChild data C := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      rfl
  have distinct' (C : Quotient data.partition) : (Sum.inl first : Sum (Fin 2) (PartitionBlock data.partition C))≠Sum.inl second :=
    fun same => distinct (Sum.inl.inj same)
  have injective (C : Quotient data.partition) (a b : Sum (Fin 2) (PartitionBlock data.partition C))
      (same : some (electionPhysicalParallelBranchEmbedding data.partition C a)=some (electionPhysicalParallelBranchEmbedding data.partition C b)) : a=b :=
    election_physical_parallel_ENTIRE_branch_embedding_injective _ C a b (Option.some.inj same)
  have incidences (C : Quotient data.partition) :
      (∀ w v,parent (some (electionPhysicalParallelBranchEmbedding data.partition C w)) v→
        w=Sum.inl first ∨ w=Sum.inl second ∨ ∃ z,some (electionPhysicalParallelBranchEmbedding data.partition C z)=v ∧ electionPhysicalParallelLocalBranch data C w z) ∧
      (∀ v w,parent v (some (electionPhysicalParallelBranchEmbedding data.partition C w))→
        w=Sum.inl first ∨ w=Sum.inl second ∨ ∃ z,some (electionPhysicalParallelBranchEmbedding data.partition C z)=v ∧ electionPhysicalParallelLocalBranch data C z w) := by
    have native := election_prefix_factor_ENTIRE_ALL_actual_P_CHILD_PREFIX_TWO_boundary_INCIDENCES data C mode forward backward
    constructor
    · intro w v edge
      rcases native.1 w v edge with same | same | retained
      · rcases covers 0 with pole | pole
        · exact Or.inl (same.trans (congrArg Sum.inl pole))
        · exact Or.inr (Or.inl (same.trans (congrArg Sum.inl pole)))
      · rcases covers 1 with pole | pole
        · exact Or.inl (same.trans (congrArg Sum.inl pole))
        · exact Or.inr (Or.inl (same.trans (congrArg Sum.inl pole)))
      · exact Or.inr (Or.inr retained)
    · intro v w edge
      rcases native.2 v w edge with same | same | retained
      · rcases covers 0 with pole | pole
        · exact Or.inl (same.trans (congrArg Sum.inl pole))
        · exact Or.inr (Or.inl (same.trans (congrArg Sum.inl pole)))
      · rcases covers 1 with pole | pole
        · exact Or.inl (same.trans (congrArg Sum.inl pole))
        · exact Or.inr (Or.inl (same.trans (congrArg Sum.inl pole)))
      · exact Or.inr (Or.inr retained)
  have completions (C : Quotient data.partition) :
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C)
        (Sum.inl first) (Sum.inl second) true (decide (electionOriginalTwoBoundaryRoute parent
          (fun w => some (electionPhysicalParallelBranchEmbedding data.partition C w)) (Sum.inl first) (Sum.inl second) (Sum.inl second) (Sum.inl first)))) := by
    apply election_prefix_factor_ENTIRE_actual_exterior_FORWARD_DERIVES_original_CHILD_completion
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) (optionVertexListing (sumListing (finListing 2) vertices))
      (electionPhysicalParallelLocalBranch data C) parent (fun w => some (electionPhysicalParallelBranchEmbedding data.partition C w))
      (injective C) (Sum.inl first) (Sum.inl second) (distinct' C) (election_physical_parallel_ENTIRE_local_loopless data C)
    · rw [graphs]
      exact (election_physical_child_ENTIRE_ALL_parallel_branches_domain data domain C).2.1
    · exact election_prefix_factor_ENTIRE_ALL_actual_P_CHILD_edges_IN_every_PREFIX data C mode forward backward
    · exact (incidences C).1
    · exact (incidences C).2
    · exact routes C
    · exact accepted
  have returns (C : Quotient data.partition) : Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl second) (Sum.inl first) := by
    apply election_prefix_factor_ENTIRE_original_completed_CHILD_DERIVES_reverse_PATH
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second)
      (election_physical_child_ENTIRE_domain_raw_connected data domain C _ _)
    · intro path
      exact noForward (reach_map (electionPhysicalParallelBranchEmbedding data.partition C)
        (fun a b edge => ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1) path)
    · exact completions C
  intro C
  obtain ⟨D,different⟩ : ∃ D : Quotient data.partition,D≠C := by
    obtain ⟨A,B,diff⟩ := multiple
    by_cases same : A=C
    · exact ⟨B,fun hit => diff (same.trans hit.symm)⟩
    · exact ⟨A,same⟩
  have exterior (w : Sum (Fin 2) (PartitionBlock data.partition D)) :
      electionOriginalTwoBoundaryExterior (fun z => some (electionPhysicalParallelBranchEmbedding data.partition C z))
        (Sum.inl first) (Sum.inl second) (some (electionPhysicalParallelBranchEmbedding data.partition D w)) := by
    cases w with
    | inl pole =>
      rcases covers pole with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr value =>
      apply Or.inr;apply Or.inr
      rintro ⟨z,same⟩
      have oldSame := Option.some.inj same
      cases z with
      | inl _ => cases oldSame
      | inr z => exact different (value.property.symm.trans
          ((congrArg (Quotient.mk data.partition) (Sum.inr.inj oldSame).symm).trans z.property))
  have reverseRoute : electionOriginalTwoBoundaryRoute parent
      (fun w => some (electionPhysicalParallelBranchEmbedding data.partition C w)) (Sum.inl first) (Sum.inl second) (Sum.inl second) (Sum.inl first) :=
    reach_map (fun w => some (electionPhysicalParallelBranchEmbedding data.partition D w))
      (fun a b edge => ⟨exterior a,exterior b,election_prefix_factor_ENTIRE_ALL_actual_P_CHILD_edges_IN_every_PREFIX data D mode forward backward a b edge⟩) (returns D)
  have completed := completions C
  rw [decide_eq_true reverseRoute,graphs] at completed
  exact completed

/-- The prefix-derived branch tests join the WHOLE original P graph
acceptance theorem. No final parent acceptance is supplied as a premise. -/
theorem election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_original_WHOLE_BIDIRECTED {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (multiple : ∃ C D : Quotient data.partition,C≠D)
    (mode : Fin 3) (forward backward : Bool)
    (first second : Fin 2) (distinct : first≠second)
    (noForward : ¬Reach (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second))
    (routes : ∀ C : Quotient data.partition,electionOriginalTwoBoundaryRoute
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)
      (fun w => some (electionPhysicalParallelBranchEmbedding data.partition C w)) (Sum.inl first) (Sum.inl second) (Sum.inl first) (Sum.inl second))
    (accepted : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix mode (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)) :
    ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) :=
  (election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).mpr
    (election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_ALL_original_BIDIRECTED_CHILDREN
      vertices data domain multiple mode forward backward first second distinct noForward routes accepted)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal A/B native tags exclude the actual original bidirected
proper-block predicate. This is a full graph statement at every order. -/
theorem election_prefix_factor_ENTIRE_actual_A_B_TAG_FORBIDS_original_BIDIRECTED {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=2 ∨
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=4) :
    ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true) := by
  have bits : ∀ a b c : Bool,(electionOriginalNetworkClosureTag (a,b,c)=2 ∨ electionOriginalNetworkClosureTag (a,b,c)=4)→c=false := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have zero := bits _ _ _ tag
  have physical := congrArg (fun bits : Bool×Bool×Bool => bits.2.2)
    (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1))
  have actual := physical.symm.trans zero
  intro accepted
  have yes := decide_eq_true accepted
  have impossible : (false : Bool)=true := actual.symm.trans yes
  cases impossible

/-- The forward completion of an actual bidirected prefix projects to
the old forward completion, skipping only genuine collapsed fresh edges. -/
theorem election_prefix_factor_ENTIRE_BIDIRECTED_prefix_FORWARD_STRONG_DERIVES_old_FORWARD_STRONG {V : Type}
    (network : V→V→Prop) (first second : V)
    (strong : Strong (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 network first) none (some second) true false)) :
    Strong (electionOriginalPoleClosure network first second true false) := by
  have project : ∀ x y,electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 network first) none (some second) true false x y→
      x.getD first=y.getD first ∨ electionOriginalPoleClosure network first second true false (x.getD first) (y.getD first) := by
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none =>
        rcases edge with old | added | impossible
        · exact False.elim old
        · cases added.2.2
        · cases impossible.1
      | some y =>
        rcases edge with old | added | impossible
        · exact Or.inl old.1.symm
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,Option.some.inj added.2.2⟩))
        · cases impossible.1
    | some x =>
      cases y with
      | none =>
        rcases edge with old | added | impossible
        · exact Or.inl old.1
        · cases added.2.1
        · cases impossible.1
      | some y =>
        rcases edge with old | added | impossible
        · exact Or.inr (Or.inl old)
        · cases added.2.1
        · cases impossible.1
  intro a b
  exact reach_map_skipping (fun v : Option V => v.getD first) project (strong (some a) (some b))

/-- ALL actual multi-branch A networks reject opposite-edge promotion
and EVERY nonempty bidirected-prefix completion. The old support domain,
all branch tests and the whole bidirected contradiction are DERIVED. -/
theorem election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_A_FORBIDS_promotion_AND_survival {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (multiple : ∃ C D : Quotient data.partition,C≠D)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2) :
    (¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) true true)) ∧
    (¬∃ forward backward : Bool,(forward=true ∨ backward=true) ∧ ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)) := by
  let network := electionPhysicalParallelAssemble data
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices network (by rw [tag];omega)
  have oldAccepted := election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD vertices network tag
  have oldReturn := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network (Sum.inl 0) (Sum.inl 1) oldAccepted.1.2.1
  have distinct : (Sum.inl 0 : Sum (Fin 2) U)≠Sum.inl 1 := by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega
  have notBidirected := election_prefix_factor_ENTIRE_actual_A_B_TAG_FORBIDS_original_BIDIRECTED vertices network (Or.inl tag)
  constructor
  · intro accepted
    have noForward : ¬Reach network (Sum.inl 0) (Sum.inl 1) := fun path =>
      election_prefix_ENTIRE_original_FORWARD_path_FORBIDS_OPPOSITE_promotion network _ _ distinct path accepted
    rw [←election_prefix_ENTIRE_actual_BACKWARD_bare_prefix_IS_opposite_prefix] at accepted
    exact notBidirected (election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_original_WHOLE_BIDIRECTED
      vertices data domain multiple 1 true true 0 1 (by intro same;have values:=congrArg Fin.val same;omega) noForward
      (fun C => election_prefix_factor_ENTIRE_actual_OPPOSITE_FORWARD_exterior_ROUTE data C 1 (Or.inl rfl) true) accepted)
  · rintro ⟨forward,backward,nonempty,accepted⟩
    rcases nonempty with rfl | rfl
    · have noForward : ¬Reach network (Sum.inl 0) (Sum.inl 1) := fun path =>
        election_prefix_ENTIRE_original_MUTUAL_POLES_FORBID_WHOLE_bidirected_SURVIVAL (sumListing (finListing 2) vertices) network _ _ distinct
          ⟨path,oldReturn⟩ ⟨true,backward,Or.inl rfl,accepted⟩
      exact notBidirected (election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_original_WHOLE_BIDIRECTED
        vertices data domain multiple 2 true backward 0 1 (by intro same;have values:=congrArg Fin.val same;omega) noForward
        (fun C => election_prefix_factor_ENTIRE_actual_OPPOSITE_FORWARD_exterior_ROUTE data C 2 (Or.inr rfl) backward) accepted)
    · exact election_prefix_ENTIRE_original_RETURN_FORBIDS_actual_BIDIRECTED_prefix_BACKWARD network _ _ distinct oldReturn forward accepted

/-- The MIRROR multi-branch B case uses the real reverse exterior route,
not reversal invariance. Its remaining forward-prefix strongness branch
would make the old graph strong and is rejected by the original SCC test. -/
theorem election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_B_FORBIDS_promotion_AND_survival {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (multiple : ∃ C D : Quotient data.partition,C≠D)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4) :
    (¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) true true)) ∧
    (¬∃ forward backward : Bool,(forward=true ∨ backward=true) ∧ ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 (electionPhysicalParallelAssemble data) (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)) := by
  let network := electionPhysicalParallelAssemble data
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices network (by rw [tag];omega)
  have oldAccepted := election_prefix_ENTIRE_actual_B_native_TAG_DERIVES_original_BACKWARD vertices network tag
  have swappedStrong : Strong (electionOriginalPoleClosure network (Sum.inl 1) (Sum.inl 0) true false) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact oldAccepted.1.2.1
  have oldReturn := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network (Sum.inl 1) (Sum.inl 0) swappedStrong
  have distinct : (Sum.inl 0 : Sum (Fin 2) U)≠Sum.inl 1 := by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega
  have notBidirected := election_prefix_factor_ENTIRE_actual_A_B_TAG_FORBIDS_original_BIDIRECTED vertices network (Or.inr tag)
  constructor
  · intro accepted
    have noForward : ¬Reach network (Sum.inl 1) (Sum.inl 0) := fun path =>
      election_prefix_ENTIRE_mutual_POLES_FORBID_actual_FRESH_FORWARD_completion (sumListing (finListing 2) vertices) network _ _ distinct
        ⟨oldReturn,path⟩ 0 (Or.inl rfl) true accepted
    exact notBidirected (election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_original_WHOLE_BIDIRECTED
      vertices data domain multiple 0 true true 1 0 (by intro same;have values:=congrArg Fin.val same;omega) noForward
      (fun C => election_prefix_factor_ENTIRE_actual_MIRROR_BACKWARD_exterior_ROUTE data C 0 (Or.inl rfl) true) accepted)
  · rintro ⟨forward,backward,nonempty,accepted⟩
    have withBackward (forward : Bool) (accepted : ElectionOriginalProperBlockCondition
        (electionOriginalPoleClosure (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward true)) : False := by
      have noForward : ¬Reach network (Sum.inl 1) (Sum.inl 0) := fun path =>
        election_prefix_ENTIRE_original_MUTUAL_POLES_FORBID_WHOLE_bidirected_SURVIVAL (sumListing (finListing 2) vertices) network _ _ distinct
          ⟨oldReturn,path⟩ ⟨forward,true,Or.inr rfl,accepted⟩
      exact notBidirected (election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_PREFIX_DERIVES_original_WHOLE_BIDIRECTED
        vertices data domain multiple 2 forward true 1 0 (by intro same;have values:=congrArg Fin.val same;omega) noForward
        (fun C => election_prefix_factor_ENTIRE_actual_MIRROR_BACKWARD_exterior_ROUTE data C 2 (Or.inr rfl) forward) accepted)
    cases backward with
    | true => exact withBackward forward accepted
    | false =>
      have yes : forward=true := nonempty.resolve_right Bool.false_ne_true
      subst forward
      have forwardStrong := election_prefix_factor_ENTIRE_BIDIRECTED_prefix_FORWARD_STRONG_DERIVES_old_FORWARD_STRONG network _ _ accepted.1.2.1
      have rawStrong := (election_eleven_union_ENTIRE_BOTH_one_way_STRONG_IFF_original_STRONG network (Sum.inl 0) (Sum.inl 1)).mp ⟨forwardStrong,oldAccepted.1.2.1⟩
      exact election_prefix_ENTIRE_original_MUTUAL_POLES_FORBID_WHOLE_bidirected_SURVIVAL (sumListing (finListing 2) vertices) network _ _ distinct
        ⟨rawStrong _ _,rawStrong _ _⟩ ⟨true,false,Or.inl rfl,accepted⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A literal reverse arc already present in the ORIGINAL graph makes
the extra reverse closure redundant; no graph domain is changed. -/
theorem election_prefix_factor_ENTIRE_original_EXISTING_reverse_ARC_makes_BIDIRECTED_EQ_FORWARD {V : Type}
    (network : V→V→Prop) (first second : V) (reference : network second first) :
    electionOriginalPoleClosure network first second true true=electionOriginalPoleClosure network first second true false := by
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with old | added | added
    · exact Or.inl old
    · exact Or.inr (Or.inl added)
    · apply Or.inl
      rw [added.2.1,added.2.2]
      exact reference
  · intro edge
    rcases edge with old | added | impossible
    · exact Or.inl old
    · exact Or.inr (Or.inl added)
    · cases impossible.1

/-- A genuine A output CANNOT have an actual backward P reference;
otherwise its original forward completion already IS bidirected. -/
theorem election_prefix_factor_ENTIRE_actual_P_A_FORBIDS_backward_reference {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2) :
    data.backward≠true := by
  intro reference
  have actual : electionPhysicalParallelAssemble data (Sum.inl 1) (Sum.inl 0) := Or.inl (Or.inr ⟨rfl,rfl,reference⟩)
  have proper := election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD vertices (electionPhysicalParallelAssemble data) tag
  have completed : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) := by
    rw [election_prefix_factor_ENTIRE_original_EXISTING_reverse_ARC_makes_BIDIRECTED_EQ_FORWARD _ _ _ actual]
    exact proper
  exact election_prefix_factor_ENTIRE_actual_A_B_TAG_FORBIDS_original_BIDIRECTED vertices _ (Or.inl tag) completed

/-- The actual mirror B output CANNOT have a forward P reference.
Only pole exchange is used, retaining all original directed arcs. -/
theorem election_prefix_factor_ENTIRE_actual_P_B_FORBIDS_forward_reference {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4) :
    data.forward≠true := by
  intro reference
  have actual : electionPhysicalParallelAssemble data (Sum.inl 0) (Sum.inl 1) := Or.inl (Or.inl ⟨rfl,rfl,reference⟩)
  have proper := election_prefix_ENTIRE_actual_B_native_TAG_DERIVES_original_BACKWARD vertices (electionPhysicalParallelAssemble data) tag
  have completed : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 1) (Sum.inl 0) true true) := by
    rw [election_prefix_factor_ENTIRE_original_EXISTING_reverse_ARC_makes_BIDIRECTED_EQ_FORWARD _ _ _ actual,
      election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact proper
  rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at completed
  exact election_prefix_factor_ENTIRE_actual_A_B_TAG_FORBIDS_original_BIDIRECTED vertices _ (Or.inr tag) completed

/-- The ENTIRE original P stock has exactly the stated one-way residual
refinements: A and B P outputs NEVER promote or survive a bidirected
prefix. Actual references and unflagged multiple physical branches cover
ALL P cases. No accepted-factor, prefix-test or eleven-state oracle is
supplied; genuine graph/domain/root/branch and native interfaces are joined. -/
theorem election_prefix_factor_ENTIRE_ALL_original_P_ONE_WAY_native_PROMOTION_SURVIVAL_FALSE {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (shape : ElectionSPIndependentParallelFactorShape data) :
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2→
      electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1))=false ∧
      electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1))=false) ∧
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4→
      electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1))=false ∧
      electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1))=false) := by
  constructor
  · intro tag
    rcases shape with (reference | impossible) | multiple
    · have routes := election_prefix_ENTIRE_original_A_FORWARD_reference_DERIVES_mutual_POLES vertices (electionPhysicalParallelAssemble data) tag
        (Or.inl (Or.inl ⟨rfl,rfl,reference⟩))
      have flags := election_prefix_ENTIRE_actual_MUTUAL_POLES_BOTH_promotions_AND_survival_FALSE vertices _ routes
      exact ⟨flags.1,flags.2.2⟩
    · exact False.elim (election_prefix_factor_ENTIRE_actual_P_A_FORBIDS_backward_reference vertices data tag impossible)
    · have rejected := election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_A_FORBIDS_promotion_AND_survival vertices data multiple tag
      constructor
      · cases yes : electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)) with
        | false => rfl
        | true => exact False.elim (rejected.1 ((election_prefix_ENTIRE_native_PROMOTION_IFF_original_WHOLE_graph vertices _).mp yes))
      · cases yes : electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)) with
        | false => rfl
        | true => exact False.elim (rejected.2 ((election_prefix_ENTIRE_native_BIDIRECTED_SURVIVAL_IFF_original_WHOLE_graph vertices _).mp yes))
  · intro tag
    rcases shape with (impossible | reference) | multiple
    · exact False.elim (election_prefix_factor_ENTIRE_actual_P_B_FORBIDS_forward_reference vertices data tag impossible)
    · have routes := election_prefix_ENTIRE_original_B_BACKWARD_reference_DERIVES_mutual_POLES vertices (electionPhysicalParallelAssemble data) tag
        (Or.inl (Or.inr ⟨rfl,rfl,reference⟩))
      have flags := election_prefix_ENTIRE_actual_MUTUAL_POLES_BOTH_promotions_AND_survival_FALSE vertices _ routes
      exact ⟨flags.2.1,flags.2.2⟩
    · have rejected := election_prefix_factor_ENTIRE_actual_MULTI_BRANCH_B_FORBIDS_promotion_AND_survival vertices data multiple tag
      constructor
      · cases yes : electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)) with
        | false => rfl
        | true => exact False.elim (rejected.1 ((election_prefix_ENTIRE_native_MIRROR_PROMOTION_IFF_original_WHOLE_graph vertices _).mp yes))
      · cases yes : electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)) with
        | false => rfl
        | true => exact False.elim (rejected.2 ((election_prefix_ENTIRE_native_BIDIRECTED_SURVIVAL_IFF_original_WHOLE_graph vertices _).mp yes))

/-- SAME whole literal full native P-source fold, ANY complete quotient
word, original pole flags and independent actual branch states: both
one-way residual P tests are DERIVED zero. This is a source query theorem,
not a supplied eleven-state constructor-congruence assumption. -/
theorem election_prefix_factor_ENTIRE_actual_WHOLE_NATIVE_P_SOURCE_ANY_word_ALL_one_WAY_P_refinements {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) (shape : ElectionSPIndependentParallelFactorShape data) :
    let state := electionOriginalExecutablePoleClosureMap data.forward data.backward
      (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
        (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2→
      electionOriginalOneWayPrefixPromotion state=false ∧ electionOriginalBidirectedPrefixSurvival state=false) ∧
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=4→
      electionOriginalMirrorOneWayPrefixPromotion state=false ∧ electionOriginalBidirectedPrefixSurvival state=false) := by
  dsimp only
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  exact election_prefix_factor_ENTIRE_ALL_original_P_ONE_WAY_native_PROMOTION_SURVIVAL_FALSE vertices data shape

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every genuine original terminal-irreducible A/B graph derives its
physical P shape through BOTH original graph/data inverses, then receives
the exact zero refinements on its SAME complete canonical SOURCE getter.
Its support domain is derived from the native tag; no P grammar, child
acceptance, source model or independent prefix oracle is assumed. -/
theorem election_prefix_factor_ENTIRE_original_TERMINAL_IRREDUCIBLE_GRAPH_SOURCE_exact_P_refinements {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (raw : Strong (UndirectedSupport network))
    (irreducible : ∀ joint,¬ElectionPhysicalTerminalSeparator network joint)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=2 ∨
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=4) :
    let nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0 := by
      rcases tag with h | h <;> rw [h] <;> omega
    let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices network nonzero
    let graph : {E : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain E} := ⟨network,domain⟩
    let state := electionSPCanonicalSourceNativeEvaluate vertices graph
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2→electionOriginalOneWayPrefixPromotion state=false) ∧
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=4→electionOriginalMirrorOneWayPrefixPromotion state=false) ∧
    electionOriginalBidirectedPrefixSurvival state=false := by
  dsimp only
  rw [election_sp_native_ENTIRE_actual_canonical_source_getter]
  have nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0 := by
    rcases tag with h | h <;> rw [h] <;> omega
  let domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices network nonzero
  let factor : ElectionSPTerminalIrreducibleFactor U := ⟨network,domain,raw,irreducible⟩
  let labels := electionSPIndependentParallelFactorLabels vertices
  let data := labels.forward factor
  have evaluated := congrArg Subtype.val (labels.left_inverse factor)
  change electionPhysicalParallelAssemble data.val=network at evaluated
  have flags := election_prefix_factor_ENTIRE_ALL_original_P_ONE_WAY_native_PROMOTION_SURVIVAL_FALSE vertices data.val data.property.2
  rw [evaluated] at flags
  refine ⟨fun h => (flags.1 h).1,fun h => (flags.2 h).1,?_⟩
  rcases tag with h | h
  · exact (flags.1 h).2
  · exact (flags.2 h).2

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The manuscript's ELEVEN original residual names, in supplied order.
This alphabet alone does not assert constructor congruence. -/
inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e

def electionOriginalElevenResidualListing : FiniteListing ElectionOriginalElevenResidual where
  elements := [.rap,.ras0,.ras1,.ra1,.rbp,.rbs0,.rbs1,.rb1,.c,.d,.e]
  nodup := by simp
  complete residual := by cases residual <;> simp

/-- Literal heterogeneous Python tuple keys: none is the TWO-field
form; some stores the actual constructor string and final FOURTH field. -/
def electionOriginalElevenResidualLiteralKey : ElectionOriginalElevenResidual→Nat×Nat×Option (String×Nat)
  | .rap => (2,0,some ("P",0))
  | .ras0 => (2,0,some ("S",0))
  | .ras1 => (2,0,some ("S",1))
  | .ra1 => (2,1,none)
  | .rbp => (4,0,some ("P",0))
  | .rbs0 => (4,0,some ("S",0))
  | .rbs1 => (4,0,some ("S",1))
  | .rb1 => (4,1,none)
  | .c => (10,0,none)
  | .d => (12,0,none)
  | .e => (14,0,none)

theorem election_eleven_residual_ENTIRE_alphabet_LITERAL_source_KEY_word :
    (electionOriginalElevenResidualListing.elements.map electionOriginalElevenResidualLiteralKey)=
      [(2,0,some ("P",0)),(2,0,some ("S",0)),(2,0,some ("S",1)),(2,1,none),
       (4,0,some ("P",0)),(4,0,some ("S",0)),(4,0,some ("S",1)),(4,1,none),
       (10,0,none),(12,0,none),(14,0,none)] := rfl

/-- Independent exact residual predicates on the actual query values.
Promotion is retained before P/S refinement as in the manuscript. -/
def ElectionOriginalElevenResidualQueriesMatch (tag : Nat) (series promoteA promoteB survival : Bool) :
    ElectionOriginalElevenResidual→Prop
  | .rap => tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false
  | .ras0 => tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false
  | .ras1 => tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true
  | .ra1 => tag=2 ∧ promoteA=true
  | .rbp => tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false
  | .rbs0 => tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false
  | .rbs1 => tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true
  | .rb1 => tag=4 ∧ promoteB=true
  | .c => tag=10
  | .d => tag=12
  | .e => tag=14

/-- Query encoder rejects inconsistent unpromoted P/survival data.
It does not silently replace the required P survival-zero theorem. -/
def electionOriginalElevenResidualFromQueries (tag : Nat) (series promoteA promoteB survival : Bool) :
    Option ElectionOriginalElevenResidual :=
  if tag=2 then
    if promoteA then some .ra1 else if series then (if survival then some .ras1 else some .ras0)
      else if survival then none else some .rap
  else if tag=4 then
    if promoteB then some .rb1 else if series then (if survival then some .rbs1 else some .rbs0)
      else if survival then none else some .rbp
  else if tag=10 then some .c else if tag=12 then some .d else if tag=14 then some .e else none

/-- The encoded result is EXACTLY its independently specified original
residual query predicate; this is finite Boolean algebra, not a graph scan. -/
theorem election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE
    (tag : Nat) (series promoteA promoteB survival : Bool) (residual : ElectionOriginalElevenResidual) :
    electionOriginalElevenResidualFromQueries tag series promoteA promoteB survival=some residual ↔
      ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival residual := by
  by_cases a : tag=2
  · subst tag
    cases residual <;> cases series <;> cases promoteA <;> cases promoteB <;> cases survival <;>
      simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch]
  · by_cases b : tag=4
    · subst tag
      cases residual <;> cases series <;> cases promoteA <;> cases promoteB <;> cases survival <;>
        simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch]
    · by_cases c : tag=10
      · subst tag
        cases residual <;> simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch]
      · by_cases d : tag=12
        · subst tag
          cases residual <;> simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch]
        · by_cases e : tag=14
          · subst tag
            cases residual <;> simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch]
          · cases residual <;> simp [electionOriginalElevenResidualFromQueries,ElectionOriginalElevenResidualQueriesMatch,a,b,c,d,e]

/-- Every two independently matched residuals agree; the classifier
therefore creates no extra object or choice in the original graph stock. -/
theorem election_eleven_residual_ENTIRE_independent_query_PREDICATE_UNIQUE
    (tag : Nat) (series promoteA promoteB survival : Bool) (first second : ElectionOriginalElevenResidual)
    (left : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival first)
    (right : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival second) : first=second := by
  exact Option.some.inj (((election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE tag series promoteA promoteB survival first).mpr left).symm.trans
    ((election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE tag series promoteA promoteB survival second).mpr right))

/-- The proved FIVE-tag and exact P-zero facts suffice for exhaustive
ELEVEN classification; they will be DERIVED from every actual graph below. -/
theorem election_eleven_residual_ENTIRE_FIVE_tags_AND_derived_P_ZEROS_HAVE_exact_class
    (tag : Nat) (series promoteA promoteB survival : Bool)
    (five : tag∈[2,4,10,12,14])
    (aP : tag=2→series=false→promoteA=false ∧ survival=false)
    (bP : tag=4→series=false→promoteB=false ∧ survival=false) :
    ∃ residual : ElectionOriginalElevenResidual,
      ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival residual := by
  rcases List.mem_cons.mp five with rfl | five
  · cases pa : promoteA with
    | true => exact ⟨.ra1,rfl,rfl⟩
    | false =>
      cases top : series with
      | false => exact ⟨.rap,rfl,rfl,rfl,(aP rfl top).2⟩
      | true =>
        cases survived : survival with
        | false => exact ⟨.ras0,rfl,rfl,rfl,rfl⟩
        | true => exact ⟨.ras1,rfl,rfl,rfl,rfl⟩
  · rcases List.mem_cons.mp five with rfl | five
    · cases pb : promoteB with
      | true => exact ⟨.rb1,rfl,rfl⟩
      | false =>
        cases top : series with
        | false => exact ⟨.rbp,rfl,rfl,rfl,(bP rfl top).2⟩
        | true =>
          cases survived : survival with
          | false => exact ⟨.rbs0,rfl,rfl,rfl,rfl⟩
          | true => exact ⟨.rbs1,rfl,rfl,rfl,rfl⟩
    · rcases List.mem_cons.mp five with rfl | five
      · exact ⟨.c,rfl⟩
      · rcases List.mem_cons.mp five with rfl | five
        · exact ⟨.d,rfl⟩
        · have same : tag=14 := by simpa using five
          exact ⟨.e,same⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalElevenGraphSeriesBit {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) : Bool :=
  decide (∃ joint,ElectionPhysicalTerminalSeparator network joint)

/-- The actual full native state is queried with its actual P/S bit.
No state table or closure/count model is supplied to this encoder. -/
noncomputable def electionOriginalElevenNativeClassify (state : ElectionOriginalBlockFiniteState) (series : Bool) :
    Option ElectionOriginalElevenResidual :=
  electionOriginalElevenResidualFromQueries (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
    series (electionOriginalOneWayPrefixPromotion state) (electionOriginalMirrorOneWayPrefixPromotion state)
    (electionOriginalBidirectedPrefixSurvival state)

/-- Independent ORIGINAL graph predicates for all ELEVEN classes: the
three actual pole-completion tests, actual separator, actual opposite and
mirror physical prefixes, and actual bidirected survival on full stocks. -/
noncomputable def ElectionOriginalElevenGraphResidual {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (residual : ElectionOriginalElevenResidual) : Prop :=
  ElectionOriginalElevenResidualQueriesMatch
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalElevenGraphSeriesBit network)
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward))) residual

/-- ALL native query fields are their genuine graph predicates. The
ELEVEN output is therefore equivalent to independent graph membership,
including rejection of inconsistent P queries, for ALL old graphs/orders. -/
theorem election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (residual : ElectionOriginalElevenResidual) :
    electionOriginalElevenNativeClassify (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))
      (electionOriginalElevenGraphSeriesBit network)=some residual ↔ ElectionOriginalElevenGraphResidual network residual := by
  have decision (query : Bool) (P : Prop) (law : query=true↔P) : query=decide P := by
    cases query with
    | false => exact (decide_eq_false (fun proper => Bool.false_ne_true (law.mpr proper))).symm
    | true => exact (decide_eq_true (law.mp rfl)).symm
  have a := decision _ _ (election_prefix_ENTIRE_native_PROMOTION_IFF_original_WHOLE_graph vertices network)
  have b := decision _ _ (election_prefix_ENTIRE_native_MIRROR_PROMOTION_IFF_original_WHOLE_graph vertices network)
  have survived : electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=
      decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
        ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
          (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward)) := by
    have law := election_prefix_ENTIRE_native_BIDIRECTED_SURVIVAL_IFF_original_WHOLE_graph vertices network
    cases yes : electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)) with
    | false => exact (decide_eq_false (fun proper => Bool.false_ne_true (yes.symm.trans (law.mpr proper)))).symm
    | true => exact (decide_eq_true (law.mp yes)).symm
  unfold electionOriginalElevenNativeClassify ElectionOriginalElevenGraphResidual
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices),a,b,survived]
  exact election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE _ _ _ _ _ residual

/-- Independent original graph classes are disjoint at EVERY order;
this is derived from the exact native queries, not defined by the encoder. -/
theorem election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (first second : ElectionOriginalElevenResidual)
    (left : ElectionOriginalElevenGraphResidual network first)
    (right : ElectionOriginalElevenGraphResidual network second) : first=second := by
  exact Option.some.inj (((election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices network first).mpr left).symm.trans
    ((election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices network second).mpr right))

/-- The actual connected accepted original stock has EXACTLY ONE of the
ELEVEN original residual graph predicates. FIVE base tags and ALL P-zero
facts are derived from that graph; no residual classifier hypothesis,
accepted-factor grammar, prefix oracle or bounded-size premise is used. -/
theorem election_eleven_residual_ENTIRE_ALL_original_connected_ACCEPTED_GRAPHS_have_UNIQUE_class {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (raw : Strong (UndirectedSupport network))
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0) :
    ∃ residual : ElectionOriginalElevenResidual,ElectionOriginalElevenGraphResidual network residual ∧
      ∀ other,ElectionOriginalElevenGraphResidual network other→other=residual := by
  have five := election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1) (raw _ _) accepted
  have noSeparator (noSeries : electionOriginalElevenGraphSeriesBit network=false) :
      ∀ joint,¬ElectionPhysicalTerminalSeparator network joint := by
    intro joint separated
    have yes : electionOriginalElevenGraphSeriesBit network=true := decide_eq_true ⟨joint,separated⟩
    have impossible : (false : Bool)=true := noSeries.symm.trans yes
    cases impossible
  have aP (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=2)
      (top : electionOriginalElevenGraphSeriesBit network=false) :
      electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false ∧
      electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false := by
    have flags := election_prefix_factor_ENTIRE_original_TERMINAL_IRREDUCIBLE_GRAPH_SOURCE_exact_P_refinements vertices network raw (noSeparator top) (Or.inl tag)
    dsimp only at flags
    rw [election_sp_native_ENTIRE_actual_canonical_source_getter] at flags
    exact ⟨flags.1 tag,flags.2.2⟩
  have bP (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=4)
      (top : electionOriginalElevenGraphSeriesBit network=false) :
      electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false ∧
      electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))=false := by
    have flags := election_prefix_factor_ENTIRE_original_TERMINAL_IRREDUCIBLE_GRAPH_SOURCE_exact_P_refinements vertices network raw (noSeparator top) (Or.inr tag)
    dsimp only at flags
    rw [election_sp_native_ENTIRE_actual_canonical_source_getter] at flags
    exact ⟨flags.2.1 tag,flags.2.2⟩
  obtain ⟨residual,matched⟩ := election_eleven_residual_ENTIRE_FIVE_tags_AND_derived_P_ZEROS_HAVE_exact_class
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))))
    (electionOriginalElevenGraphSeriesBit network)
    (electionOriginalOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalMirrorOneWayPrefixPromotion (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalBidirectedPrefixSurvival (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))) five aP bP
  have native : electionOriginalElevenNativeClassify (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))
      (electionOriginalElevenGraphSeriesBit network)=some residual :=
    (election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE _ _ _ _ _ residual).mpr matched
  have graph := (election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices network residual).mp native
  exact ⟨residual,graph,fun other member => election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT vertices network other residual member graph⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine canonical series-source frontend: the top bit reads the
ACTUAL word length and every other query reads the existing full native
source state. No original graph scan is used as the source evaluator. -/
noncomputable def electionOriginalElevenSeriesSourceClassify {U : Type} (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)}) :
    Option ElectionOriginalElevenResidual :=
  let spine := (electionSPRawPhysicalSeriesSpineLabels vertices).forward graph
  electionOriginalElevenNativeClassify (electionSPSeriesSpineNative spine)
    (decide (2≤(electionSPSeriesSpineFactorWord spine).length))

/-- The ACTUAL series source word has top S exactly at an original
terminal separator, using the original graph/spine inverse maps. -/
theorem election_eleven_residual_ENTIRE_actual_SOURCE_word_TOP_BIT_IS_original_SEPARATOR {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)}) :
    decide (2≤(electionSPSeriesSpineFactorWord ((electionSPRawPhysicalSeriesSpineLabels vertices).forward graph)).length)=
      electionOriginalElevenGraphSeriesBit graph.val := by
  let spine := (electionSPRawPhysicalSeriesSpineLabels vertices).forward graph
  have law := election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator spine
  have evaluated := congrArg Subtype.val ((electionSPRawPhysicalSeriesSpineLabels vertices).left_inverse graph)
  change electionSPPhysicalSeriesSpineEvaluate spine=graph.val at evaluated
  rw [evaluated] at law
  by_cases size : 2≤(electionSPSeriesSpineFactorWord spine).length
  · have left : decide (2≤(electionSPSeriesSpineFactorWord spine).length)=true := decide_eq_true size
    have right : electionOriginalElevenGraphSeriesBit graph.val=true := decide_eq_true (law.mp size)
    exact left.trans right.symm
  · have left : decide (2≤(electionSPSeriesSpineFactorWord spine).length)=false := decide_eq_false size
    have right : electionOriginalElevenGraphSeriesBit graph.val=false := decide_eq_false (fun sep => size (law.mpr sep))
    exact left.trans right.symm

/-- ENTIRE original independent class membership iff the ACTUAL source
classifier returns its class. The source state/word and graph/query maps
are both exact for every finite stock and every residual, including zeros. -/
theorem election_eleven_residual_ENTIRE_actual_SOURCE_CLASSIFIER_IFF_independent_original_GRAPH {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)})
    (residual : ElectionOriginalElevenResidual) :
    electionOriginalElevenSeriesSourceClassify vertices graph=some residual ↔ ElectionOriginalElevenGraphResidual graph.val residual := by
  unfold electionOriginalElevenSeriesSourceClassify
  dsimp only
  rw [election_sp_series_domain_ENTIRE_RAW_SOURCE_native_getter,
    election_eleven_residual_ENTIRE_actual_SOURCE_word_TOP_BIT_IS_original_SEPARATOR]
  exact election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices graph.val residual

/-- Every accepted ACTUAL source call returns EXACTLY ONE of the
ELEVEN classes, with its independent original graph predicate. All FIVE
tags and P-zero facts come from that graph, not caller assumptions. -/
theorem election_eleven_residual_ENTIRE_ALL_actual_SOURCE_ACCEPTED_calls_RETURN_UNIQUE_original_CLASS {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)})
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative ((electionSPRawPhysicalSeriesSpineLabels vertices).forward graph)))≠0) :
    ∃ residual : ElectionOriginalElevenResidual,
      electionOriginalElevenSeriesSourceClassify vertices graph=some residual ∧
      ElectionOriginalElevenGraphResidual graph.val residual ∧
      ∀ other,ElectionOriginalElevenGraphResidual graph.val other→other=residual := by
  rw [election_sp_series_domain_ENTIRE_RAW_SOURCE_native_getter] at accepted
  obtain ⟨residual,member,unique⟩ := election_eleven_residual_ENTIRE_ALL_original_connected_ACCEPTED_GRAPHS_have_UNIQUE_class
    vertices graph.val graph.property.2 accepted
  exact ⟨residual,(election_eleven_residual_ENTIRE_actual_SOURCE_CLASSIFIER_IFF_independent_original_GRAPH vertices graph residual).mpr member,member,unique⟩

/-- Every actual accepted call returns an EXACT key from the literal
supplied ELEVEN-key word. No finite-network testing establishes this. -/
theorem election_eleven_residual_ENTIRE_ALL_actual_ACCEPTED_SOURCE_keys_IN_literal_ELEVEN_word {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)})
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative ((electionSPRawPhysicalSeriesSpineLabels vertices).forward graph)))≠0) :
    ∃ residual : ElectionOriginalElevenResidual,
      electionOriginalElevenSeriesSourceClassify vertices graph=some residual ∧
      electionOriginalElevenResidualLiteralKey residual∈
        electionOriginalElevenResidualListing.elements.map electionOriginalElevenResidualLiteralKey := by
  obtain ⟨residual,encoded,_,_⟩ := election_eleven_residual_ENTIRE_ALL_actual_SOURCE_ACCEPTED_calls_RETURN_UNIQUE_original_CLASS vertices graph accepted
  exact ⟨residual,encoded,List.mem_map.mpr ⟨residual,electionOriginalElevenResidualListing.complete residual,rfl⟩⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A genuine undirected pole separator forces a raw directed route
from that separator to either pole to avoid the OTHER pole. The avoiding
suffix is extracted from a real simple path, not a grammar premise. -/
theorem election_series_E_ENTIRE_original_SEPARATOR_DERIVES_raw_POLE_avoiding_ROUTE {V : Type}
    (network : V→V→Prop) (first second joint : V) (jointNe : joint≠second)
    (separates : ¬Reach (deleteVertex (UndirectedSupport network) joint) first second)
    (route : Reach network joint first) : Reach (deleteVertex network second) joint first := by
  obtain ⟨xs,path⟩ := reach_has_path route
  have absent : second∉xs++[first] := by
    intro member
    obtain ⟨ps,qs,pre,post,split,_⟩ := path_split path member
    have jointMember : joint∈ps++[second] := path_start_mem pre
    have safe := path_split_disjoint path split jointNe jointMember
    have deleted := walk_to_reach (walk_avoiding_vertex (path_to_walk post) safe)
    have support : Reach (deleteVertex (UndirectedSupport network) joint) second first :=
      reach_mono (fun a b edge => ⟨edge.2.1,edge.2.2.1,edge.1,Or.inl edge.2.2.2⟩) (reach_withoutLoops.mpr deleted)
    exact separates (deleted_support_reach_symmetric support)
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)

/-- An ORIGINAL strong network with a real terminal separator CANNOT
have a proper bidirected completion: the added pole two-cycle has no
header at the original joint, with both actual avoiding routes exhibited. -/
theorem election_series_E_ENTIRE_original_RAW_STRONG_SEPARATOR_FORBIDS_BIDIRECTED {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (joint : U)
    (strong : Strong network) (separates : ElectionPhysicalTerminalSeparator network joint) :
    ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true) := by
  intro accepted
  have firstRoute := election_series_E_ENTIRE_original_SEPARATOR_DERIVES_raw_POLE_avoiding_ROUTE
    network (Sum.inl 0) (Sum.inl 1) (Sum.inr joint) (by intro same;cases same) separates (strong _ _)
  have reversedSeparator : ¬Reach (deleteVertex (UndirectedSupport network) (Sum.inr joint)) (Sum.inl 1) (Sum.inl 0) :=
    fun route => separates (deleted_support_reach_symmetric route)
  have secondRoute := election_series_E_ENTIRE_original_SEPARATOR_DERIVES_raw_POLE_avoiding_ROUTE
    network (Sum.inl 1) (Sum.inl 0) (Sum.inr joint) (by intro same;cases same) reversedSeparator (strong _ _)
  apply election_prefix_ENTIRE_two_CYCLE_independent_ROOT_paths_FORBID_HU
    (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true) (Sum.inr joint) (Sum.inl 0) (Sum.inl 1)
    (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega) (by intro same;cases same) (by intro same;cases same)
    (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
    (reach_mono (fun _ _ edge => ⟨edge.1,edge.2.1,Or.inl edge.2.2⟩) secondRoute)
    (reach_mono (fun _ _ edge => ⟨edge.1,edge.2.1,Or.inl edge.2.2⟩) firstRoute)
    (collapse_hu (accepted.1.2.2.2 (Sum.inr joint)))

/-- The FULL original native E tag entails BOTH actual one-way proper
completions and the bidirected one, hence original raw strongness. -/
theorem election_series_E_ENTIRE_original_E_TAG_DERIVES_raw_STRONG_AND_BIDIRECTED {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))=14) :
    Strong network ∧ ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) := by
  have bits : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=14→a=true ∧ b=true ∧ c=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have yes := bits _ _ _ tag
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have forward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.1) signature).symm.trans yes.1)
  have backward : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).symm.trans yes.2.1)
  have both : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans yes.2.2)
  exact ⟨(election_eleven_union_ENTIRE_BOTH_one_way_STRONG_IFF_original_STRONG network first second).mp ⟨forward.1.2.1,backward.1.2.1⟩,both⟩

/-- EVERY original E graph has NO genuine terminal separator. This is
an original-graph fact, not a missing transition encoded as a table guard. -/
theorem election_series_E_ENTIRE_ALL_original_E_graphs_HAVE_NO_terminal_SEPARATOR {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))=14) :
    ∀ joint,¬ElectionPhysicalTerminalSeparator network joint := by
  have original := election_series_E_ENTIRE_original_E_TAG_DERIVES_raw_STRONG_AND_BIDIRECTED
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1) tag
  exact fun joint separated => election_series_E_ENTIRE_original_RAW_STRONG_SEPARATOR_FORBIDS_BIDIRECTED network joint original.1 separated original.2

/-- ALL genuine original nonempty S branches have a full native tag
DIFFERENT from E, for every physical population, orientation and size. -/
theorem election_series_E_ENTIRE_ALL_actual_original_S_BRANCHES_native_TAG_NE_E {U : Type}
    (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (branch : ElectionSPActualNonemptyParallelBranch network) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠14 := by
  intro tag
  obtain ⟨joint,separated⟩ := election_sp_branch_ENTIRE_actual_branch_has_separator vertices network branch
  exact election_series_E_ENTIRE_ALL_original_E_graphs_HAVE_NO_terminal_SEPARATOR vertices network tag joint separated

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every genuine S source word has no E output, with its ACTUAL native
state joined to the original graph/spine and separator interfaces. -/
theorem election_series_E_ENTIRE_ALL_genuine_S_NATIVE_spines_TAG_NE_E {U : Type}
    (vertices : FiniteListing U) (spine : ElectionSPPhysicalSeriesSpine U)
    (longer : 2≤(electionSPSeriesSpineFactorWord spine).length) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative spine))≠14 := by
  rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph]
  intro tag
  obtain ⟨joint,separates⟩ := (election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator spine).mp longer
  exact election_series_E_ENTIRE_ALL_original_E_graphs_HAVE_NO_terminal_SEPARATOR vertices _ tag joint separates

/-- Literal native S-word returns, for ALL actual independent spines
and physical profiles, cannot produce E. This is not a bounded word scan. -/
theorem election_series_E_ENTIRE_actual_WHOLE_S_word_RETURN_TAG_NE_E {U : Type}
    (vertices : FiniteListing U) (spine : ElectionSPPhysicalSeriesSpine U)
    (longer : 2≤(electionSPSeriesSpineFactorWord spine).length)
    (state : ElectionOriginalBlockFiniteState)
    (returned : electionSPNativeSeriesWord (electionSPSeriesSpineFactorWord spine)=some state) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)≠14 := by
  have source := election_sp_spine_ENTIRE_actual_ordered_factor_word spine
  rw [returned] at source
  rw [Option.some.inj source]
  exact election_series_E_ENTIRE_ALL_genuine_S_NATIVE_spines_TAG_NE_E vertices spine longer

/-- The TRUE physical original S fixed-graph fibre is empty at EVERY
full native E state, for ALL independent stocks and BOTH pole actions. -/
theorem election_series_E_ENTIRE_actual_original_FIXED_S_native_E_fibre_COUNT_ZERO {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool)
    (state : ElectionOriginalBlockFiniteState)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=14) :
    electionSPActualSeriesNativeCount vertices permutation exchange state=0 := by
  unfold electionSPActualSeriesNativeCount
  apply cardinality_empty
  intro graph
  have excluded := election_series_E_ENTIRE_ALL_actual_original_S_BRANCHES_native_TAG_NE_E vertices graph.val.val.val graph.val.val.property
  rw [graph.property] at excluded
  exact excluded tag

/-- The ACTUAL unfuelled numeric S evaluator therefore has zero E
coefficient for EVERY profile, BOTH pole modes and EVERY full native code. -/
theorem election_series_E_ENTIRE_actual_UNFUELLED_S_E_coefficient_ALL_profiles_ZERO
    (profile : NumericCycleProfile) (exchange : Bool) (state : ElectionOriginalBlockFiniteState)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=14) :
    electionSPNumericSeriesEvaluator profile exchange state=0 := by
  rw [election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count]
  exact election_series_E_ENTIRE_actual_original_FIXED_S_native_E_fibre_COUNT_ZERO
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange state tag

/-- The genuine eleven-class S frontend has only its EIGHT original S
outputs. P-only one-way classes and E are graph-derived impossible cases;
no constructor table is assumed to establish this output restriction. -/
theorem election_series_E_ENTIRE_actual_ELEVEN_S_SOURCE_outputs_IN_exact_EIGHT {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G})
    (residual : ElectionOriginalElevenResidual)
    (returned : electionOriginalElevenSeriesSourceClassify vertices (electionSPActualBranchConnectedGraph graph)=some residual) :
    residual∈[.ras0,.ras1,.ra1,.rbs0,.rbs1,.rb1,.c,.d] := by
  have member := (election_eleven_residual_ENTIRE_actual_SOURCE_CLASSIFIER_IFF_independent_original_GRAPH vertices
    (electionSPActualBranchConnectedGraph graph) residual).mp returned
  change ElectionOriginalElevenGraphResidual graph.val residual at member
  have top : electionOriginalElevenGraphSeriesBit graph.val=true :=
    decide_eq_true (election_sp_branch_ENTIRE_actual_branch_has_separator vertices graph.val graph.property)
  cases residual with
  | rap => simp [ElectionOriginalElevenGraphResidual,ElectionOriginalElevenResidualQueriesMatch,top] at member
  | rbp => simp [ElectionOriginalElevenGraphResidual,ElectionOriginalElevenResidualQueriesMatch,top] at member
  | e =>
    change electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature graph.val (Sum.inl 0) (Sum.inl 1))=14 at member
    have signature := congrArg electionOriginalNetworkClosureTag
      (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices) graph.val (Sum.inl 0) (Sum.inl 1))
    exact False.elim (election_series_E_ENTIRE_ALL_actual_original_S_BRANCHES_native_TAG_NE_E vertices graph.val graph.property (signature.trans member))
  | ras0 => simp
  | ras1 => simp
  | ra1 => simp
  | rbs0 => simp
  | rbs1 => simp
  | rb1 => simp
  | c => simp
  | d => simp

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Whole original P bidirected acceptance is EXACTLY the requirement
that EVERY actual physical series child has C or D native tag. Its true
separator is DERIVED; no child alphabet, grammar or count model is given. -/
theorem election_parallel_CD_ENTIRE_original_WHOLE_P_BIDIRECTED_IFF_ALL_actual_S_CHILDREN_C_OR_D {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) ↔
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[10,12] := by
  constructor
  · intro accepted C
    have nonzero := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)).mp
      ⟨true,true,Or.inl rfl,accepted⟩
    have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices _ nonzero
    have child := (election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).mp accepted C
    let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
    have childNonzero := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO listing
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)).mp ⟨true,true,Or.inl rfl,child⟩
    have five := election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags listing
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
      (election_physical_child_ENTIRE_domain_raw_connected data domain C _ _) childNonzero
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits listing
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    have both : (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1))).2.2=true :=
      (congrArg (fun bits : Bool×Bool×Bool => bits.2.2) signature).trans (decide_eq_true child)
    have notE : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))≠14 := by
      intro tag
      obtain ⟨joint,separator⟩ := election_sp_support_ENTIRE_ALL_actual_parallel_branches_have_separator vertices data domain C
      exact election_series_E_ENTIRE_ALL_original_E_graphs_HAVE_NO_terminal_SEPARATOR
        (partitionBlockListing vertices data.partition C) _ tag joint separator
    have alphabet : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[2,4,10,12,14]→c=true→
        electionOriginalNetworkClosureTag (a,b,c)≠14→electionOriginalNetworkClosureTag (a,b,c)∈[10,12] := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    exact alphabet _ _ _ five both notE
  · intro children
    apply (election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).mpr
    intro C
    have bit : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[10,12]→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    have yes := bit _ _ _ (children C)
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    exact of_decide_eq_true ((congrArg (fun bits : Bool×Bool×Bool => bits.2.2) signature).symm.trans yes)

/-- The SAME actual full-native P-source fold, ANY complete quotient
word and original pole flags, passes its bidirected query IFF ALL genuine
series child states are C/D. This is an all-order constructor interface. -/
theorem election_parallel_CD_ENTIRE_WHOLE_actual_NATIVE_P_SOURCE_BIDIRECTED_IFF_ALL_S_CHILD_CODES_C_D {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) :
    electionOriginalExecutableClosureAccept true true
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements))=true ↔
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[10,12] := by
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes,
    election_mso_native_poles_ENTIRE_ALL_original_closure_acceptance (sumListing (finListing 2) vertices)]
  exact election_parallel_CD_ENTIRE_original_WHOLE_P_BIDIRECTED_IFF_ALL_actual_S_CHILDREN_C_OR_D vertices data

/-- A TRUE primitive P output with an accepted bidirected test has only
C/D/E tag. Actual raw connectivity is derived from the original P shape;
auxiliary edgeless UNIT is not placed in this original stock. -/
theorem election_parallel_CD_ENTIRE_original_PRIMITIVE_P_BIDIRECTED_output_IN_C_D_E {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (shape : ElectionSPIndependentParallelFactorShape data)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))∈[10,12,14] := by
  have nonzero := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)).mp
    ⟨true,true,Or.inl rfl,accepted⟩
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices _ nonzero
  have raw := ((election_sp_factor_ENTIRE_primitive_IFF_flags_OR_TWO_cells vertices data
    (fun C => election_physical_child_ENTIRE_ALL_parallel_branches_domain data domain C)).mpr shape).1
  have five := election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) (raw _ _) nonzero
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)
    (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)
  have both : (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1))).2.2=true :=
    (congrArg (fun bits : Bool×Bool×Bool => bits.2.2) signature).trans (decide_eq_true accepted)
  have alphabet : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[2,4,10,12,14]→c=true→
      electionOriginalNetworkClosureTag (a,b,c)∈[10,12,14] := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  exact alphabet _ _ _ five both

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual original raw P pole route is either a literal pole
reference or a genuine raw route through ONE whole physical branch.
Returning to the same pole restarts the argument; no grammar is supplied. -/
theorem election_parallel_CD_ENTIRE_original_RAW_POLE_REACH_IFF_reference_OR_actual_CHILD_route {U : Type}
    (data : ElectionPhysicalParallelData U) (first second : Fin 2) (distinct : first≠second) :
    Reach (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second) ↔
      electionPhysicalParallelPoleArcs (U:=U) data.forward data.backward (Sum.inl first) (Sum.inl second) ∨
      ∃ C : Quotient data.partition,Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) := by
  have covers (pole : Fin 2) : pole=first ∨ pole=second := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> simp_all
  constructor
  · intro path
    let found := electionPhysicalParallelPoleArcs (U:=U) data.forward data.backward (Sum.inl first) (Sum.inl second) ∨
      ∃ C : Quotient data.partition,Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second)
    have travel : ∀ v,Reach (electionPhysicalParallelAssemble data) (Sum.inl first) v→
        found ∨ v=Sum.inl first ∨ ∃ C : Quotient data.partition,∃ w : PartitionBlock data.partition C,
          Sum.inr w.val=v ∧ Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inr w) := by
      intro v route
      induction route with
      | refl => exact Or.inr (Or.inl rfl)
      | @tail before after previous edge ih =>
        rcases ih with done | same | ⟨C,w,same,prior⟩
        · exact Or.inl done
        · subst before
          cases after with
          | inl pole =>
            rcases covers pole with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · apply Or.inl;apply Or.inl
              rcases edge with reference | ⟨anchor,arc⟩
              · exact reference
              · exact False.elim (data.supported anchor _ _ arc)
          | inr value =>
            let C := Quotient.mk data.partition value
            let w : PartitionBlock data.partition C := ⟨value,rfl⟩
            exact Or.inr (Or.inr ⟨C,w,rfl,reach_edge
              ((election_physical_child_ENTIRE_actual_local_restriction data C (Sum.inl first) (Sum.inr w)).mpr ⟨edge,trivial⟩)⟩)
        · have outgoing := election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C (Sum.inr w) after (by change electionPhysicalParallelAssemble data (Sum.inr w.val) after;rw [same];exact edge)
          rcases outgoing with impossible | impossible | ⟨z,hz,arc⟩
          · cases impossible
          · cases impossible
          · cases z with
            | inl pole =>
              rcases covers pole with rfl | rfl
              · exact Or.inr (Or.inl hz.symm)
              · exact Or.inl (Or.inr ⟨C,Reach.tail prior arc⟩)
            | inr z => exact Or.inr (Or.inr ⟨C,z,hz,Reach.tail prior arc⟩)
    rcases travel _ path with done | same | ⟨C,w,same,_⟩
    · exact done
    · exact False.elim (distinct (Sum.inl.inj same).symm)
    · cases same
  · rintro (reference | ⟨C,path⟩)
    · exact reach_edge (Or.inl reference)
    · exact reach_map (electionPhysicalParallelBranchEmbedding _ C)
        (fun a b edge => ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1) path

/-- Under the GENUINE bidirected proper predicate, one-way acceptance
is exactly an ORIGINAL raw return route. Every root/reduction/support
condition on the one-way graph follows from the existing graph theorem. -/
theorem election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true)) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) ↔ Reach network second first :=
  ⟨fun oneWay => election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network first second oneWay.1.2.1,
   fun route => election_eleven_closure_ENTIRE_STRONG_one_way_completion_IS_original_BLOCK vertices network first second accepted
     (election_eleven_closure_ENTIRE_original_path_gives_ONE_way_STRONG network first second accepted.1.2.1 route)⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual C/D child tags determine BOTH original raw pole routes, with
the whole original proper-block predicates proved from the native bits. -/
theorem election_parallel_CD_ENTIRE_actual_C_D_child_TAGS_IFF_original_raw_POLE_ROUTES {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tags : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))∈[10,12]) :
    (Reach network first second ↔ electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) ∧
    (Reach network second first ↔ electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=10) := by
  have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[10,12]→c=true ∧
      (a=true↔electionOriginalNetworkClosureTag (a,b,c)=10) ∧ (b=true↔electionOriginalNetworkClosureTag (a,b,c)=12) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have bits := table _ _ _ tags
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits.1)
  have fwd : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).1=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) :=
    ⟨fun yes => of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.1) signature).symm.trans yes),
     fun proper => (congrArg (fun s : Bool×Bool×Bool => s.1) signature).trans (decide_eq_true proper)⟩
  have back : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.1=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) :=
    ⟨fun yes => of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).symm.trans yes),
     fun proper => (congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).trans (decide_eq_true proper)⟩
  have reverseReturn := election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN vertices network first second accepted
  have swapped : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network second first true true) := by
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
    exact accepted
  have forwardReturn := election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN vertices network second first swapped
  rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at forwardReturn
  exact ⟨forwardReturn.symm.trans (back.symm.trans bits.2.2),reverseReturn.symm.trans (fwd.symm.trans bits.2.1)⟩

/-- EXACT original P C/D/E transition for the bidirected branch stock.
Every branch is a genuine physical C/D graph. A literal forward flag or
D child supplies the forward route; a backward flag or C child supplies
the reverse route. The real P shape excludes auxiliary UNIT. -/
theorem election_parallel_CDE_ENTIRE_original_WHOLE_P_exact_CLASS_FROM_actual_flags_AND_child_C_D {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (shape : ElectionSPIndependentParallelFactorShape data)
    (children : ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[10,12]) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=
      if data.forward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=12 then
        (if data.backward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=10 then 14 else 12)
      else 10 := by
  let network := electionPhysicalParallelAssemble data
  let hasD := data.forward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=12
  let hasC := data.backward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=10
  have accepted := (election_parallel_CD_ENTIRE_original_WHOLE_P_BIDIRECTED_IFF_ALL_actual_S_CHILDREN_C_OR_D vertices data).mpr children
  have childRoutes (C : Quotient data.partition) := election_parallel_CD_ENTIRE_actual_C_D_child_TAGS_IFF_original_raw_POLE_ROUTES
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) (electionPhysicalParallelLocalBranch data C)
    (Sum.inl 0) (Sum.inl 1) (children C)
  have forwardRoute : Reach network (Sum.inl 0) (Sum.inl 1)↔hasD := by
    have base := election_parallel_CD_ENTIRE_original_RAW_POLE_REACH_IFF_reference_OR_actual_CHILD_route data 0 1
      (by intro same;have values:=congrArg Fin.val same;omega)
    have paths : Reach network (Sum.inl 0) (Sum.inl 1)↔data.forward=true ∨
        ∃ C : Quotient data.partition,Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) := by
      simpa [electionPhysicalParallelPoleArcs] using base
    exact paths.trans (or_congr Iff.rfl ⟨fun ⟨C,path⟩ => ⟨C,(childRoutes C).1.mp path⟩,
      fun ⟨C,tag⟩ => ⟨C,(childRoutes C).1.mpr tag⟩⟩)
  have backwardRoute : Reach network (Sum.inl 1) (Sum.inl 0)↔hasC := by
    have base := election_parallel_CD_ENTIRE_original_RAW_POLE_REACH_IFF_reference_OR_actual_CHILD_route data 1 0
      (by intro same;have values:=congrArg Fin.val same;omega)
    have paths : Reach network (Sum.inl 1) (Sum.inl 0)↔data.backward=true ∨
        ∃ C : Quotient data.partition,Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) := by
      simpa [electionPhysicalParallelPoleArcs] using base
    exact paths.trans (or_congr Iff.rfl ⟨fun ⟨C,path⟩ => ⟨C,(childRoutes C).2.mp path⟩,
      fun ⟨C,tag⟩ => ⟨C,(childRoutes C).2.mpr tag⟩⟩)
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)
  have forwardBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1=true↔hasC := by
    have proper : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1=true↔
        ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false) :=
      ⟨fun yes => of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.1) signature).symm.trans yes),
       fun yes => (congrArg (fun s : Bool×Bool×Bool => s.1) signature).trans (decide_eq_true yes)⟩
    exact proper.trans ((election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN
      (sumListing (finListing 2) vertices) network _ _ accepted).trans backwardRoute)
  have backwardBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1=true↔hasD := by
    have proper : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1=true↔
        ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) false true) :=
      ⟨fun yes => of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).symm.trans yes),
       fun yes => (congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).trans (decide_eq_true yes)⟩
    have swapped : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network (Sum.inl 1) (Sum.inl 0) true true) := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact accepted
    have law := election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN (sumListing (finListing 2) vertices) network (Sum.inl 1) (Sum.inl 0) swapped
    rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at law
    exact proper.trans (law.trans forwardRoute)
  have bothBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.2=true :=
    (congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).trans (decide_eq_true accepted)
  have out := election_parallel_CD_ENTIRE_original_PRIMITIVE_P_BIDIRECTED_output_IN_C_D_E vertices data shape accepted
  have nonempty : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).1=true ∨
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1))).2.1=true := by
    have finiteBits : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[10,12,14]→a=true ∨ b=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    exact finiteBits _ _ _ out
  have arithmetic : ∀ a b c : Bool,c=true→(a=true↔hasC)→(b=true↔hasD)→(a=true ∨ b=true)→
      electionOriginalNetworkClosureTag (a,b,c)=(if hasD then (if hasC then 14 else 12) else 10) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp_all [electionOriginalNetworkClosureTag]
  exact arithmetic _ _ _ bothBit forwardBit backwardBit nonempty

/-- The EXACT C/D/E case split runs on the SAME whole native P source
under EVERY quotient word and literal pole flags, with the independent
original physical children supplying its full native inputs. -/
theorem election_parallel_CDE_ENTIRE_WHOLE_actual_NATIVE_P_SOURCE_exact_C_D_E_transition {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) (shape : ElectionSPIndependentParallelFactorShape data)
    (children : ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))∈[10,12]) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)))=
      if data.forward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=12 then
        (if data.backward=true ∨ ∃ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=10 then 14 else 12)
      else 10 := by
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  exact election_parallel_CDE_ENTIRE_original_WHOLE_P_exact_CLASS_FROM_actual_flags_AND_child_C_D vertices data shape children

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original A native tag is EXACTLY genuine forward proper
acceptance without bidirected acceptance. The missing backward bit is
derived by the original BOTH-one-way theorem, not assumed. -/
theorem election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))=2 ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) ∧
      ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) := by
  have table : ∀ a b c : Bool,(a=true→b=true→c=true)→
      (electionOriginalNetworkClosureTag (a,b,c)=2↔a=true ∧ c=false) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have relation := election_eleven_union_ENTIRE_actual_FULL_native_BITS_BOTH_one_way_IMPLIES_bidirected vertices network first second
  have algebra := table _ _ _ relation
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have forward : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).1=true ↔
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) :=
    ⟨fun yes => of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.1) signature).symm.trans yes),
     fun proper => (congrArg (fun s : Bool×Bool×Bool => s.1) signature).trans (decide_eq_true proper)⟩
  have both : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2=false ↔
      ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) := by
    constructor
    · intro no accepted
      have yes := (congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).trans (decide_eq_true accepted)
      exact Bool.false_ne_true (no.symm.trans yes)
    · intro rejected
      cases yes : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2 with
      | false => rfl
      | true => exact False.elim (rejected (of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans yes)))
  exact algebra.trans (and_congr forward both)

/-- A connected original bidirected proper graph with NO raw return
has exactly D native tag. Every original domain clause is retained. -/
theorem election_parallel_oneway_ENTIRE_actual_BIDIRECTED_AND_no_RETURN_DERIVES_D_TAG {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport network) first second)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true))
    (noReturn : ¬Reach network second first) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second))=12 := by
  have notForward : ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true false) :=
    fun proper => noReturn (election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH network first second proper.1.2.1)
  have backward := (election_eleven_closure_ENTIRE_connected_original_BIDIRECTED_accept_IMPLIES_one_way_accept
    vertices network first second connected accepted).resolve_left notForward
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have forwardBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).1=false :=
    (congrArg (fun s : Bool×Bool×Bool => s.1) signature).trans (decide_eq_false notForward)
  have backwardBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.1=true :=
    (congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).trans (decide_eq_true backward)
  have bothBit : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2=true :=
    (congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).trans (decide_eq_true accepted)
  have bits : electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)=(false,true,true) :=
    Prod.ext forwardBit (Prod.ext backwardBit bothBit)
  rw [bits]
  rfl

/-- The actual bidirected reference on TWO poles is independent of
which original pole is called first, on the SAME physical population. -/
theorem election_parallel_oneway_ENTIRE_original_TWO_POLES_BIDIRECTED_order_INDEPENDENT {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (first second : Fin 2) (distinct : first≠second) :
    electionOriginalPoleClosure network (Sum.inl first) (Sum.inl second) true true=
      electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true := by
  rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
    rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl
  · exact False.elim (distinct rfl)
  · rfl
  · exact election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange network _ _ true true
  · exact False.elim (distinct rfl)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An ACTUAL one-way accepted P parent forces every child completion
with its genuine exterior flags, in EITHER original pole orientation.
All support/root domains are derived from the original parent. -/
theorem election_parallel_oneway_ENTIRE_original_PARENT_DERIVES_ALL_actual_CHILD_exterior_COMPLETIONS {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (first second : Fin 2) (distinct : first≠second)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second) true false)) :
    ∀ C : Quotient data.partition,ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) true
        (decide (electionOriginalTwoBoundaryRoute
          (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second) true false)
          (electionPhysicalParallelBranchEmbedding data.partition C) (Sum.inl first) (Sum.inl second) (Sum.inl second) (Sum.inl first)))) := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second) true false
  have covers (pole : Fin 2) : pole=first ∨ pole=second := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> simp_all
  have nonempty : ∃ f b : Bool,(f=true ∨ b=true) ∧ ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) f b) := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl
    · exact False.elim (distinct rfl)
    · exact ⟨true,false,Or.inl rfl,accepted⟩
    · refine ⟨false,true,Or.inr rfl,?_⟩
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at accepted
      exact accepted
    · exact False.elim (distinct rfl)
  have nonzero := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO (sumListing (finListing 2) vertices)
    (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)).mp nonempty
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices _ nonzero
  intro C
  have injective := election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C
  have transfer (w : Sum (Fin 2) (PartitionBlock data.partition C))
      (atPole : w=Sum.inl 0 ∨ w=Sum.inl 1) : w=Sum.inl first ∨ w=Sum.inl second := by
    rcases atPole with rfl | rfl
    · exact (covers 0).elim (fun same => Or.inl (congrArg Sum.inl same)) (fun same => Or.inr (congrArg Sum.inl same))
    · exact (covers 1).elim (fun same => Or.inl (congrArg Sum.inl same)) (fun same => Or.inr (congrArg Sum.inl same))
  have outgoing : ∀ w v,parent (electionPhysicalParallelBranchEmbedding _ C w) v→
      w=Sum.inl first ∨ w=Sum.inl second ∨ ∃ z,electionPhysicalParallelBranchEmbedding _ C z=v ∧ electionPhysicalParallelLocalBranch data C w z := by
    intro w v edge
    rcases edge with old | added | impossible
    · rcases election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C w v old with atFirst | atSecond | retained
      · exact (transfer w (Or.inl atFirst)).elim Or.inl (fun same => Or.inr (Or.inl same))
      · exact (transfer w (Or.inr atSecond)).elim Or.inl (fun same => Or.inr (Or.inl same))
      · exact Or.inr (Or.inr retained)
    · exact Or.inl (injective w (Sum.inl first) added.2.1)
    · cases impossible.1
  have incoming : ∀ v w,parent v (electionPhysicalParallelBranchEmbedding _ C w)→
      w=Sum.inl first ∨ w=Sum.inl second ∨ ∃ z,electionPhysicalParallelBranchEmbedding _ C z=v ∧ electionPhysicalParallelLocalBranch data C z w := by
    intro v w edge
    rcases edge with old | added | impossible
    · rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence data C v w old with atFirst | atSecond | retained
      · exact (transfer w (Or.inl atFirst)).elim Or.inl (fun same => Or.inr (Or.inl same))
      · exact (transfer w (Or.inr atSecond)).elim Or.inl (fun same => Or.inr (Or.inl same))
      · exact Or.inr (Or.inr retained)
    · exact Or.inr (Or.inl (injective w (Sum.inl second) added.2.2))
    · cases impossible.1
  apply election_prefix_factor_ENTIRE_actual_exterior_FORWARD_DERIVES_original_CHILD_completion
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) (sumListing (finListing 2) vertices)
    (electionPhysicalParallelLocalBranch data C) parent (electionPhysicalParallelBranchEmbedding _ C)
    injective (Sum.inl first) (Sum.inl second) (fun same => distinct (Sum.inl.inj same))
    (election_physical_parallel_ENTIRE_local_loopless data C)
  · rw [election_parallel_oneway_ENTIRE_original_TWO_POLES_BIDIRECTED_order_INDEPENDENT _ first second distinct]
    exact (election_physical_child_ENTIRE_ALL_parallel_branches_domain data domain C).2.1
  · exact fun a b edge => Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1
  · exact outgoing
  · exact incoming
  · exact reach_edge ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · exact accepted

/-- An actual raw return in ONE branch is a real exterior return for
EVERY DIFFERENT branch, with ALL physical old vertices and poles fixed. -/
theorem election_parallel_oneway_ENTIRE_other_actual_BRANCH_RETURN_is_WHOLE_exterior_ROUTE {U : Type}
    (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition) (different : D≠C)
    (first second : Fin 2) (distinct : first≠second)
    (route : Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl second) (Sum.inl first)) :
    electionOriginalTwoBoundaryRoute
      (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second) true false)
      (electionPhysicalParallelBranchEmbedding data.partition C) (Sum.inl first) (Sum.inl second) (Sum.inl second) (Sum.inl first) := by
  have covers (pole : Fin 2) : pole=first ∨ pole=second := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> simp_all
  have exterior (w : Sum (Fin 2) (PartitionBlock data.partition D)) :
      electionOriginalTwoBoundaryExterior (electionPhysicalParallelBranchEmbedding data.partition C)
        (Sum.inl first) (Sum.inl second) (electionPhysicalParallelBranchEmbedding data.partition D w) := by
    cases w with
    | inl pole =>
      rcases covers pole with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr value =>
      apply Or.inr;apply Or.inr
      rintro ⟨z,same⟩
      cases z with
      | inl _ => cases same
      | inr z => exact different (value.property.symm.trans
          ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same).symm).trans z.property))
  exact reach_map (electionPhysicalParallelBranchEmbedding data.partition D)
    (fun a b edge => ⟨exterior a,exterior b,Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge).1⟩) route

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY original one-way A P-parent recovers ONE actual A branch and
forces EVERY other whole physical branch to D. The theorem covers EITHER
original pole order; all child domains/flags and the distinguished branch
are derived from that actual parent, without any assumed P grammar.
This is recovery; validity of independent reverse assemblies is separate. -/
theorem election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_A_AND_ALL_other_D {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (first second : Fin 2) (distinct : first≠second)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl first) (Sum.inl second)))=2) :
    ∃ chosen : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl first) (Sum.inl second)))=2 ∧
      (∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl first) (Sum.inl second)))=12) ∧
      (∀ other : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl first) (Sum.inl second)))=2→other=chosen) := by
  let network := electionPhysicalParallelAssemble data
  let parent := electionOriginalPoleClosure network (Sum.inl first) (Sum.inl second) true false
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) vertices) network (Sum.inl first) (Sum.inl second)).mp tag
  have completions := election_parallel_oneway_ENTIRE_original_PARENT_DERIVES_ALL_actual_CHILD_exterior_COMPLETIONS
    vertices data first second distinct original.1
  let backward (C : Quotient data.partition) := decide (electionOriginalTwoBoundaryRoute parent
    (electionPhysicalParallelBranchEmbedding data.partition C) (Sum.inl first) (Sum.inl second) (Sum.inl second) (Sum.inl first))
  have complete (C : Quotient data.partition) : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) true (backward C)) := completions C
  have existsBad : ∃ C : Quotient data.partition,¬ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) true true) := by
    apply Classical.byContradiction
    intro absent
    apply original.2
    rw [election_parallel_oneway_ENTIRE_original_TWO_POLES_BIDIRECTED_order_INDEPENDENT _ first second distinct]
    apply (election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).mpr
    intro C
    have child : ElectionOriginalProperBlockCondition
        (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl first) (Sum.inl second) true true) :=
      Classical.byContradiction (fun rejected => absent ⟨C,rejected⟩)
    rw [election_parallel_oneway_ENTIRE_original_TWO_POLES_BIDIRECTED_order_INDEPENDENT _ first second distinct] at child
    exact child
  obtain ⟨chosen,bad⟩ := existsBad
  have forwardChosen : ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data chosen) (Sum.inl first) (Sum.inl second) true false) := by
    have child := complete chosen
    cases flag : backward chosen with
    | false => rw [flag] at child;exact child
    | true => rw [flag] at child;exact False.elim (bad child)
  have tagChosen := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition chosen))
    (electionPhysicalParallelLocalBranch data chosen) (Sum.inl first) (Sum.inl second)).mpr ⟨forwardChosen,bad⟩
  have chosenReturn := election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH
    (electionPhysicalParallelLocalBranch data chosen) (Sum.inl first) (Sum.inl second) forwardChosen.1.2.1
  have nonempty : ∃ f b : Bool,(f=true ∨ b=true) ∧ ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) f b) := by
    rcases election_mso_series_ENTIRE_two_pole_cases first with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases second with rfl | rfl
    · exact False.elim (distinct rfl)
    · exact ⟨true,false,Or.inl rfl,original.1⟩
    · refine ⟨false,true,Or.inr rfl,?_⟩
      have accepted := original.1
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange] at accepted
      exact accepted
    · exact False.elim (distinct rfl)
  have nonzero := (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)).mp nonempty
  have domain := election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices network nonzero
  have otherD (other : Quotient data.partition) (different : other≠chosen) :
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl first) (Sum.inl second)))=12 := by
    have reverseRoute := election_parallel_oneway_ENTIRE_other_actual_BRANCH_RETURN_is_WHOLE_exterior_ROUTE
      data other chosen (Ne.symm different) first second distinct chosenReturn
    have both : ElectionOriginalProperBlockCondition
        (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data other) (Sum.inl first) (Sum.inl second) true true) := by
      have child := complete other
      have flag : backward other=true := decide_eq_true reverseRoute
      rw [flag] at child
      exact child
    have noReturn : ¬Reach (electionPhysicalParallelLocalBranch data other) (Sum.inl second) (Sum.inl first) := by
      intro route
      have exterior := election_parallel_oneway_ENTIRE_other_actual_BRANCH_RETURN_is_WHOLE_exterior_ROUTE
        data chosen other different first second distinct route
      have child := complete chosen
      have flag : backward chosen=true := decide_eq_true exterior
      rw [flag] at child
      exact bad child
    exact election_parallel_oneway_ENTIRE_actual_BIDIRECTED_AND_no_RETURN_DERIVES_D_TAG
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition other)) (electionPhysicalParallelLocalBranch data other)
      (Sum.inl first) (Sum.inl second) (election_physical_child_ENTIRE_domain_raw_connected data domain other _ _) both noReturn
  refine ⟨chosen,tagChosen,otherD,?_⟩
  intro other otherTag
  by_cases same : other=chosen
  · exact same
  · have impossible : (12 : Nat)=2 := (otherD other same).symm.trans otherTag
    omega

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original A/B and C/D native tags are interchanged by swapping
the ACTUAL ordered poles, on the whole original physical graph. -/
theorem election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V) :
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network second first))=2 ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode network first second))=4) ∧
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network second first))=12 ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode network first second))=10) := by
  have bits := election_mso_pole_swap_ENTIRE_ALL_three_original_signature_bits vertices network first second
  rw [election_mso_pole_swap_ENTIRE_actual_block_transition] at bits
  rw [bits]
  have table : ∀ a b c : Bool,
      (electionOriginalNetworkClosureTag (b,a,c)=2↔electionOriginalNetworkClosureTag (a,b,c)=4) ∧
      (electionOriginalNetworkClosureTag (b,a,c)=12↔electionOriginalNetworkClosureTag (a,b,c)=10) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  exact table _ _ _

/-- The mirror one-way B recovery is obtained from genuine ordered-pole
exchange, preserving each ACTUAL branch and its physical vertex stock. -/
theorem election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_B_AND_ALL_other_C {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4) :
    ∃ chosen : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=4 ∧
      (∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=10) ∧
      (∀ other : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=4→other=chosen) := by
  have swap := election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)
  obtain ⟨chosen,chosenTag,others,unique⟩ :=
    election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_A_AND_ALL_other_D vertices data 1 0
      (by intro same;have values:=congrArg Fin.val same;omega) (swap.1.mpr tag)
  have childSwap (C : Quotient data.partition) := election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
    (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
  exact ⟨chosen,(childSwap chosen).1.mp chosenTag,
    (fun other different => (childSwap other).2.mp (others other different)),
    (fun other accepted => unique other ((childSwap other).1.mpr accepted))⟩

/-- An original A graph cannot already contain the opposite reference
arc: that would identify its forward and bidirected completions. -/
theorem election_parallel_oneway_ENTIRE_original_A_FORBIDS_actual_REVERSE_POLE_ARC {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=2) : ¬network second first := by
  intro edge
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    vertices network first second).mp tag
  have same : electionOriginalPoleClosure network first second true false=
      electionOriginalPoleClosure network first second true true := by
    funext a b
    apply propext
    constructor
    · intro arc
      rcases arc with old | forward | backward
      · exact Or.inl old
      · exact Or.inr (Or.inl forward)
      · cases backward.1
    · intro arc
      rcases arc with old | forward | ⟨_,rfl,rfl⟩
      · exact Or.inl old
      · exact Or.inr (Or.inl forward)
      · exact Or.inl edge
  exact original.2 (Eq.mp (congrArg ElectionOriginalProperBlockCondition same) original.1)

/-- The SAME complete native P fold, at ANY original quotient listing,
recovers the unique actual A/D or B/C branch decomposition AND the
literal allowed pole flag. This is necessity for the original source;
it does not assume or certify validity of independent reverse assemblies. -/
theorem election_parallel_oneway_ENTIRE_WHOLE_actual_NATIVE_P_SOURCE_RECOVERS_UNIQUE_branch_AND_flags {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) :
    let source := electionOriginalExecutablePoleClosureMap data.forward data.backward
      (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
        (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature source)=2→
      data.backward=false ∧ ∃ chosen : Quotient data.partition,
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2 ∧
        (∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12) ∧
        (∀ other : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=2→other=chosen)) ∧
    (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature source)=4→
      data.forward=false ∧ ∃ chosen : Quotient data.partition,
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=4 ∧
        (∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=10) ∧
        (∀ other : Quotient data.partition,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=4→other=chosen)) := by
  dsimp only
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  constructor
  · intro tag
    have forbidden := election_parallel_oneway_ENTIRE_original_A_FORBIDS_actual_REVERSE_POLE_ARC
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) tag
    have flag : data.backward=false := by
      cases value : data.backward with
      | false => rfl
      | true => exact False.elim (forbidden (Or.inl (Or.inr ⟨rfl,rfl,value⟩)))
    exact ⟨flag,election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_A_AND_ALL_other_D
      vertices data 0 1 (by intro same;have values:=congrArg Fin.val same;omega) tag⟩
  · intro tag
    have swap := election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)
    have forbidden := election_parallel_oneway_ENTIRE_original_A_FORBIDS_actual_REVERSE_POLE_ARC
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 1) (Sum.inl 0) (swap.1.mpr tag)
    have flag : data.forward=false := by
      cases value : data.forward with
      | false => rfl
      | true => exact False.elim (forbidden (Or.inl (Or.inl ⟨rfl,rfl,value⟩)))
    exact ⟨flag,election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_B_AND_ALL_other_C vertices data tag⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent A/D reverse assemblies already have genuine global
strongness, looplessness and robust support, and cannot pass the
bidirected test. This isolates the remaining constructor theorem as
EVERY original root collapse, without assuming that desired clause. -/
theorem election_parallel_oneway_ENTIRE_independent_A_D_ASSEMBLY_structural_CLAUSES_AND_exact_remaining_ROOT_test {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (chosen : Quotient data.partition)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12) :
    let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
    Loopless parent ∧ Strong parent ∧ RobustSupport parent (fun _ => True) ∧
      ¬ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) ∧
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2 ↔
        ∀ root,T1T2Collapse parent root) := by
  let network := electionPhysicalParallelAssemble data
  let parent := electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition chosen))
    (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)).mp chosenTag
  have otherProper (C : Quotient data.partition) (different : C≠chosen) :
      ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data C) := by
    have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    have bits := table _ _ _ (others C different)
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    exact of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
  have oldEdge (C : Quotient data.partition) (a b : Sum (Fin 2) (PartitionBlock data.partition C))
      (edge : electionPhysicalParallelLocalBranch data C a b) :
      parent (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) :=
    Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1
  have returnPath : Reach parent (Sum.inl 1) (Sum.inl 0) :=
    reach_map (electionPhysicalParallelBranchEmbedding _ chosen) (oldEdge chosen)
      (election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH
        (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1) original.1.1.2.1)
  have lift (C : Quotient data.partition) (f b : Bool) (a z : Sum (Fin 2) (PartitionBlock data.partition C))
      (path : Reach (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) f b) a z) :
      Reach parent (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C z) := by
    induction path with
    | refl => exact .refl
    | @tail v w path edge ih =>
      apply reach_trans ih
      rcases edge with old | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
      · exact reach_edge (oldEdge C v w old)
      · exact reach_edge (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
      · exact returnPath
  have poles (pole : Fin 2) : Reach parent (Sum.inl pole) (Sum.inl 0) ∧ Reach parent (Sum.inl 0) (Sum.inl pole) := by
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact ⟨.refl,.refl⟩
    · exact ⟨returnPath,reach_edge (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩
  have routes (v : Sum (Fin 2) U) : Reach parent v (Sum.inl 0) ∧ Reach parent (Sum.inl 0) v := by
    cases v with
    | inl pole => exact poles pole
    | inr value =>
      let C := Quotient.mk data.partition value
      let point : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
      by_cases same : C=chosen
      · have accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
            (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) := by
          rw [same]
          exact original.1
        exact ⟨lift C true false point (Sum.inl 0) (accepted.1.2.1 _ _),
          lift C true false (Sum.inl 0) point (accepted.1.2.1 _ _)⟩
      · exact ⟨lift C true true point (Sum.inl 0) ((otherProper C same).1.2.1 _ _),
          lift C true true (Sum.inl 0) point ((otherProper C same).1.2.1 _ _)⟩
  have strong : Strong parent := fun a b => reach_trans (routes a).1 (routes b).2
  have loopless : Loopless parent := by
    intro v edge
    rcases edge with old | ⟨_,rfl,same⟩ | impossible
    · exact election_physical_parallel_ENTIRE_assemble_loopless data v old
    · cases same
    · cases impossible.1
  have children : ∀ C,RobustSupport (electionPhysicalParallelAugmentedChild data C) (fun _ => True) := by
    intro C
    by_cases same : C=chosen
    · subst C
      have robust := original.1.1.2.2.1
      unfold RobustSupport at robust ⊢
      rw [election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT] at robust
      exact robust
    · exact (otherProper C same).1.2.2.1
  have robust : RobustSupport parent (fun _ => True) := by
    have robust := election_sp_parallel_domain_ENTIRE_parent_robust_from_children data children
    unfold RobustSupport
    rw [election_eleven_closure_ENTIRE_one_way_AND_bidirected_SAME_actual_SUPPORT]
    exact robust
  have notBoth : ¬ElectionOriginalProperBlockCondition
      (electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true) := by
    intro accepted
    exact original.2 ((election_parallel_ENTIRE_original_WHOLE_BIDIRECTED_ACCEPTANCE_IFF_ALL_actual_CHILDREN vertices data).mp accepted chosen)
  refine ⟨loopless,strong,robust,notBoth,?_⟩
  constructor
  · intro tag
    exact ((election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
      (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)).mp tag).1.1.2.2.2
  · intro roots
    exact (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
      (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)).mpr
      ⟨⟨⟨loopless,strong,robust,roots⟩,Sum.inl 0,Sum.inl 1,by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega⟩,notBoth⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Other branches need only their actual directed strongness here, not every-root validity. -/
theorem election_parallel_oneway_ENTIRE_actual_STRONG_children_DERIVE_other_BRANCH_POLE_SCC {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted : PartitionBlock data.partition C)
    (children : ∀ D,Strong (electionPhysicalParallelAugmentedChild data D))
    (vertex : Sum (Fin 2) U)
    (outside : ¬∃ localVertex : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C localVertex=vertex) :
    DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) (Sum.inl 0) vertex := by
  cases vertex with
  | inl pole => exact False.elim (outside ⟨Sum.inl pole,rfl⟩)
  | inr value =>
    let D := Quotient.mk data.partition value
    have different : D≠C := fun same => outside ⟨Sum.inr ⟨value,same⟩,rfl⟩
    let localVertex : PartitionBlock data.partition D := ⟨value,rfl⟩
    have safe (w : Sum (Fin 2) (PartitionBlock data.partition D)) :
        electionPhysicalParallelBranchEmbedding _ D w≠Sum.inr deleted.val := by
      cases w with
      | inl _ => exact fun same => by cases same
      | inr w =>
        intro same
        exact different (w.property.symm.trans ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same)).trans deleted.property))
    have lift (a b : Sum (Fin 2) (PartitionBlock data.partition D))
        (path : Reach (electionPhysicalParallelAugmentedChild data D) a b) :
        Reach (deleteVertex
          (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
          (Sum.inr deleted.val)) (electionPhysicalParallelBranchEmbedding _ D a) (electionPhysicalParallelBranchEmbedding _ D b) :=
      reach_map (electionPhysicalParallelBranchEmbedding _ D)
        (fun a b edge => ⟨safe a,safe b,(election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data D a b).mp edge⟩) path
    exact ⟨safe (Sum.inr localVertex),lift (Sum.inl 0) (Sum.inr localVertex) (children D _ _),
      lift (Sum.inr localVertex) (Sum.inl 0) (children D _ _)⟩

/-- Original private-root entries localize under genuine strong child completions. -/
theorem election_parallel_oneway_ENTIRE_actual_STRONG_children_DERIVE_private_ROOT_ENTRY_localization {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (deleted : PartitionBlock data.partition C)
    (children : ∀ D,Strong (electionPhysicalParallelAugmentedChild data D))
    (anchor u v : Sum (Fin 2) U)
    (outside : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) anchor u)
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted.val) anchor v)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v) :
    ∃ a b : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C a=u ∧ electionPhysicalParallelBranchEmbedding _ C b=v := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
  let core := DeletedSCC parent (Sum.inr deleted.val) (Sum.inl 0)
  have poles (pole : Fin 2) : core (Sum.inl pole) := by
    have safe : ∀ p : Fin 2,(Sum.inl p : Sum (Fin 2) U)≠Sum.inr deleted.val := fun _ same => by cases same
    have paths (a b : Fin 2) : Reach (deleteVertex parent (Sum.inr deleted.val)) (Sum.inl a) (Sum.inl b) := by
      by_cases same : a=b
      · subst b;exact .refl
      · apply reach_edge
        refine ⟨safe a,safe b,?_⟩
        rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl <;>
          rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
        · exact False.elim (same rfl)
        · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
        · exact False.elim (same rfl)
    exact ⟨safe pole,paths 0 pole,paths pole 0⟩
  have other (w : Sum (Fin 2) U) (notLocal : ¬∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C a=w) : core w :=
    election_parallel_oneway_ENTIRE_actual_STRONG_children_DERIVE_other_BRANCH_POLE_SCC data C deleted children w notLocal
  have patched : electionPhysicalParallelAssemble (electionPhysicalParallelAugmentData data) u v :=
    Eq.mpr (congrArg (fun E => E u v) (election_physical_child_ENTIRE_augment_data_graph data)) edge
  by_cases vCore : core v
  · have uNotCore : ¬core u := fun member => outside ⟨member.1,sameSCC_trans inside.2
        (sameSCC_trans (sameSCC_symm vCore.2) member.2)⟩
    have localU : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C a=u := by
      apply Classical.byContradiction
      intro absent
      exact uNotCore (other u absent)
    obtain ⟨a,ha⟩ := localU
    have notFirst : a≠Sum.inl 0 := fun same => uNotCore (ha ▸ (same ▸ poles 0))
    have notSecond : a≠Sum.inl 1 := fun same => uNotCore (ha ▸ (same ▸ poles 1))
    have incoming := election_factor_ENTIRE_actual_parallel_OUTGOING_incidence (electionPhysicalParallelAugmentData data) C a v
      (ha ▸ patched)
    rcases incoming with same | same | ⟨b,hb,_⟩
    · exact False.elim (notFirst same)
    · exact False.elim (notSecond same)
    · exact ⟨a,b,ha,hb⟩
  · have localV : ∃ b : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C b=v := by
      apply Classical.byContradiction
      intro absent
      exact vCore (other v absent)
    obtain ⟨b,hb⟩ := localV
    have notFirst : b≠Sum.inl 0 := fun same => vCore (hb ▸ (same ▸ poles 0))
    have notSecond : b≠Sum.inl 1 := fun same => vCore (hb ▸ (same ▸ poles 1))
    have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C u b
      (hb ▸ patched)
    rcases incoming with same | same | ⟨a,ha,_⟩
    · exact False.elim (notFirst same)
    · exact False.elim (notSecond same)
    · exact ⟨a,b,ha,hb⟩

/-- Only the child containing the deleted private root needs original proper validity for this SEM clause. -/
theorem election_parallel_oneway_ENTIRE_actual_STRONG_children_AND_deleted_CHILD_valid_DERIVE_PRIVATE_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,Strong (electionPhysicalParallelAugmentedChild data D))
    (deleted : U)
    (accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data (Quotient.mk data.partition deleted)))
    (anchor : Sum (Fin 2) U)
    (_notRoot : anchor≠Sum.inr deleted) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inr deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true p q) : v=q := by
  let C := Quotient.mk data.partition deleted
  let localDeleted : PartitionBlock data.partition C := ⟨deleted,rfl⟩
  obtain ⟨a,b,ha,hb⟩ := election_parallel_oneway_ENTIRE_actual_STRONG_children_DERIVE_private_ROOT_ENTRY_localization data C localDeleted children anchor u v outsideU insideV firstEdge
  obtain ⟨c,d,hc,hd⟩ := election_parallel_oneway_ENTIRE_actual_STRONG_children_DERIVE_private_ROOT_ENTRY_localization data C localDeleted children anchor p q outsideP insideQ secondEdge
  have reanchor (w : Sum (Fin 2) U) :
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) (Sum.inr deleted) v w ↔
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true) (Sum.inr deleted) anchor w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b b := by
    apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b b).mp
    rw [hb]
    exact (reanchor v).mpr insideV
  have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b a := by
    intro member
    have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b a).mpr member
    rw [hb,ha] at parent
    exact outsideU ((reanchor u).mp parent)
  have outC : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b c := by
    intro member
    have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b c).mpr member
    rw [hb,hc] at parent
    exact outsideP ((reanchor p).mp parent)
  have inD : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inr localDeleted) b d := by
    apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C (Sum.inr localDeleted) b d).mp
    rw [hb,hd]
    exact (reanchor q).mpr insideQ
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
  have sem := all_root_hu_implies_sem listing.elements listing.complete accepted.1.2.1
    (fun root => collapse_hu (accepted.1.2.2.2 root))
  have localSame := sem (Sum.inr localDeleted) b inB.1 a b c d outA inB outC inD
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha,hb];exact firstEdge))
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C c d).mpr (by rw [hc,hd];exact secondEdge))
  exact hb.symm.trans ((congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame).trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- If the genuine return survives a deletion, adding the bidirected
reference changes NO deleted reachability on the actual whole graph. -/
theorem election_parallel_oneway_ENTIRE_surviving_actual_RETURN_IFF_ALL_deleted_BIDIRECTED_paths {V : Type}
    (network : V→V→Prop) (first second root : V)
    (returnPath : Reach (deleteVertex (electionOriginalPoleClosure network first second true false) root) second first)
    (a b : V) :
    Reach (deleteVertex (electionOriginalPoleClosure network first second true false) root) a b ↔
      Reach (deleteVertex (electionOriginalPoleClosure network first second true true) root) a b := by
  constructor
  · exact reach_mono (fun _ _ edge => ⟨edge.1,edge.2.1,
      edge.2.2.elim Or.inl (fun arc => arc.elim (fun added => Or.inr (Or.inl added)) (fun impossible => False.elim (Bool.false_ne_true impossible.1)))⟩)
  · intro path
    induction path with
    | refl => exact .refl
    | @tail before after path edge ih =>
      rcases edge.2.2 with old | added | added
      · exact .tail ih ⟨edge.1,edge.2.1,Or.inl old⟩
      · exact .tail ih ⟨edge.1,edge.2.1,Or.inr (Or.inl added)⟩
      · have replacement : Reach (deleteVertex (electionOriginalPoleClosure network first second true false) root) before after := by
          simpa only [added.2.1,added.2.2] using returnPath
        exact reach_trans ih replacement

/-- EVERY actual D-child deletion satisfies the original WHOLE parent
SEM clause in an independent A/D assembly. The A return survives this
deletion; no parent-validity or desired grammar premise is supplied.
Deletion inside A and the two pole cases remain separate. -/
theorem election_parallel_oneway_ENTIRE_independent_A_D_ALL_other_CHILD_private_ROOTS_satisfy_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (chosen : Quotient data.partition)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : U) (notChosen : Quotient.mk data.partition deleted≠chosen)
    (anchor : Sum (Fin 2) U) (notRoot : anchor≠Sum.inr deleted) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false p q) : v=q := by
  let network := electionPhysicalParallelAssemble data
  let parent := electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false
  let large := electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition chosen))
    (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)).mp chosenTag
  have proper (C : Quotient data.partition) (different : C≠chosen) :
      ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data C) := by
    have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    have bits := table _ _ _ (others C different)
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    exact of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
  have children : ∀ C,Strong (electionPhysicalParallelAugmentedChild data C) := by
    intro C
    by_cases same : C=chosen
    · subst C
      intro a b
      exact reach_mono (fun _ _ edge => edge.elim Or.inl (fun arc => arc.elim
        (fun forward => Or.inr (Or.inl forward)) (fun impossible => False.elim (Bool.false_ne_true impossible.1))))
        (original.1.1.2.1 a b)
    · exact (proper C same).1.2.1
  have safe (w : Sum (Fin 2) (PartitionBlock data.partition chosen)) :
      electionPhysicalParallelBranchEmbedding _ chosen w≠Sum.inr deleted := by
    cases w with
    | inl pole => exact fun same => by cases same
    | inr value =>
      intro same
      exact notChosen ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same)).symm.trans value.property)
  have returnPath : Reach (deleteVertex parent (Sum.inr deleted)) (Sum.inl 1) (Sum.inl 0) :=
    reach_map (electionPhysicalParallelBranchEmbedding _ chosen)
      (fun a b edge => ⟨safe a,safe b,Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data chosen a b).mp edge).1⟩)
      (election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH
        (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1) original.1.1.2.1)
  have reachIff (a b : Sum (Fin 2) U) : Reach (deleteVertex parent (Sum.inr deleted)) a b ↔
      Reach (deleteVertex large (Sum.inr deleted)) a b :=
    election_parallel_oneway_ENTIRE_surviving_actual_RETURN_IFF_ALL_deleted_BIDIRECTED_paths network (Sum.inl 0) (Sum.inl 1)
      (Sum.inr deleted) returnPath a b
  have sccIff (a b : Sum (Fin 2) U) : DeletedSCC parent (Sum.inr deleted) a b ↔DeletedSCC large (Sum.inr deleted) a b := by
    unfold DeletedSCC SameSCC
    exact and_congr Iff.rfl (and_congr (reachIff a b) (reachIff b a))
  have subset (a b : Sum (Fin 2) U) (edge : parent a b) : large a b :=
    edge.elim Or.inl (fun arc => arc.elim (fun forward => Or.inr (Or.inl forward))
      (fun impossible => False.elim (Bool.false_ne_true impossible.1)))
  exact election_parallel_oneway_ENTIRE_actual_STRONG_children_AND_deleted_CHILD_valid_DERIVE_PRIVATE_SEM
    vertices data children deleted (proper _ notChosen) anchor notRoot u v p q
    (fun member => outsideU ((sccIff anchor u).mpr member)) ((sccIff anchor v).mp insideV)
    (fun member => outsideP ((sccIff anchor p).mpr member)) ((sccIff anchor q).mp insideQ)
    (subset u v firstEdge) (subset p q secondEdge)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Adding genuine incoming arcs INTO the selected original root
preserves HU. Such arcs only restart a root-originating walk and cannot
bypass any of its original dominators. No graph-order bound is used. -/
theorem election_parallel_oneway_ENTIRE_actual_INCOMING_ROOT_ARCS_preserve_HU {V : Type}
    (small large : V→V→Prop) (root : V)
    (subset : ∀ a b,small a b→large a b)
    (extra : ∀ a b,large a b→small a b ∨ b=root)
    (valid : HUreducible small root) : HUreducible large root := by
  have avoiding (deleted target : V) (path : Reach (deleteVertex large deleted) root target) :
      Reach (deleteVertex small deleted) root target := by
    induction path with
    | refl => exact .refl
    | @tail before after path edge ih =>
      rcases extra before after edge.2.2 with old | restarts
      · exact .tail ih ⟨edge.1,edge.2.1,old⟩
      · subst after;exact .refl
  have domination (header tail : V) (old : Dominates small root header tail) : Dominates large root header tail := by
    rcases old with atRoot | atTail | absent
    · exact Or.inl atRoot
    · exact Or.inr (Or.inl atTail)
    · exact Or.inr (Or.inr (fun path => absent (avoiding header tail path)))
  obtain ⟨forward,inside,acyclic,back⟩ := valid
  refine ⟨forward,(fun a b edge => subset a b (inside a b edge)),acyclic,?_⟩
  intro a b edge missing
  rcases extra a b edge with old | atRoot
  · exact domination b a (back a b old missing)
  · exact Or.inl atRoot

end ReducibleFlow.Formal
