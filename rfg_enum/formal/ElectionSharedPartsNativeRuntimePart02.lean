module
public import ElectionRMTCyclicOrientedGraphProducts
public import ElectionSharedPartsNativeRuntimePart01
import all ElectionSharedPartsNativeRuntimePart01

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical


section
open Classical


theorem election_AV_rooted_SET_ENTIRE_complete_genuine_Bprime_exponent_coefficient_IS_literal_SOURCE_SUM (profile : NumericCycleProfile) :
    electionAVBprimeAdamsContentCoefficient profile=
      ((finListing (numericCycleProfileWeight profile)).elements.map (fun length =>
        electionAVBprimeAdamsSourceTerm (numericCycleProfileWeight profile) (length.val+1)
          (unrestrictedCycleProfileWord profile))).sum := by
  by_cases zero : numericCycleProfileWeight profile=0
  · unfold electionAVBprimeAdamsContentCoefficient electionAVBprimeSingleOrbitWholeNumber NatPrefixSum
    rw [zero]
    exact Rat.zero_mkRat _
  · have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
    obtain ⟨anchor⟩ := numeric_cycle_profile_vertices_nonempty profile positive
    let vertices := numericCycleProfileVertexListing profile
    let permutation := numericCycleProfilePermutation profile
    have count := election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_GRAPH_count_IS_numeric_complete_Bprime_period_SUM vertices permutation profile
      (numeric_cycle_profile_permutation_inventory profile) anchor
    have source := election_AV_rooted_SET_ENTIRE_original_GRAPH_single_component_ORBIT_IS_literal_Bprime_Adams_SOURCE_SUM vertices
      (numericCycleProfileIndexListing profile) permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) profile
      (numeric_cycle_profile_index_inventory profile) anchor
    have size : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
    rw [size] at source
    exact (congrArg (fun value : Nat => mkRat (value : Int) (numericCycleCentralizerFactor profile)) count.symm).trans source



theorem election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_ZERO_above_actual_degree (bound period : Nat) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (above : word.sum<period) :
    electionAVBprimeAdamsSourceTerm bound period word=0 := by
  classical
  cases word with
  | nil =>
    unfold electionAVBprimeAdamsSourceTerm standaloneUnlabeledQuotientWord
    rw [ite_eq_left ⟨Nat.zero_le bound,by intro length member; cases member⟩]
    have empty : sortedMassList (([] : List Nat).map (fun length => length/period))=[] := by
      apply List.length_eq_zero_iff.mp
      exact sorted_mass_list_length _
    rw [empty]
    change mkRat 1 period*electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) []=0
    rw [election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_EMPTY_native_WORD_coefficient_IS_ZERO,Rat.mul_zero]
  | cons head tail =>
    have impossible : ¬ ((head::tail).sum ≤ bound ∧ ∀ length,length ∈ head::tail → period ∣ length) := by
      intro fits
      have lower : period ≤ head := Nat.le_of_dvd (positive head List.mem_cons_self) (fits.2 head List.mem_cons_self)
      exact Nat.not_le_of_lt above (Nat.le_trans lower (nat_member_le_list_sum List.mem_cons_self))
    unfold electionAVBprimeAdamsSourceTerm
    rw [ite_eq_right impossible]

theorem election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_bound_congr (first second period : Nat) (word : List Nat)
    (left : word.sum ≤ first) (right : word.sum ≤ second) :
    electionAVBprimeAdamsSourceTerm first period word=electionAVBprimeAdamsSourceTerm second period word := by
  classical
  unfold electionAVBprimeAdamsSourceTerm
  by_cases fits : ∀ length,length ∈ word → period ∣ length
  · rw [ite_eq_left ⟨left,fits⟩,ite_eq_left ⟨right,fits⟩]
  · rw [ite_eq_right (fun valid => fits valid.2),ite_eq_right (fun valid => fits valid.2)]

noncomputable def electionAVLiteralBprimeAdamsContentAt (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  ((finListing bound).elements.map (fun length => electionAVBprimeAdamsSourceTerm bound (length.val+1)
    (unrestrictedCycleProfileWord profile))).sum

/-- EVERY global source cutoff N computes the TRUE full Adams coefficient
at every monomial of degree ≤ N. Periods above its actual degree vanish;
this is an all-order support theorem, never a finite-prefix substitute. -/
theorem election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_SUM_models_original_exponent_EVERY_cutoff (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionAVLiteralBprimeAdamsContentAt bound profile=electionAVBprimeAdamsContentCoefficient profile := by
  let word := unrestrictedCycleProfileWord profile
  have weight : word.sum=numericCycleProfileWeight profile := unrestricted_profile_word_weight profile
  have left : word.sum ≤ bound := by rw [weight]; exact bounded
  have truncated := rat_prefix_sum_truncate (fun length => electionAVBprimeAdamsSourceTerm bound (length+1) word)
    (numericCycleProfileWeight profile) bound bounded (by
      intro length lower _
      exact election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_ZERO_above_actual_degree bound (length+1) word
        (unrestricted_profile_word_positive profile) (by rw [weight]; omega))
  refine truncated.trans ?_
  have coefficients := rat_prefix_sum_congr (numericCycleProfileWeight profile)
    (fun length => electionAVBprimeAdamsSourceTerm bound (length+1) word)
    (fun length => electionAVBprimeAdamsSourceTerm (numericCycleProfileWeight profile) (length+1) word)
    (fun length _ => election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_bound_congr bound (numericCycleProfileWeight profile)
      (length+1) word left (Nat.le_of_eq weight))
  exact coefficients.trans (election_AV_rooted_SET_ENTIRE_complete_genuine_Bprime_exponent_coefficient_IS_literal_SOURCE_SUM profile).symm



theorem election_AV_rooted_SET_ENTIRE_original_F_C_EULER_solution_unique_below (bound : Nat)
    (candidate : NumericCycleProfile → Rat)
    (empty : ∀ profile,numericCycleProfileWeight profile=0 → candidate profile=1)
    (equation : ∀ profile,numericCycleProfileWeight profile ≤ bound →
      (numericCycleProfileWeight profile : Rat)*candidate profile=
        ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
          (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
            electionAVBprimeAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
            candidate (numericCycleRemainderProfile profile selected))).sum) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalRootedCycleCoefficient profile := by
  have all : ∀ n,∀ profile,numericCycleProfileWeight profile=n → numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalRootedCycleCoefficient profile := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro profile size bounded
      by_cases zero : numericCycleProfileWeight profile=0
      · exact (empty profile zero).trans (election_AV_rooted_SET_ENTIRE_original_F_C_ZERO_weight_coefficient_IS_ONE profile zero).symm
      · have terms : ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionAVBprimeAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              candidate (numericCycleRemainderProfile profile selected))).sum=
          ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionAVBprimeAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              electionOriginalRootedCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro selected _
          by_cases selectedZero : numericCycleProfileWeight (numericCycleSelectedProfile profile selected)=0
          · rw [selectedZero]
            change (0 : Rat)*_*_=(0 : Rat)*_*_
            simp only [Rat.zero_mul]
          · have split := numeric_selection_profile_weight_split profile selected
            have smaller : numericCycleProfileWeight (numericCycleRemainderProfile profile selected)<n := by omega
            rw [ih (numericCycleProfileWeight (numericCycleRemainderProfile profile selected)) smaller
              (numericCycleRemainderProfile profile selected) rfl (by omega)]
        have same := (equation profile bounded).trans (terms.trans
          (election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_normalized_EULER_recursion profile).symm)
        have scaled := congrArg (fun value : Rat => mkRat 1 (numericCycleProfileWeight profile)*value) same
        have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
        rw [←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul,
          ←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul] at scaled
        exact scaled
  exact fun profile bounded => all (numericCycleProfileWeight profile) profile rfl bounded

/-- Complete original graph-coefficient bridge for the actual literal
exp0 operator, once its input dictionary models the independently proved
original Adams content. Input identification is an explicit separate premise. -/
theorem election_AV_rooted_SET_ENTIRE_actual_sparse_EXP0_original_F_C_from_complete_genuine_Bprime_exponent (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content)
    (unique : electionRationalCycleUnique content) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (model : ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet content (unrestrictedCycleProfileWord profile)=
        electionAVBprimeAdamsContentCoefficient profile) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet (electionRationalCycleExp0 bound content) (unrestrictedCycleProfileWord profile)=
        electionOriginalRootedCycleCoefficient profile := by
  apply election_AV_rooted_SET_ENTIRE_original_F_C_EULER_solution_unique_below bound
  · intro profile zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty (unrestrictedCycleProfileWord profile)
      (unrestricted_profile_word_positive profile) ((unrestricted_profile_word_weight profile).trans zero)
    rw [empty,election_rational_cycle_ENTIRE_literal_exp0_SET_constant_get bound content positive]
  · intro profile bounded
    refine (election_rational_cycle_ENTIRE_exp0_FULL_cycle_inventory_EULER bound content ordered unique positive profile bounded).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [model _ (Nat.le_trans (numeric_selected_profile_weight_le profile selected) bounded)]



theorem election_AV_rooted_SET_ENTIRE_actual_sparse_Adams_scale_genuine_Bprime_get (bound : Nat)
    (table : ElectionRationalCycleTable) (unique : electionRationalCycleUnique table)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet table word=electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) word)
    (period : Nat) (periodPositive : 0<period) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet
      (electionRationalCycleScale bound (electionRationalCycleAdams bound table period) (mkRat 1 period)) word=
        electionAVBprimeAdamsSourceTerm bound period word := by
  classical
  rw [election_rational_cycle_ENTIRE_scale_get bound _ _
    (election_rational_cycle_ENTIRE_Adams_unique bound table unique period periodPositive),
    election_rational_cycle_ENTIRE_Adams_FULL_get bound table unique period periodPositive word ordered]
  unfold electionAVBprimeAdamsSourceTerm
  by_cases bounded : word.sum ≤ bound
  · rw [ite_eq_left bounded]
    by_cases divides : ∀ length,length ∈ word → period ∣ length
    · rw [ite_eq_left ⟨bounded,divides⟩,ite_eq_left ⟨bounded,divides⟩]
      have input := election_cycle_word_ENTIRE_divided_positive_bounded bound period periodPositive word
        positive ordered bounded divides
      rw [model _ input.1 (sorted_mass_list_ordered _) input.2]
    · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => divides valid.2
      rw [ite_eq_right excluded,ite_eq_right excluded,Rat.mul_zero]
  · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => bounded valid.1
    rw [ite_eq_right bounded,ite_eq_right excluded]



theorem election_AV_rooted_SET_ENTIRE_actual_sparse_MSET_exponent_genuine_Bprime_ALL_word_get (bound : Nat)
    (content : ElectionRationalCycleTable) (unique : electionRationalCycleUnique content)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet content word=electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) word)
    (steps : Nat) (word : List Nat) (positive : ∀ length,length ∈ word → 0<length)
    (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet (electionRationalCycleMsetExponentState bound content steps) word=
      if word.sum ≤ bound then RatPrefixSum steps (fun index => electionAVBprimeAdamsSourceTerm bound (index+1) word) else 0 := by
  induction steps with
  | zero => simp [electionRationalCycleMsetExponentState,electionRationalCycleGet,RatPrefixSum]
  | succ steps ih =>
    have allUnique : ∀ table,table ∈
        [electionRationalCycleMsetExponentState bound content steps,
          electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))] →
        electionRationalCycleUnique table := by
      intro table member
      rcases List.mem_cons.mp member with same | later
      · subst table
        exact election_rational_cycle_ENTIRE_mset_exponent_unique _ _ _
      · have same := List.mem_singleton.mp later
        subst table
        exact election_rational_cycle_ENTIRE_scale_unique _ _ _
          (election_rational_cycle_ENTIRE_Adams_unique bound content unique (steps+1) (Nat.zero_lt_succ steps))
    rw [electionRationalCycleMsetExponentState,election_rational_cycle_ENTIRE_add_get bound _ allUnique]
    by_cases bounded : word.sum ≤ bound
    · rw [ite_eq_left bounded,ite_eq_left bounded]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [ih,ite_eq_left bounded,
        election_AV_rooted_SET_ENTIRE_actual_sparse_Adams_scale_genuine_Bprime_get bound content unique model (steps+1)
          (Nat.zero_lt_succ steps) word positive ordered,rat_prefix_sum_succ]
    · rw [ite_eq_right bounded,ite_eq_right bounded]

/-- Whole native mset operator returns the true original rooted graph
coefficient for any complete genuine B-prime operand. All actual Adams loop,
support, sparse getter/cutoff and exp0/graph-count joins are discharged;
the operand model is the remaining separate producer contract. -/
theorem election_AV_rooted_SET_ENTIRE_actual_sparse_MSET_original_F_C_from_complete_genuine_Bprime_operand (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content)
    (unique : electionRationalCycleUnique content) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet content word=electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) word) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet (electionRationalCycleMset bound content) (unrestrictedCycleProfileWord profile)=
        electionOriginalRootedCycleCoefficient profile := by
  apply election_AV_rooted_SET_ENTIRE_actual_sparse_EXP0_original_F_C_from_complete_genuine_Bprime_exponent bound
    (electionRationalCycleMsetExponentState bound content bound)
    (election_rational_cycle_ENTIRE_mset_exponent_ordered bound content ordered bound)
    (election_rational_cycle_ENTIRE_mset_exponent_unique bound content bound)
    (election_rational_cycle_ENTIRE_mset_exponent_positive bound content positive bound)
  intro profile bounded
  rw [election_AV_rooted_SET_ENTIRE_actual_sparse_MSET_exponent_genuine_Bprime_ALL_word_get bound content unique model bound
      (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile) (ggf_profile_word_ordered profile),
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum ≤ bound by rw [unrestricted_profile_word_weight];exact bounded)]
  exact election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_SUM_models_original_exponent_EVERY_cutoff bound profile bounded



theorem election_AV_rooted_SET_ENTIRE_independent_WHOLE_Bprime_dictionary_ALL_positive_sorted_WORD_getters
    (bound : Nat) (word : List Nat) (positive : ∀ length,length∈word→0<length)
    (ordered : word.Pairwise (·≤·)) (within : word.sum≤bound) :
    electionRationalCycleGet (electionBOriginalWholeBlockCountSpecificationSource true bound) word=
      electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) word := by
  let profile:=standaloneUnlabeledWordProfile word positive
  have recover:unrestrictedCycleProfileWord profile=word:=election_sorted_words_ENTIRE_count_injective _ _
    (ggf_profile_word_ordered profile) ordered (funext (unrestricted_profile_word_multiplicity profile))
  have getter:=election_B_source_ENTIRE_BOTH_independent_original_WHOLE_count_SPECIFICATION_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N true bound profile
  rw [ite_eq_left (show numericCycleProfileWeight profile≤bound by rw [standalone_unlabeled_word_profile_mass word positive];exact within),recover] at getter
  unfold electionRMTNativeIndexWordValue
  rw [dite_eq_left positive]
  exact getter

theorem election_AV_rooted_SET_ENTIRE_independent_WHOLE_Bprime_dictionary_minimum_degree_ONE
    (bound : Nat) : ElectionRationalCycleMinimumDegree 1 (electionBOriginalWholeBlockCountSpecificationSource true bound) := by
  let table:=electionBOriginalWholeBlockCountSpecificationSource true bound
  have keys:ElectionRationalCyclePositiveKeys table:=election_rational_cycle_ENTIRE_compose_positive_keys bound _ _
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound)
  have empty:electionRationalCycleGet table []=0:=by
    rw [election_AV_rooted_SET_ENTIRE_independent_WHOLE_Bprime_dictionary_ALL_positive_sorted_WORD_getters bound []
      (by intro length member;cases member) (by exact .nil) (Nat.zero_le bound),
      election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_EMPTY_native_WORD_coefficient_IS_ZERO]
  intro entry member
  have nonzero:entry.snd≠0:= (of_decide_eq_true (List.mem_filter.mp member).2).1
  have positive:entry.fst.sum≠0:=by
    intro zero
    have key:entry.fst=[]:=election_cycle_word_ENTIRE_positive_zero_mass_empty entry.fst (keys entry member) zero
    have getter:=election_AV_public_ENTIRE_actual_unique_dictionary_member_HAS_literal_getter table
      (election_rational_cycle_ENTIRE_compose_unique bound _ _) entry member
    rw [key,empty] at getter
    exact nonzero getter.symm
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero positive)

theorem election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_ALL_key_getters_equal_independent_original_dictionary
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionBOriginalWholeTotalSource true bound) key=
      electionRationalCycleGet (electionBOriginalWholeBlockCountSpecificationSource true bound) key := by
  have same:=election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_columns_ARE_independent_original_WHOLE_GRAPH_sources_ALL_N_WORDS true bound (fun word=>if word=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get (electionBOriginalWholeTotalSource true bound) (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get (electionBOriginalWholeBlockCountSpecificationSource true bound) (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at same
  exact same

theorem election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_minimum_degree_ONE
    (bound : Nat) : ElectionRationalCycleMinimumDegree 1 (electionBOriginalWholeTotalSource true bound) := by
  intro entry member
  have nonzero:entry.snd≠0:=(of_decide_eq_true (List.mem_filter.mp member).2).1
  have positive:entry.fst.sum≠0:=by
    intro zero
    have absent:entry.fst∉(electionBOriginalWholeBlockCountSpecificationSource true bound).map Prod.fst:=by
      intro present
      obtain ⟨candidate,found,key⟩:=List.mem_map.mp present
      have degree:=election_AV_rooted_SET_ENTIRE_independent_WHOLE_Bprime_dictionary_minimum_degree_ONE bound candidate found
      rw [key,zero] at degree
      exact Nat.not_succ_le_zero 0 degree
    have getter:=election_AV_public_ENTIRE_actual_unique_dictionary_member_HAS_literal_getter
      (electionBOriginalWholeTotalSource true bound) (election_rational_cycle_ENTIRE_compose_unique bound _ _) entry member
    rw [election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_ALL_key_getters_equal_independent_original_dictionary,
      election_rational_cycle_ENTIRE_absent_get _ _ absent] at getter
    exact nonzero getter.symm
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero positive)

/-- SAME actual WHOLE literal B-prime SOURCE is the operand: no model
callback, graph grammar or unproved producer value is assumed. -/
theorem election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_COUNTS_original_F_C_every_profile
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound))
      (unrestrictedCycleProfileWord profile)=electionOriginalRootedCycleCoefficient profile := by
  apply election_AV_rooted_SET_ENTIRE_actual_sparse_MSET_original_F_C_from_complete_genuine_Bprime_operand bound
    (electionBOriginalWholeTotalSource true bound)
    (election_rational_cycle_ENTIRE_compose_ordered bound _ _)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _)
    (election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_minimum_degree_ONE bound)
  · intro word positive ordered bounded
    rw [election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_ALL_key_getters_equal_independent_original_dictionary]
    exact election_AV_rooted_SET_ENTIRE_independent_WHOLE_Bprime_dictionary_ALL_positive_sorted_WORD_getters bound word positive ordered bounded
  · exact within

/-- Exact literal MSET/F(C) SOURCE equality at ALL profiles/cutoffs,
including the original empty base and actual overflow ZERO. -/
theorem election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_ALL_profile_getters
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound))
      (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile) := by
  rw [election_original_rooted_ENTIRE_actual_source_result_count]
  by_cases within:numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within]
    exact election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_COUNTS_original_F_C_every_profile bound profile within
  · rw [ite_eq_right within]
    apply election_rational_cycle_ENTIRE_absent_get
    intro present
    obtain ⟨entry,member,key⟩:=List.mem_map.mp present
    have bounded:=election_rational_cycle_ENTIRE_exp0_state_bounded bound
      (electionRationalCycleMsetExponentState bound (electionBOriginalWholeTotalSource true bound) bound) bound entry member
    rw [key,unrestricted_profile_word_weight] at bounded
    exact within bounded


theorem election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_has_complete_positive_cycle_alphabet
    (bound : Nat) : ElectionRationalCyclePositiveKeys (electionBOriginalWholeTotalSource true bound) := by
  intro entry member
  let actual:=electionBOriginalWholeTotalSource true bound
  let specification:=electionBOriginalWholeBlockCountSpecificationSource true bound
  have nonzero:entry.snd≠0:=(of_decide_eq_true (List.mem_filter.mp member).2).1
  have getter:=election_AV_public_ENTIRE_actual_unique_dictionary_member_HAS_literal_getter actual
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) entry member
  have found:entry.fst∈specification.map Prod.fst:=by
    by_cases present:entry.fst∈specification.map Prod.fst
    · exact present
    · rw [election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_ALL_key_getters_equal_independent_original_dictionary,
        election_rational_cycle_ENTIRE_absent_get _ _ present] at getter
      exact False.elim (nonzero getter.symm)
  obtain ⟨other,present,key⟩:=List.mem_map.mp found
  have positive:ElectionRationalCyclePositiveKeys specification:=election_rational_cycle_ENTIRE_compose_positive_keys bound _ _
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound)
  have result:=positive other present
  rw [key] at result
  exact result

/-- ALL keys/coefficients and every linear observation of the SAME
actual SOURCE agree. This is the native whole SET identity, with actual
Adams/scale/EXP loops and the original graph population joined. -/
theorem election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_EVERY_observation
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound)) (electionRationalCycleAllValidRootedResult bound) := by
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rational_cycle_ENTIRE_literal_exp0_unique bound _)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _)
    (election_rational_cycle_ENTIRE_exp0_ordered bound _ bound)
    (election_rational_cycle_ENTIRE_compose_ordered bound _ _)
    (election_rational_cycle_ENTIRE_mset_positive_keys bound _
      (election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_has_complete_positive_cycle_alphabet bound))
    (election_rational_cycle_ENTIRE_compose_positive_keys bound _ _ (election_rational_cycle_ENTIRE_final_F_positive_keys bound)
      (election_rational_cycle_ENTIRE_C_iteration_positive_keys bound (bound+1)))
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound)
    (election_rational_cycle_ENTIRE_compose_bounded bound _ _)
  intro profile _
  exact election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_ALL_profile_getters bound profile

theorem election_AV_rooted_SET_ENTIRE_actual_ROOTED_cache_AFTER_EVERY_history_gets_SAME_literal_Bprime_MSET
    (requests : List Nat) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRootedCycleCacheQuery (electionRootedCycleCacheHistory requests) bound).value
      (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound))
        (unrestrictedCycleProfileWord profile) := by
  calc
    _ = (if numericCycleProfileWeight profile≤bound then electionOriginalRootedCycleCoefficient profile else 0):=
      election_rooted_cache_ENTIRE_query_actual_original_graph_get _ (election_rooted_cache_ENTIRE_ALL_histories_actual_source_state requests) bound profile
    _ = electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile):=
      (election_original_rooted_ENTIRE_actual_source_result_count bound profile).symm
    _ = _ := (election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_ALL_profile_getters bound profile).symm

theorem election_AV_rooted_SET_ENTIRE_actual_LITERAL_Bprime_MSET_NATIVE_INTEGER_getter_counts_SAME_original_ROOTED_GRAPHS
    (bound : Nat) (profile : NumericCycleProfile) :
    (electionRationalCycleGet (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound))
      (unrestrictedCycleProfileWord profile)*(numericCycleCentralizerFactor profile : Rat)).floor.toNat=
      if numericCycleProfileWeight profile≤bound then electionNumericRootedAllValidFixedNumber profile else 0 := by
  rw [election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_ALL_profile_getters,
    election_original_rooted_ENTIRE_actual_source_result_count]
  by_cases within:numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    unfold electionOriginalRootedCycleCoefficient
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within,ite_eq_right within,Rat.zero_mul]
    rfl

theorem election_AV_rooted_SET_ENTIRE_actual_LITERAL_Bprime_MSET_scalar_DEGREE_counts_true_original_ROOTED_GRAPH_orbits
    {U : Type} (vertices : FiniteListing U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionRationalCycleMset bound (electionBOriginalWholeTotalSource true bound)) vertices.elements.length=
      (electionAVOriginalRootedGraphOrbitCount vertices : Rat) :=
  (election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_EVERY_observation bound
    (fun word=>if word.sum=vertices.elements.length then 1 else 0)).trans
      (election_AV_rooted_SET_ENTIRE_actual_F_C_scalar_DEGREE_coefficient_IS_true_original_ROOTED_GRAPH_isomorphism_orbit_count vertices bound within)

end


section
open Classical

theorem election_AV_unrestricted_ALL_levels_ENTIRE_pONE_restriction_after_Adams_above_ONE_IS_literal_identity
    (bound level : Nat) (higher : 1<level) (table : ElectionRationalCycleTable) :
    electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound table level)=electionRationalCycleAdams bound table level := by
  unfold electionRMTLiteralFirstInputZero
  apply List.filter_eq_self.mpr
  intro entry member
  apply decide_eq_true
  intro present
  have divides:=election_rational_cycle_ENTIRE_Adams_keys_divisible bound table level entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩) 1 present
  have lower:=Nat.le_of_dvd (by omega : 0<1) divides
  omega

theorem election_AV_unrestricted_ALL_levels_ENTIRE_higher_actual_promoted_GRAPH_ports_ARE_same_projected_ports
    (bound level : Nat) (higher : 1<level) (q : ElectionOriginalElevenResidual) :
    (electionAVNetworkOriginalProjectedDerived bound level).promoted q=
      electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted q) := by
  change (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound _ level),
    electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound _ level))=_
  rw [election_AV_unrestricted_ALL_levels_ENTIRE_pONE_restriction_after_Adams_above_ONE_IS_literal_identity bound level higher,
    election_AV_unrestricted_ALL_levels_ENTIRE_pONE_restriction_after_Adams_above_ONE_IS_literal_identity bound level higher]
  rfl

theorem election_AV_unrestricted_ring_ENTIRE_actual_higher_LEVEL_factors_ARE_exact_same_original_GRAPH_factors
    (bound level period : Nat) (higher : 1<level) (positive : 0<period) (within : level*period≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    electionAVSourceBlockRingFactors bound level period
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level,electionRationalCycleOne)
      (fun q=>electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted q))
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some (electionAVBlockOriginalGraphRingFactors bound level period) := by
  by_cases one:period=1
  · subst period
    simp only [electionAVSourceBlockRingFactors,ite_true,electionAVBlockOriginalGraphRingFactors,
      electionAVSignedXOriginalSource,ite_eq_right (show level≠1 by omega),
      election_AV_unrestricted_ALL_levels_ENTIRE_higher_actual_promoted_GRAPH_ports_ARE_same_projected_ports bound level higher]
  · have indexHigher:1<level*period:=Nat.lt_of_lt_of_le higher (Nat.le_mul_of_pos_right level positive)
    have indexPositive:0<level*period:=by omega
    obtain ⟨actual,present⟩:=(domain (level*period)).mpr ⟨indexPositive,within⟩
    have read:electionAVOriginalGraphPortStore bound native (level*period)=
        some (electionAVOriginalGraphPortFields bound (level*period) actual.iterations actual.stable):=by
      rw [electionAVOriginalGraphPortStore,present];rfl
    have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound (level*period) indexPositive within
    rw [electionAVSourceBlockRingFactors,ite_eq_right one,xRead,read]
    simp only [electionAVBlockOriginalGraphRingFactors,ite_eq_right one,electionAVSignedXOriginalSource,
      ite_eq_right (show level*period≠1 by omega),
      election_AV_unrestricted_ALL_levels_ENTIRE_higher_actual_promoted_GRAPH_ports_ARE_same_projected_ports bound (level*period) indexHigher]
    rfl

theorem election_AV_unrestricted_ring_ENTIRE_actual_higher_LEVEL_complete_OUTER_IS_exact_original_GRAPH_trace
    (bound level : Nat) (higher : 1<level)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (initial : ElectionAVSourceCycleDual) :
    ∀ steps,steps≤bound/level→electionAVSourceBlockRingOuterRun bound level
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level,electionRationalCycleOne)
      (fun q=>electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted q))
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native) steps initial=
        some (electionAVBlockOriginalGraphRingTraceRun bound level steps initial) := by
  intro steps
  induction steps with
  | zero=>intro _;rfl
  | succ steps ih=>
    intro within
    have reached:level*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (show 0<level by omega)).mp within
    rw [electionAVSourceBlockRingOuterRun,ih (by omega),
      election_AV_unrestricted_ring_ENTIRE_actual_higher_LEVEL_factors_ARE_exact_same_original_GRAPH_factors bound level (steps+1) higher (by omega) reached native domain]
    rfl

theorem election_AV_unrestricted_ring_ENTIRE_complete_actual_SOURCE_CALLER_ALL_legal_LEVELS_BOTH_original_R_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ result,electionAVSourceBlockRingCaller bound level
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result ∧
      ElectionAVUnrestrictedRootedDualModels bound level result
        (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  by_cases one:level=1
  · subst level
    exact election_AV_unrestricted_ring_ENTIRE_complete_actual_SOURCE_CALLER_BOTH_original_R_sources bound (by omega) native domain
  · have higher:1<level:=by omega
    obtain ⟨actual,present⟩:=(domain level).mpr ⟨positive,within⟩
    have read:electionAVOriginalGraphPortStore bound native level=some (electionAVOriginalGraphPortFields bound level actual.iterations actual.stable):=by
      rw [electionAVOriginalGraphPortStore,present];rfl
    have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
    have outer:=election_AV_unrestricted_ring_ENTIRE_actual_higher_LEVEL_complete_OUTER_IS_exact_original_GRAPH_trace bound level higher native domain ([],[]) (bound/level) (Nat.le_refl _)
    have model:=election_ring_production_POINTED_ENTIRE_complete_actual_original_GRAPH_TRACE_BOTH_columns_ARE_genuine_original_GRAPH_SPECIFICATIONS_ALL_WORDS bound level positive within
    refine ⟨electionAVBlockOriginalGraphRingTrace bound level,?_,?_⟩
    · rw [electionAVSourceBlockRingCaller,xRead,read]
      simpa only [Bind.bind,Pure.pure,Option.bind,electionAVOriginalGraphPortFields,electionAVBlockOriginalGraphRingTrace] using outer
    · constructor
      · intro observe
        exact (model.1 observe).trans (by
          rw [electionRMTRingGenuineRootedLevelSource,
            election_AV_unrestricted_ALL_levels_ENTIRE_pONE_restriction_after_Adams_above_ONE_IS_literal_identity bound level higher]
          rfl)
      · intro observe
        exact (model.2 observe).trans (by
          rw [electionRMTRingGenuineRootedLevelSource,
            election_AV_unrestricted_ALL_levels_ENTIRE_pONE_restriction_after_Adams_above_ONE_IS_literal_identity bound level higher]
          rfl)


theorem election_AV_unrestricted_ring_ENTIRE_complete_actual_BLOCK_ALL_legal_LEVELS_BOTH_original_R_BODY_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound level result.ring
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨actual,present⟩:=(domain level).mpr ⟨positive,within⟩
  have read:electionAVOriginalGraphPortStore bound native level=some (electionAVOriginalGraphPortFields bound level actual.iterations actual.stable):=by
    rw [electionAVOriginalGraphPortStore,present];rfl
  have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
  obtain ⟨hc,hd,hp,two,ring,_,_,_,_,ringDone,literal⟩:=election_block_source_ENTIRE_successful_COMPLETE_level_HAS_all_actual_schedule_witnesses_and_literal_FIVE_outputs
    bound level _ _ _ _ xRead read result done
  have caller:electionAVSourceBlockRingCaller bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some ring:=by
    rw [electionAVSourceBlockRingCaller,xRead,read]
    exact ringDone
  obtain ⟨counted,cDone,meaning⟩:=election_AV_unrestricted_ring_ENTIRE_complete_actual_SOURCE_CALLER_ALL_legal_LEVELS_BOTH_original_R_sources bound level positive within native domain
  have same:ring=counted:=Option.some.inj (caller.symm.trans cDone)
  rw [literal]
  exact same.symm ▸ meaning

theorem election_AV_unrestricted_total_ENTIRE_complete_actual_SOURCE_ALL_legal_LEVELS_BOTH_original_B_BODY_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound level result.total (electionBOriginalLiteralBareTotalBodyDual bound) := by
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  obtain ⟨fields,read⟩:=(sourceDomain level).mpr ⟨positive,within⟩
  have readX:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
  have total:=election_block_source_ENTIRE_successful_COMPLETE_level_actual_total_IS_actual_link_PLUS_ring_PLUS_M_MINUS_RM bound level _ _ _ fields readX read result done
  have link:=election_AV_unrestricted_rooted_ENTIRE_actual_COMPLETE_source_LINK_BOTH_original_BODY_columns bound level positive within _ sourceDomain result done
  have ring:=election_AV_unrestricted_ring_ENTIRE_complete_actual_BLOCK_ALL_legal_LEVELS_BOTH_original_R_BODY_sources bound level positive within native domain result done
  have multiedge:=election_AV_unrestricted_M_ENTIRE_complete_actual_SOURCE_level_BOTH_original_M_BODY_sources bound level positive within native domain result done
  have incidence:=election_AV_unrestricted_incidence_ENTIRE_complete_actual_SOURCE_level_BOTH_original_RM_BODY_sources bound level positive within native domain result done
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive
  rw [total]
  exact ops.add _ _ _ _ link (.cons ring (.cons multiedge (.cons (ops.scale _ _ incidence (-1)) .nil)))


/-- SAME complete actual raw scalar BLOCK caller: BOTH retained output
rosters at EVERY legal level have the genuine WHOLE original B/B-prime
Adams coefficients. All network fields, ring tails and physical graph
counts are derived; no higher output value is supplied as a premise. -/
theorem election_AV_unrestricted_ALL_levels_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_Adams_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ level result,out level=some result→∃ _positive : 0<level,∀ pointed n,n≤bound→
        rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n=
          electionAVCycleDegreeSeries (electionRationalCycleAdams bound (electionBOriginalWholeTotalSource pointed bound) level) n := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  refine ⟨out,rawDone,nOut,columns,?_⟩
  intro level result present
  have limits:=(nOut level).mp ⟨result,present⟩
  have related:=models level
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected level with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun level counted found
    have total:=election_AV_unrestricted_total_ENTIRE_complete_actual_SOURCE_ALL_legal_LEVELS_BOTH_original_B_BODY_sources
      bound level limits.1 limits.2 native nDomain counted called
    refine ⟨limits.1,?_⟩
    intro pointed n within
    have nativeRead:=related.2.2.2.2 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.total) n=
        electionAVCycleDegreeSeries (electionRationalCycleAdams bound (electionBOriginalWholeTotalSource pointed bound) level) n:=by
      cases pointed with
      | false=>exact total.1 _
      | true=>exact total.2 _
    have read:electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.total)) n=
        Sum.inr (rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n):=by
      cases pointed <;> exact election_AV_numeric_dispatch_ENTIRE_read _ _
    exact Sum.inr.inj (read.symm.trans (nativeRead.trans (congrArg Sum.inr sourceRead)))

/-- The actual returned B/B-prime arrays retain every zero/nonmultiple
coefficient, with exact n/d reading and the SAME complete original
whole graph SOURCE. The level roster is the actual caller domain. -/
theorem election_AV_unrestricted_ALL_levels_ENTIRE_actual_WHOLE_raw_B_Bprime_coefficient_IS_divisible_degree_read_of_same_original_SOURCE
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∀ pointed n,n≤bound→
        rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n=
          if level∣n then electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) (n/level) else 0 := by
  dsimp only
  obtain ⟨out,done,domain,columns,getters⟩:=
    election_AV_unrestricted_ALL_levels_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_Adams_getters env bound
  refine ⟨out,done,domain,?_⟩
  intro level result present pointed n within
  obtain ⟨positive,values⟩:=getters level result present
  exact (values pointed n within).trans
    (election_AV_xk_projection_ENTIRE_literal_Adams_ALL_degree_coefficients bound level positive _ n within)

end


section
open Classical

theorem election_AV_public_scalar_ENTIRE_actual_raw_BLOCK_returned_TOTAL_arrays_HAVE_exact_input_width
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (rooted : RationalPolynomial)
    (source : ElectionRationalCycleTable) (model : RationalPolynomialModels bound rooted (electionAVCycleDegreeSeries source))
    (positive : ElectionRationalCycleMinimumDegree 1 source)
    (out : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual)
    (done : electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out))
    (level : Nat) (result : ElectionAVBlockTermValues ElectionAVSourcePolynomialDual) (present : out level=some result) (pointed : Bool) :
    (electionAVSourceDualColumn pointed result.total).length=bound+1 := by
  obtain ⟨native,expected,nDone,sDone,models,nDomain,sDomain⟩:=
    election_AV_scalar_degree_ENTIRE_DEFAULT_complete_callers bound rooted source model positive
  have nonempty:rooted≠[]:=by intro empty;have width:=model.1;rw [empty,List.length_nil] at width;omega
  rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty,nDone] at done
  have stores:=Option.some.inj done
  have row:=congrArg (fun store=>store level) stores
  unfold electionAVRationalBlockStore at row
  rw [present] at row
  cases found:native level with
  | none=>rw [found] at row;cases row
  | some actual=>
    rw [found] at row
    have terms:=Option.some.inj row
    have lengths:=congrArg (fun item=>(electionAVSourceDualColumn pointed item.total).length) terms
    have same:(electionAVSourceDualColumn pointed actual.total).length=(electionAVSourceDualColumn pointed result.total).length:=by
      cases pointed <;> simpa only [electionAVRationalBlockTerms,electionAVRationalDual,electionAVSourceDualColumn,electionAVRationalArray,List.length_map] using lengths
    have related:=models level
    rw [found] at related
    cases sf:expected level with
    | none=>rw [sf] at related;cases related
    | some counted=>
      rw [sf] at related
      have width:(electionAVSourceDualColumn pointed actual.total).length=bound+1:=by
        cases pointed with
        | false=>exact related.2.2.2.2.1.1
        | true=>exact related.2.2.2.2.2.1
      exact same.symm.trans width

/-- Every actual retained B/B-prime array has its full coefficient
length and genuine original graph SOURCE model, at ALL legal levels. -/
theorem election_AV_public_scalar_ENTIRE_actual_raw_B_Bprime_arrays_ALL_legal_LEVELS_HAVE_complete_original_Adams_models
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∀ pointed,
        RationalPolynomialModels bound (electionAVSourceDualColumn pointed result.total)
          (electionAVCycleDegreeSeries (electionRationalCycleAdams bound (electionBOriginalWholeTotalSource pointed bound) level)) := by
  dsimp only
  obtain ⟨out,done,domain,columns,getters⟩:=
    election_AV_unrestricted_ALL_levels_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_Adams_getters env bound
  refine ⟨out,done,domain,?_⟩
  intro level result present pointed
  obtain ⟨positive,values⟩:=getters level result present
  exact ⟨election_AV_public_scalar_ENTIRE_actual_raw_BLOCK_returned_TOTAL_arrays_HAVE_exact_input_width env bound _ _
    (election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _)
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) out done level result present pointed,
    fun n within=>values pointed n within⟩

/-- Literal public h initialization and ascending k=1,...,N writes.
A missing actual bp[k] remains a failure; no default operand is inserted. -/
def electionAVPublicScalarExponentState (bound : Nat) (prime : Nat→Option RationalPolynomial) : Nat→Option RationalPolynomial
  | 0=>some (List.replicate (bound+1) 0)
  | steps+1=>do
    let h←electionAVPublicScalarExponentState bound prime steps
    let value←prime (steps+1)
    return electionAVSourcePolynomialAdd h [electionAVSourcePolynomialScale value (mkRat 1 (steps+1))]

theorem election_AV_public_scalar_ENTIRE_literal_h_LOOP_models_complete_sparse_MSET_exponent_ALL_partial_states
    (bound : Nat) (prime : Nat→Option RationalPolynomial) (table : ElectionRationalCycleTable)
    (inputs : ∀ level,0<level→level≤bound→∃ value,prime level=some value ∧
      RationalPolynomialModels bound value (electionAVCycleDegreeSeries (electionRationalCycleAdams bound table level))) :
    ∀ steps,steps≤bound→∃ h,electionAVPublicScalarExponentState bound prime steps=some h ∧
      RationalPolynomialModels bound h (electionAVCycleDegreeSeries (electionRationalCycleMsetExponentState bound table steps)) := by
  intro steps
  induction steps with
  | zero=>
    intro _
    refine ⟨List.replicate (bound+1) 0,rfl,?_⟩
    have zero:=rational_polynomial_zero_models bound
    exact ⟨zero.1,fun n within=>zero.2 n within⟩
  | succ steps ih=>
    intro within
    obtain ⟨h,done,model⟩:=ih (by omega)
    obtain ⟨value,present,operand⟩:=inputs (steps+1) (by omega) within
    have scaled:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound value _ operand (mkRat 1 (steps+1))
    refine ⟨electionAVSourcePolynomialAdd h [electionAVSourcePolynomialScale value (mkRat 1 (steps+1))],?_,?_⟩
    · rw [electionAVPublicScalarExponentState,done,present];rfl
    · exact election_AV_scalar_degree_ENTIRE_add bound _ _ _ _ model scaled


theorem election_AV_public_scalar_ENTIRE_literal_h_LOOP_schedule (bound : Nat)
    (prime : Nat→Option RationalPolynomial) (steps : Nat) :
    electionAVPublicScalarExponentState bound prime steps=
      (List.range steps).foldl (fun stored index=>do
        let h←stored
        let value←prime (index+1)
        return electionAVSourcePolynomialAdd h [electionAVSourcePolynomialScale value (mkRat 1 (index+1))])
        (some (List.replicate (bound+1) 0)) := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>rw [List.range_succ,List.foldl_append,←ih];rfl

/-- Exact public x initialization, retaining the literal skip at N=0. -/
def electionAVPublicScalarX (bound : Nat) : RationalPolynomial :=
  if bound=0 then List.replicate (bound+1) 0 else (List.replicate (bound+1) 0).set 1 1

theorem election_AV_public_scalar_ENTIRE_literal_X_initialization_models_original_X (bound : Nat) :
    RationalPolynomialModels bound (electionAVPublicScalarX bound) (electionAVCycleDegreeSeries electionRationalCycleX) := by
  have zero:∀ k j,rationalPolynomialRead (List.replicate k (0:Rat)) j=0:=by
    intro k
    induction k with
    | zero=>intro j;rfl
    | succ k ih=>intro j;cases j with | zero=>rfl | succ j=>exact ih j
  have coefficient:∀ n,electionAVCycleDegreeSeries electionRationalCycleX n=(if n=1 then 1 else 0):=by
    intro n
    change 1*(if 1=n then 1 else 0)+0=(if n=1 then 1 else 0)
    rw [Rat.one_mul,Rat.add_zero]
    simp only [eq_comm]
  cases bound with
  | zero=>
    refine ⟨rfl,?_⟩
    intro n within
    have same:n=0:=by omega
    subst n;rw [coefficient];rfl
  | succ bound=>
    rw [electionAVPublicScalarX,ite_eq_right (Nat.succ_ne_zero bound)]
    change RationalPolynomialModels (bound+1) (0::1::List.replicate bound 0) _
    refine ⟨?_,?_⟩
    · simp only [List.length_cons,List.length_replicate]
    · intro n within
      cases n with
      | zero=>rw [coefficient];rfl
      | succ n=>cases n with
        | zero=>rw [coefficient];rfl
        | succ n=>rw [coefficient,ite_eq_right (by omega : n+1+1≠1)];exact zero bound n

/-- The SAME actual raw caller supplies EVERY bp[k] operand. All reads,
zero initialization and scalar EXP cells are joined to the proved
literal sparse MSET/F(C) identity, not to an assumed fixed input. -/
theorem election_AV_public_scalar_ENTIRE_actual_raw_Bprime_h_LOOP_and_STORED_VECTOR_EXP_count_original_F_C
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out h,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      electionAVPublicScalarExponentState bound (electionAVBlockOutputColumn true out) bound=some h ∧
      RationalPolynomialModels bound (electionAVSourcePolynomialExp h) (electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult bound)) := by
  dsimp only
  obtain ⟨out,done,domain,models⟩:=election_AV_public_scalar_ENTIRE_actual_raw_B_Bprime_arrays_ALL_legal_LEVELS_HAVE_complete_original_Adams_models env bound
  have inputs:∀ level,0<level→level≤bound→∃ value,electionAVBlockOutputColumn true out level=some value ∧
      RationalPolynomialModels bound value (electionAVCycleDegreeSeries (electionRationalCycleAdams bound (electionBOriginalWholeTotalSource true bound) level)):=by
    intro level positive within
    obtain ⟨result,present⟩:=(domain level).mpr ⟨positive,within⟩
    exact ⟨result.total.snd,by rw [electionAVBlockOutputColumn,present];rfl,models level result present true⟩
  obtain ⟨h,hDone,hModel⟩:=election_AV_public_scalar_ENTIRE_literal_h_LOOP_models_complete_sparse_MSET_exponent_ALL_partial_states bound _ _ inputs bound (Nat.le_refl _)
  have expModel:=election_AV_exp_projection_ENTIRE_literal_STORED_VECTOR_EXP_models_FULL_sparse_SOURCE bound h _ hModel
    (election_rational_cycle_ENTIRE_mset_exponent_positive bound _ (election_AV_rooted_SET_ENTIRE_actual_WHOLE_Bprime_SOURCE_minimum_degree_ONE bound) bound)
  refine ⟨out,h,done,domain,hDone,expModel.1,?_⟩
  intro n within
  exact (expModel.2 n within).trans
    (election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_EVERY_observation bound (fun word=>if word.sum=n then 1 else 0))

theorem election_AV_public_scalar_ENTIRE_original_F_C_scalar_degree_is_independent_of_containing_cutoff
    (first second n : Nat) (left : n≤first) (right : n≤second) :
    electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult first) n=
      electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult second) n :=
  (election_AV_rooted_SET_ENTIRE_actual_literal_F_C_scalar_DEGREE_getter_IS_complete_normalized_cycle_CLASS_Bprime_return_census first n left).trans
    (election_AV_rooted_SET_ENTIRE_actual_literal_F_C_scalar_DEGREE_getter_IS_complete_normalized_cycle_CLASS_Bprime_return_census second n right).symm

theorem election_AV_public_scalar_ENTIRE_literal_X_MUL_original_sparse_SOURCE_degree_shift
    (bound n : Nat) (within : n≤bound) (table : ElectionRationalCycleTable) :
    electionAVCycleDegreeSeries (electionRationalCycleMul bound electionRationalCycleX table) n=
      if n=0 then 0 else electionAVCycleDegreeSeries table (n-1) := by
  rw [election_AV_projection_ENTIRE_MUL_ALL_original_degree_coefficients bound n within,
    election_AV_projection_ENTIRE_Cauchy_ALL_original_sparse_pairs]
  change 1*electionRationalCycleObservation table
    (fun word=>if 1+word.sum=n then 1 else 0)+0=_
  rw [Rat.one_mul,Rat.add_zero]
  by_cases zero:n=0
  · subst n
    rw [ite_eq_left rfl]
    have tests:(fun word : List Nat=>if 1+word.sum=0 then (1:Rat) else 0)=(fun _=>0):=by
      funext word
      rw [ite_eq_right (by omega)]
    rw [tests,election_rational_cycle_ENTIRE_observation_zero]
  · rw [ite_eq_right zero]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    have same:1+word.sum=n↔word.sum=n-1:=by omega
    simp only [same]


/-- Literal x*EXP(h) returns the SAME genuine original A vector.
The source's actual N-minus-one ROOTED cutoff is retained and proved
compatible; this theorem is a genuine one-step fixed-point certificate,
not the still-required public iteration/stabilization proof. -/
theorem election_AV_public_scalar_ENTIRE_actual_raw_Bprime_h_EXP_X_step_FIXES_genuine_original_A_INPUT
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out h,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      electionAVPublicScalarExponentState bound (electionAVBlockOutputColumn true out) bound=some h ∧
      electionAVSourcePolynomialMul (electionAVPublicScalarX bound) (electionAVSourcePolynomialExp h)=rooted := by
  dsimp only
  obtain ⟨out,h,done,domain,hDone,expModel⟩:=election_AV_public_scalar_ENTIRE_actual_raw_Bprime_h_LOOP_and_STORED_VECTOR_EXP_count_original_F_C env bound
  have xModel:=election_AV_public_scalar_ENTIRE_literal_X_initialization_models_original_X bound
  have product:=election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ xModel expModel
  have original:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound (electionBlockTreeActualRootedArticulationSource bound)
  have cells:∀ n,n≤bound→rationalPolynomialRead (electionAVSourcePolynomialMul (electionAVPublicScalarX bound) (electionAVSourcePolynomialExp h)) n=
      electionAVCycleDegreeSeries (electionBlockTreeActualRootedArticulationSource bound) n:=by
    intro n within
    rw [product.2 n within,election_AV_public_scalar_ENTIRE_literal_X_MUL_original_sparse_SOURCE_degree_shift bound n within,
      election_AV_rooted_SET_ENTIRE_actual_genuine_rooted_A_scalar_input_IS_literal_X_shift_of_SAME_F_C_SOURCE bound n within]
    by_cases zero:n=0
    · rw [ite_eq_left zero,ite_eq_left zero]
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact election_AV_public_scalar_ENTIRE_original_F_C_scalar_degree_is_independent_of_containing_cutoff bound (bound-1) (n-1) (by omega) (by omega)
  refine ⟨out,h,done,domain,hDone,?_⟩
  apply List.ext_getElem (product.1.trans original.1.symm)
  intro i left right
  have within:i≤bound:=by have width:=product.1;omega
  have same:=(cells i within).trans (original.2 i within).symm
  rw [rationalPolynomialRead,rationalPolynomialRead,←List.getElem_eq_getD (h:=left),←List.getElem_eq_getD (h:=right)] at same
  exact same


theorem election_AV_public_scalar_ENTIRE_rational_array_embedding_injective
    (first second : RationalPolynomial) (same : electionAVRationalArray first=electionAVRationalArray second) : first=second := by
  let decode:ElectionAVMixedArray→RationalPolynomial:=fun values=>values.map (fun value=>match value with | .inl _=>0 | .inr q=>q)
  have result:=congrArg decode same
  dsimp only [decode,electionAVRationalArray] at result
  simp only [List.map_map,Function.comp_def] at result
  change first.map id=second.map id at result
  simpa only [List.map_id] using result

theorem election_AV_public_scalar_ENTIRE_rational_block_terms_embedding_injective
    (first second : ElectionAVBlockTermValues ElectionAVSourcePolynomialDual)
    (same : electionAVRationalBlockTerms first=electionAVRationalBlockTerms second) : first=second := by
  have dual:∀ a b,electionAVRationalDual a=electionAVRationalDual b→a=b:=by
    intro a b equal
    exact Prod.ext
      (election_AV_public_scalar_ENTIRE_rational_array_embedding_injective _ _ (congrArg Prod.fst equal))
      (election_AV_public_scalar_ENTIRE_rational_array_embedding_injective _ _ (congrArg Prod.snd equal))
  have link:=dual first.link second.link (congrArg ElectionAVBlockTermValues.link same)
  have ring:=dual first.ring second.ring (congrArg ElectionAVBlockTermValues.ring same)
  have multiedge:=dual first.multiedge second.multiedge (congrArg ElectionAVBlockTermValues.multiedge same)
  have incidence:=dual first.incidence second.incidence (congrArg ElectionAVBlockTermValues.incidence same)
  have total:=dual first.total second.total (congrArg ElectionAVBlockTermValues.total same)
  cases first;cases second
  cases link;cases ring;cases multiedge;cases incidence;cases total
  rfl

theorem election_AV_public_scalar_ENTIRE_rational_block_store_embedding_injective
    (first second : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual)
    (same : electionAVRationalBlockStore first=electionAVRationalBlockStore second) : first=second := by
  funext level
  have row:=congrArg (fun store=>store level) same
  unfold electionAVRationalBlockStore at row
  cases a:first level with
  | none=>
    cases b:second level with
    | none=>rfl
    | some result=>rw [a,b] at row;cases row
  | some one=>
    cases b:second level with
    | none=>rw [a,b] at row;cases row
    | some two=>
      rw [a,b] at row
      exact congrArg some (election_AV_public_scalar_ENTIRE_rational_block_terms_embedding_injective one two (Option.some.inj row))

/-- The actual scalar public iteration body, from the real whole
BLOCK call through every h read/write and x*EXP(h) return. -/
def electionAVPublicScalarRootedStep (bound : Nat) (rooted : RationalPolynomial) : Option RationalPolynomial := do
  let out←electionAVPolynomialDefaultBlockLevels rooted
  let h←electionAVPublicScalarExponentState bound (electionAVBlockOutputColumn true out) bound
  return electionAVSourcePolynomialMul (electionAVPublicScalarX bound) (electionAVSourcePolynomialExp h)

/-- The ENTIRE literal scalar public iteration body fixes the genuine
original A vector. No block-output or exponent-input model is a premise.
Reaching this fixed point from the literal initial x remains required. -/
theorem election_AV_public_scalar_ENTIRE_literal_COMPLETE_raw_BLOCK_h_EXP_X_iteration_BODY_FIXES_genuine_original_A
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    electionAVPublicScalarRootedStep bound rooted=some rooted := by
  dsimp only
  let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
  obtain ⟨out,h,rawDone,domain,hDone,fixed⟩:=election_AV_public_scalar_ENTIRE_actual_raw_Bprime_h_EXP_X_step_FIXES_genuine_original_A_INPUT env bound
  have nonempty:rooted≠[]:=by
    intro empty
    have width:rooted.length=bound+1:=(election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _).1
    rw [empty,List.length_nil] at width
    omega
  rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty] at rawDone
  cases actual:electionAVPolynomialDefaultBlockLevels rooted with
  | none=>rw [actual] at rawDone;cases rawDone
  | some value=>
    rw [actual] at rawDone
    have same:=election_AV_public_scalar_ENTIRE_rational_block_store_embedding_injective value out (Option.some.inj rawDone)
    have done:electionAVPolynomialDefaultBlockLevels rooted=some out:=actual.trans (congrArg some same)
    rw [electionAVPublicScalarRootedStep,done]
    dsimp only [Bind.bind,Option.bind]
    rw [hDone]
    exact congrArg some fixed

end


section
open Classical

/-- Mathematical unrolling of the SAME literal snapshot and saved P/A
writes. It is used only to compare the actual early-exit return fields;
actual iteration counts and stable flags remain in the original driver. -/
def electionAVNetworkPolynomialUnrolledRun (bound level : Nat) (rooted x : RationalPolynomial)
    (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) : Nat→
      (ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→
      (ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→
      (ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual
  | 0,current,primitive,promoted=>{series:=current,primitive, promoted,iterations:=0,stable:=false}
  | fuel+1,current,_,_=>
    let next:=electionAVNetworkPolynomialSnapshot bound level rooted x current earlier
    let last:=electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel next.next next.primitive next.promoted
    {last with iterations:=last.iterations+1}

theorem election_AV_public_convergence_ENTIRE_unrolled_fixed_snapshot_preserves_ALL_S_dS_saved_P_A
    (bound level : Nat) (rooted x : RationalPolynomial) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial)
    (current : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (fixed : (electionAVNetworkPolynomialSnapshot bound level rooted x current earlier).next=current) :
    ∀ fuel,let snapshot:=electionAVNetworkPolynomialSnapshot bound level rooted x current earlier
      let result:=electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel current snapshot.primitive snapshot.promoted
      result.series=current ∧ result.primitive=snapshot.primitive ∧ result.promoted=snapshot.promoted := by
  intro fuel
  induction fuel with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih=>
    simpa only [electionAVNetworkPolynomialUnrolledRun,fixed] using ih

/-- EVERY actual driver, including unequal early-exit timing, returns
exactly the same complete S/dS/P/A fields as uniform snapshot unrolling.
No stability, grammar, graph count or successful stopping premise enters. -/
theorem election_AV_public_convergence_ENTIRE_actual_early_exit_NETWORK_fields_ARE_uniform_literal_unrolling
    (bound level : Nat) (rooted x : RationalPolynomial) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    ∀ fuel current primitive promoted,
      let actual:=electionAVNetworkPolynomialRun bound level rooted x earlier fuel current primitive promoted
      let uniform:=electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel current primitive promoted
      actual.series=uniform.series ∧ actual.primitive=uniform.primitive ∧ actual.promoted=uniform.promoted := by
  intro fuel
  induction fuel with
  | zero=>intro current primitive promoted;exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih=>
    intro current primitive promoted
    let next:=electionAVNetworkPolynomialSnapshot bound level rooted x current earlier
    cases stop:electionAVNetworkPolynomialStop next.next current with
    | false=>
      simp only [electionAVNetworkPolynomialRun,show electionAVNetworkPolynomialStop
        (electionAVNetworkPolynomialSnapshot bound level rooted x current earlier).next current=false from stop,
        Bool.false_eq_true,ite_false,electionAVNetworkPolynomialUnrolledRun]
      exact ih next.next next.primitive next.promoted
    | true=>
      have fixed:next.next=current:=funext
        ((election_AV_network_convergence_ENTIRE_actual_stop_IFF_ALL_eleven_dual_rows_equal next.next current).mp stop)
      have uniform:=election_AV_public_convergence_ENTIRE_unrolled_fixed_snapshot_preserves_ALL_S_dS_saved_P_A bound level rooted x earlier current fixed fuel
      simp only [electionAVNetworkPolynomialRun,show electionAVNetworkPolynomialStop
        (electionAVNetworkPolynomialSnapshot bound level rooted x current earlier).next current=true from stop,
        ite_true,electionAVNetworkPolynomialUnrolledRun]
      change next.next=(electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel next.next next.primitive next.promoted).series ∧
        next.primitive=(electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel next.next next.primitive next.promoted).primitive ∧
        next.promoted=(electionAVNetworkPolynomialUnrolledRun bound level rooted x earlier fuel next.next next.primitive next.promoted).promoted
      rw [fixed]
      exact ⟨uniform.1.symm,uniform.2.1.symm,uniform.2.2.symm⟩


theorem election_AV_public_convergence_ENTIRE_two_root_shapes_HAVE_exact_same_dual_operations
    (first last : RationalPolynomial) (width : first.length=last.length) :
    electionAVNetworkPolynomialDualOps first=electionAVNetworkPolynomialDualOps last := by
  have zero:electionAVSourcePolynomialZeroLike first=electionAVSourcePolynomialZeroLike last:=by
    rw [election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,
      election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,width]
  unfold electionAVNetworkPolynomialDualOps
  rw [zero]

theorem election_AV_public_convergence_ENTIRE_changed_ROOTED_and_EARLIER_inputs_preserve_actual_exponent_prefix
    (bound cut level : Nat) (firstRoot lastRoot first last : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (firstEarlier lastEarlier : Nat→RationalPolynomial)
    (same : ElectionAVNetworkPolynomialPrefix bound cut first last)
    (higher : ∀ d,ElectionAVNetworkPolynomialPrefix bound cut (firstEarlier d) (lastEarlier d)) :
    ∀ steps,ElectionAVNetworkPolynomialPrefix bound cut
      (electionAVNetworkPolynomialExponent firstRoot first firstEarlier level steps)
      (electionAVNetworkPolynomialExponent lastRoot last lastEarlier level steps) := by
  intro steps
  induction steps with
  | zero=>
    simp only [electionAVNetworkPolynomialExponent,
      election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,firstWidth,lastWidth]
    exact election_AV_network_convergence_ENTIRE_prefix_refl bound cut _ (by simp)
  | succ steps ih=>
    apply election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ ih
    apply ElectionAVNetworkRelatedLists.cons _ .nil
    apply election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ _ (mkRat 1 (steps+1))
    by_cases live:steps+1=1
    · simpa only [electionAVSourceMDSelectedOperand,ite_eq_left live] using same
    · simpa only [electionAVSourceMDSelectedOperand,ite_eq_right live] using higher (level*(steps+1))

/-- ALL actual snapshot outputs preserve an arbitrary common coefficient
prefix when the articulation/live/higher inputs change together. The
rooted vector is used with its actual width, not as a fixed-count oracle. -/
theorem election_AV_public_convergence_ENTIRE_changed_INPUT_actual_snapshot_ALL_four_families_preserve_prefix
    (bound cut level : Nat) (firstRoot lastRoot firstX lastX : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (xSame : ElectionAVNetworkPolynomialPrefix bound cut firstX lastX)
    (first last : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (firstEarlier lastEarlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial)
    (same : ∀ q,ElectionAVNetworkDualPrefix bound cut cut (first q) (last q))
    (higher : ∀ d q,ElectionAVNetworkPolynomialPrefix bound cut (firstEarlier d q) (lastEarlier d q)) :
    ElectionAVNetworkSnapshotModels (ElectionAVNetworkDualPrefix bound cut cut)
      (electionAVNetworkPolynomialSnapshot bound level firstRoot firstX first firstEarlier)
      (electionAVNetworkPolynomialSnapshot bound level lastRoot lastX last lastEarlier) := by
  have ops:ElectionAVNetworkDualOpsModels (electionAVNetworkPolynomialDualOps firstRoot) (electionAVNetworkPolynomialDualOps lastRoot)
      (ElectionAVNetworkDualPrefix bound cut cut):=by
    rw [←election_AV_public_convergence_ENTIRE_two_root_shapes_HAVE_exact_same_dual_operations firstRoot lastRoot (firstWidth.trans lastWidth.symm)]
    exact election_AV_network_convergence_ENTIRE_actual_dual_ops_preserve_TWO_prefixes bound cut cut firstRoot firstWidth (Nat.le_refl _)
  have exponent (q : ElectionOriginalElevenResidual):ElectionAVNetworkPolynomialPrefix bound cut
      (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent firstRoot (first q).fst (fun d=>firstEarlier d q) level (bound/level)))
      (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent lastRoot (last q).fst (fun d=>lastEarlier d q) level (bound/level))):=
    election_AV_network_convergence_ENTIRE_actual_EULER_EXP_preserves_prefix bound cut _ _
      (election_AV_public_convergence_ENTIRE_changed_ROOTED_and_EARLIER_inputs_preserve_actual_exponent_prefix
        bound cut level firstRoot lastRoot _ _ firstWidth lastWidth _ _ (same q).1 (fun d=>higher d q) (bound/level))
  have m (q : ElectionOriginalElevenResidual):ElectionAVNetworkDualPrefix bound cut cut
      (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent firstRoot (first q).fst (fun d=>firstEarlier d q) level (bound/level)),
        electionAVSourcePolynomialMul (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent firstRoot (first q).fst (fun d=>firstEarlier d q) level (bound/level))) (first q).snd)
      (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent lastRoot (last q).fst (fun d=>lastEarlier d q) level (bound/level)),
        electionAVSourcePolynomialMul (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent lastRoot (last q).fst (fun d=>lastEarlier d q) level (bound/level))) (last q).snd):=
    ⟨exponent q,election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ (exponent q) (same q).2⟩
  have one:ElectionAVNetworkPolynomialPrefix bound cut ((electionAVSourcePolynomialZeroLike firstRoot).set 0 1)
      ((electionAVSourcePolynomialZeroLike lastRoot).set 0 1):=by
    simp only [election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,firstWidth,lastWidth]
    exact election_AV_network_convergence_ENTIRE_prefix_refl bound cut _ (by simp)
  exact election_AV_network_snapshot_ENTIRE_derived_P_A_D_new_preserves_ALL_four_families ops
    _ _ _ _ _ _ first last ⟨xSame,one⟩ (m .c) (m .d) same

/-- Prefix relation on the returned mathematical arrays. Actual timing
metadata remains in each actual driver; differing inputs may stop earlier. -/
def ElectionAVNetworkPolynomialReturnedPrefix (bound cut : Nat)
    (first last : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) : Prop :=
  (∀ q,ElectionAVNetworkDualPrefix bound cut cut (first.series q) (last.series q)) ∧
  (∀ q,ElectionAVNetworkDualPrefix bound cut cut (first.primitive q) (last.primitive q)) ∧
  (∀ q,ElectionAVNetworkDualPrefix bound cut cut (first.promoted q) (last.promoted q))

theorem election_AV_public_convergence_ENTIRE_uniform_NETWORK_ALL_math_fields_preserve_changed_input_prefix
    (bound cut level : Nat) (firstRoot lastRoot firstX lastX : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (xSame : ElectionAVNetworkPolynomialPrefix bound cut firstX lastX)
    (firstEarlier lastEarlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial)
    (higher : ∀ d q,ElectionAVNetworkPolynomialPrefix bound cut (firstEarlier d q) (lastEarlier d q)) :
    ∀ fuel first last firstP lastP firstA lastA,
      (∀ q,ElectionAVNetworkDualPrefix bound cut cut (first q) (last q))→
      (∀ q,ElectionAVNetworkDualPrefix bound cut cut (firstP q) (lastP q))→
      (∀ q,ElectionAVNetworkDualPrefix bound cut cut (firstA q) (lastA q))→
      ElectionAVNetworkPolynomialReturnedPrefix bound cut
        (electionAVNetworkPolynomialUnrolledRun bound level firstRoot firstX firstEarlier fuel first firstP firstA)
        (electionAVNetworkPolynomialUnrolledRun bound level lastRoot lastX lastEarlier fuel last lastP lastA) := by
  intro fuel
  induction fuel with
  | zero=>intro first last firstP lastP firstA lastA series primitive promoted;exact ⟨series,primitive,promoted⟩
  | succ fuel ih=>
    intro first last firstP lastP firstA lastA series primitive promoted
    have snapshot:=election_AV_public_convergence_ENTIRE_changed_INPUT_actual_snapshot_ALL_four_families_preserve_prefix
      bound cut level firstRoot lastRoot firstX lastX firstWidth lastWidth xSame first last firstEarlier lastEarlier series higher
    exact ih _ _ _ _ _ _ snapshot.2.2.2 snapshot.1 snapshot.2.1

/-- COMPLETE actual N+3 driver, ALL eleven S/dS rows and saved P/A,
under CHANGED input prefixes and arbitrary different early stopping.
Iteration metadata is retained by the original actual drivers. -/
theorem election_AV_public_convergence_ENTIRE_actual_N_PLUS_THREE_NETWORK_level_ALL_outputs_preserve_changed_input_prefix
    (bound cut level : Nat) (firstRoot lastRoot firstX lastX : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (xSame : ElectionAVNetworkPolynomialPrefix bound cut firstX lastX)
    (firstEarlier lastEarlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial)
    (higher : ∀ d q,ElectionAVNetworkPolynomialPrefix bound cut (firstEarlier d q) (lastEarlier d q)) :
    ElectionAVNetworkPolynomialReturnedPrefix bound cut
      (electionAVNetworkPolynomialLevelLoop bound level firstRoot firstX firstEarlier)
      (electionAVNetworkPolynomialLevelLoop bound level lastRoot lastX lastEarlier) := by
  let firstZero:=fun _ : ElectionOriginalElevenResidual=>(electionAVNetworkPolynomialDualOps firstRoot).zero
  let lastZero:=fun _ : ElectionOriginalElevenResidual=>(electionAVNetworkPolynomialDualOps lastRoot).zero
  have zero:∀ q,ElectionAVNetworkDualPrefix bound cut cut (firstZero q) (lastZero q):=by
    intro q
    constructor
    all_goals simp only [firstZero,lastZero,electionAVNetworkPolynomialDualOps,
      election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,firstWidth,lastWidth]
    all_goals exact election_AV_network_convergence_ENTIRE_prefix_refl bound cut _ (by simp)
  have uniform:=election_AV_public_convergence_ENTIRE_uniform_NETWORK_ALL_math_fields_preserve_changed_input_prefix bound cut level
    firstRoot lastRoot firstX lastX firstWidth lastWidth xSame firstEarlier lastEarlier higher
    (bound+3) firstZero lastZero firstZero lastZero firstZero lastZero zero zero zero
  have first:=election_AV_public_convergence_ENTIRE_actual_early_exit_NETWORK_fields_ARE_uniform_literal_unrolling
    bound level firstRoot firstX firstEarlier (bound+3) firstZero firstZero firstZero
  have last:=election_AV_public_convergence_ENTIRE_actual_early_exit_NETWORK_fields_ARE_uniform_literal_unrolling
    bound level lastRoot lastX lastEarlier (bound+3) lastZero lastZero lastZero
  change ElectionAVNetworkPolynomialReturnedPrefix bound cut
    (electionAVNetworkPolynomialRun bound level firstRoot firstX firstEarlier (bound+3) firstZero firstZero firstZero)
    (electionAVNetworkPolynomialRun bound level lastRoot lastX lastEarlier (bound+3) lastZero lastZero lastZero)
  unfold ElectionAVNetworkPolynomialReturnedPrefix
  rw [first.1,first.2.1,first.2.2,last.1,last.2.1,last.2.2]
  exact uniform


theorem election_AV_public_convergence_ENTIRE_actual_Xk_preserves_changed_rooted_prefix
    (bound cut period : Nat) (positive : 0<period) (first last : RationalPolynomial)
    (same : ElectionAVNetworkPolynomialPrefix bound cut first last) :
    ElectionAVNetworkPolynomialPrefix bound cut (electionAVSourcePolynomialXk first period) (electionAVSourcePolynomialXk last period) := by
  have left:=election_AV_xk_source_ENTIRE_EVERY_stored_STATE_ALL_cells bound first same.1 period positive (bound/period+1) (Nat.le_refl _)
  have right:=election_AV_xk_source_ENTIRE_EVERY_stored_STATE_ALL_cells bound last same.2.1 period positive (bound/period+1) (Nat.le_refl _)
  unfold electionAVSourcePolynomialXk
  rw [same.1,same.2.1,Nat.add_sub_cancel]
  refine ⟨left.1,right.1,?_⟩
  intro n within below
  rw [left.2 n within,right.2 n within]
  by_cases hit:period∣n ∧ n/period<bound/period+1
  · rw [ite_eq_left hit,ite_eq_left hit]
    have lower:=Nat.div_le_self n period
    exact same.2.2 (n/period) (by omega) (by omega)
  · rw [ite_eq_right hit,ite_eq_right hit]

theorem election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read
    (bound : Nat) (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (level : Nat) (positive : 0<level) (within : level≤bound) :
    ((electionAVNetworkPolynomialXStock rooted none)[level]?).join=some (electionAVSourcePolynomialXk rooted level) := by
  cases level with
  | zero=>omega
  | succ level=>
    have small:level<bound:=by omega
    simp [electionAVNetworkPolynomialXStock,width,small]

/-- Same actual key domain, with every returned mathematical field
prefix compared and each driver's own iteration metadata retained. -/
def ElectionAVNetworkPolynomialStorePrefix (bound cut : Nat)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) : Prop :=
  ∀ level,match first level,last level with
    | none,none=>True
    | some a,some b=>ElectionAVNetworkPolynomialReturnedPrefix bound cut a b
    | _,_=>False

theorem election_AV_public_convergence_ENTIRE_actual_stored_series_reads_preserve_prefix
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∀ level q,ElectionAVNetworkPolynomialPrefix bound cut
      (electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps firstRoot).zero first level q).fst
      (electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps lastRoot).zero last level q).fst := by
  intro level q
  have row:=same level
  cases a:first level with
  | none=>
    cases b:last level with
    | none=>
      simp only [electionAVNetworkStoredSeries,a,b,electionAVNetworkPolynomialDualOps,
        election_AV_source_arithmetic_ENTIRE_zero_like_IS_actual_replicated_ZERO,firstWidth,lastWidth]
      exact election_AV_network_convergence_ENTIRE_prefix_refl bound cut _ (by simp)
    | some value=>rw [a,b] at row;cases row
  | some one=>
    cases b:last level with
    | none=>rw [a,b] at row;cases row
    | some two=>
      rw [a,b] at row
      simpa only [electionAVNetworkStoredSeries,a,b] using (row.1 q).1

theorem election_AV_public_convergence_ENTIRE_actual_level_write_preserves_store_prefix
    (bound cut level : Nat) (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (one two : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last)
    (values : ElectionAVNetworkPolynomialReturnedPrefix bound cut one two) :
    ElectionAVNetworkPolynomialStorePrefix bound cut
      (electionAVNetworkLevelStorePut first level one) (electionAVNetworkLevelStorePut last level two) := by
  intro key
  by_cases hit:key=level
  · simpa only [electionAVNetworkLevelStorePut,ite_eq_left hit] using values
  · simpa only [electionAVNetworkLevelStorePut,ite_eq_right hit] using same key

/-- ENTIRE descending native NETWORK execution under changed rooted
prefixes. Every real X lookup and higher SV read is derived; both
actual early-exit drivers and all physical store writes are retained. -/
theorem election_AV_public_convergence_ENTIRE_actual_descending_NETWORK_ALL_outputs_preserve_changed_input_prefix
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot) :
    ∀ remaining,remaining≤bound→∀ first last,
      ElectionAVNetworkPolynomialStorePrefix bound cut first last→
      ∃ one two,
        electionAVNetworkPolynomialOuterRun bound firstRoot (electionAVNetworkPolynomialXStock firstRoot none) remaining first=some one ∧
        electionAVNetworkPolynomialOuterRun bound lastRoot (electionAVNetworkPolynomialXStock lastRoot none) remaining last=some two ∧
        ElectionAVNetworkPolynomialStorePrefix bound cut one two := by
  intro remaining
  induction remaining with
  | zero=>intro _ first last same;exact ⟨first,last,rfl,rfl,same⟩
  | succ remaining ih=>
    intro within first last same
    have firstRead:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read
      bound firstRoot sameRoot.1 (remaining+1) (by omega) within
    have lastRead:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read
      bound lastRoot sameRoot.2.1 (remaining+1) (by omega) within
    let firstEarlier:=fun level q=>(electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps firstRoot).zero first level q).fst
    let lastEarlier:=fun level q=>(electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps lastRoot).zero last level q).fst
    let firstNext:=electionAVNetworkPolynomialLevelLoop bound (remaining+1) firstRoot (electionAVSourcePolynomialXk firstRoot (remaining+1)) firstEarlier
    let lastNext:=electionAVNetworkPolynomialLevelLoop bound (remaining+1) lastRoot (electionAVSourcePolynomialXk lastRoot (remaining+1)) lastEarlier
    have values:ElectionAVNetworkPolynomialReturnedPrefix bound cut firstNext lastNext:=
      election_AV_public_convergence_ENTIRE_actual_N_PLUS_THREE_NETWORK_level_ALL_outputs_preserve_changed_input_prefix
        bound cut (remaining+1) firstRoot lastRoot _ _ sameRoot.1 sameRoot.2.1
        (election_AV_public_convergence_ENTIRE_actual_Xk_preserves_changed_rooted_prefix bound cut (remaining+1) (by omega) firstRoot lastRoot sameRoot)
        firstEarlier lastEarlier (election_AV_public_convergence_ENTIRE_actual_stored_series_reads_preserve_prefix bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1 first last same)
    have updated:=election_AV_public_convergence_ENTIRE_actual_level_write_preserves_store_prefix bound cut (remaining+1) first last firstNext lastNext same values
    obtain ⟨one,two,firstDone,lastDone,result⟩:=ih (by omega) _ _ updated
    refine ⟨one,two,?_,?_,result⟩
    · rw [electionAVNetworkPolynomialOuterRun,firstRead]
      exact firstDone
    · rw [electionAVNetworkPolynomialOuterRun,lastRead]
      exact lastDone

/-- COMPLETE actual default NETWORK caller for arbitrary width-correct
rooted inputs agreeing on a prefix: SAME legal key domain, all eleven
S/dS rows and saved P/A at EVERY retained level agree on that prefix.
No zero constant, stability flag, grammar or graph-count model is assumed. -/
theorem election_AV_public_convergence_ENTIRE_COMPLETE_actual_default_NETWORK_callers_have_ALL_level_output_prefix_correspondence
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot) :
    ∃ first last,
      electionAVNetworkPolynomialLevels firstRoot none=some (electionAVNetworkPolynomialXStock firstRoot none,first) ∧
      electionAVNetworkPolynomialLevels lastRoot none=some (electionAVNetworkPolynomialXStock lastRoot none,last) ∧
      ElectionAVNetworkPolynomialStorePrefix bound cut first last := by
  have empty:ElectionAVNetworkPolynomialStorePrefix bound cut (fun _=>none) (fun _=>none):=fun _=>True.intro
  obtain ⟨first,last,firstDone,lastDone,same⟩:=election_AV_public_convergence_ENTIRE_actual_descending_NETWORK_ALL_outputs_preserve_changed_input_prefix
    bound cut firstRoot lastRoot sameRoot bound (Nat.le_refl _) _ _ empty
  refine ⟨first,last,?_,?_,same⟩
  · rw [electionAVNetworkPolynomialLevels,sameRoot.1,Nat.add_sub_cancel,firstDone];rfl
  · rw [electionAVNetworkPolynomialLevels,sameRoot.2.1,Nat.add_sub_cancel,lastDone];rfl

end


section
open Classical

theorem election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix
    (bound cut : Nat) (first last : RationalPolynomial)
    (firstWidth : first.length=bound+1) (lastWidth : last.length=bound+1) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkPolynomialDualOps first) (electionAVNetworkPolynomialDualOps last)
      (ElectionAVNetworkDualPrefix bound cut cut) := by
  rw [←election_AV_public_convergence_ENTIRE_two_root_shapes_HAVE_exact_same_dual_operations first last (firstWidth.trans lastWidth.symm)]
  exact election_AV_network_convergence_ENTIRE_actual_dual_ops_preserve_TWO_prefixes bound cut cut first firstWidth (Nat.le_refl _)

theorem election_AV_public_convergence_ENTIRE_actual_successful_NETWORK_outer_run_HAS_exact_completed_domain
    (bound : Nat) (rooted : RationalPolynomial) (stock : List (Option RationalPolynomial)) :
    ∀ remaining,remaining≤bound→∀ first last,
      ElectionAVNetworkLevelStoreDomain bound remaining first→
      electionAVNetworkPolynomialOuterRun bound rooted stock remaining first=some last→
      ElectionAVNetworkLevelStoreDomain bound 0 last := by
  intro remaining
  induction remaining with
  | zero=>intro _ first last domain done;cases done;exact domain
  | succ remaining ih=>
    intro within first last domain done
    rw [electionAVNetworkPolynomialOuterRun] at done
    cases read:(stock[remaining+1]?).join with
    | none=>simp only [read] at done;cases done
    | some x=>
      simp only [read] at done
      exact ih (by omega) _ last
        (election_AV_network_outer_ENTIRE_descending_write_has_exact_NEXT_domain bound remaining first _ within domain) done

theorem election_AV_public_convergence_ENTIRE_actual_completed_default_NETWORK_HAS_exact_legal_key_domain
    (bound : Nat) (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (done : electionAVNetworkPolynomialLevels rooted none=some (electionAVNetworkPolynomialXStock rooted none,native)) :
    ElectionAVNetworkLevelStoreDomain bound 0 native := by
  rw [electionAVNetworkPolynomialLevels,width,Nat.add_sub_cancel] at done
  cases run:electionAVNetworkPolynomialOuterRun bound rooted (electionAVNetworkPolynomialXStock rooted none) bound (fun _=>none) with
  | none=>rw [run] at done;cases done
  | some last=>
    simp only [run,Option.map_some,Option.some.injEq,Prod.mk.injEq] at done
    rcases done with ⟨_,rfl⟩
    exact election_AV_public_convergence_ENTIRE_actual_successful_NETWORK_outer_run_HAS_exact_completed_domain bound rooted _
      bound (Nat.le_refl _) _ _ (election_AV_network_outer_ENTIRE_empty_store_has_exact_initial_descending_domain bound) run

theorem election_AV_public_convergence_ENTIRE_changed_NETWORK_prefix_DERIVES_every_actual_completed_read
    (bound cut level : Nat) (positive : 0<level) (within : level≤bound)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∃ a b,first level=some a ∧ last level=some b ∧ ElectionAVNetworkPolynomialReturnedPrefix bound cut a b := by
  obtain ⟨a,read⟩:=(domain level).mpr ⟨positive,within⟩
  have related:=same level
  rw [read] at related
  cases found:last level with
  | none=>rw [found] at related;cases related
  | some b=>exact ⟨a,b,read,rfl,by simpa only [found] using related⟩

theorem election_AV_public_convergence_ENTIRE_changed_NETWORK_actual_BLOCK_operand_preserves_prefix
    (bound cut : Nat) (kind : ElectionAVBlockExponentKind)
    (first last : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual)
    (same : ElectionAVNetworkPolynomialReturnedPrefix bound cut first last) :
    ElectionAVNetworkPolynomialPrefix bound cut
      (electionAVPolynomialBlockExponentOperand kind first) (electionAVPolynomialBlockExponentOperand kind last) := by
  cases kind with
  | cc=>exact (same.1 .c).1
  | dd=>exact (same.1 .d).1
  | pair=>exact election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ (same.1 .c).1 (.cons (same.1 .d).1 .nil)

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_BLOCK_ALL_partial_exponents_preserve_prefix
    (bound cut level : Nat) (positive : 0<level) (kind : ElectionAVBlockExponentKind)
    (firstRoot lastRoot : RationalPolynomial) (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∀ steps,steps≤bound/electionAVBlockExponentStride level kind→∃ a b,
      electionAVPolynomialBlockExponentRun kind level firstRoot first steps=some a ∧
      electionAVPolynomialBlockExponentRun kind level lastRoot last steps=some b ∧
      ElectionAVNetworkPolynomialPrefix bound cut a b := by
  have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot firstWidth lastWidth
  have stridePositive:0<electionAVBlockExponentStride level kind:=by cases kind <;> simp only [electionAVBlockExponentStride] <;> omega
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨_,_,rfl,rfl,ops.zero.1⟩
  | succ steps ih=>
    intro within
    obtain ⟨a,b,firstDone,lastDone,related⟩:=ih (by omega)
    have reached:electionAVBlockExponentStride level kind*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le stridePositive).mp within
    obtain ⟨nf,lf,firstRead,lastRead,fields⟩:=election_AV_public_convergence_ENTIRE_changed_NETWORK_prefix_DERIVES_every_actual_completed_read bound cut _
      (Nat.mul_pos stridePositive (by omega)) reached first last domain same
    have operand:=election_AV_public_convergence_ENTIRE_changed_NETWORK_actual_BLOCK_operand_preserves_prefix bound cut kind nf lf fields
    have scaled:=election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ operand (electionAVBlockExponentWeight kind (steps+1))
    exact ⟨_,_,by rw [electionAVPolynomialBlockExponentRun,firstDone,firstRead];rfl,
      by rw [electionAVPolynomialBlockExponentRun,lastDone,lastRead];rfl,
      election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ related (.cons scaled .nil)⟩

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_guarded_two_level_preserves_prefix
    (bound cut level : Nat) (positive : 0<level)
    (firstRoot lastRoot : RationalPolynomial) (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∃ a b,electionAVPolynomialBlockTwoLevel bound level firstRoot (electionAVNetworkPolynomialXStock firstRoot none) first=some a ∧
      electionAVPolynomialBlockTwoLevel bound level lastRoot (electionAVNetworkPolynomialXStock lastRoot none) last=some b ∧
      ElectionAVNetworkPolynomialPrefix bound cut a.fst b.fst ∧ ElectionAVNetworkPolynomialPrefix bound cut a.snd b.snd := by
  by_cases within:2*level≤bound
  · obtain ⟨nf,lf,firstRead,lastRead,fields⟩:=election_AV_public_convergence_ENTIRE_changed_NETWORK_prefix_DERIVES_every_actual_completed_read bound cut _ (by omega) within first last domain same
    have firstX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound firstRoot sameRoot.1 (2*level) (by omega) within
    have lastX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound lastRoot sameRoot.2.1 (2*level) (by omega) within
    exact ⟨_,_,by rw [electionAVPolynomialBlockTwoLevel,ite_eq_left within,firstX,firstRead];rfl,
      by rw [electionAVPolynomialBlockTwoLevel,ite_eq_left within,lastX,lastRead];rfl,
      election_AV_public_convergence_ENTIRE_actual_Xk_preserves_changed_rooted_prefix bound cut (2*level) (by omega) firstRoot lastRoot sameRoot,
      election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ (fields.1 .c).1 (.cons (fields.1 .d).1 .nil)⟩
  · have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1
    exact ⟨_,_,by rw [electionAVPolynomialBlockTwoLevel,ite_eq_right within];rfl,by rw [electionAVPolynomialBlockTwoLevel,ite_eq_right within];rfl,ops.zero.1,ops.zero.1⟩

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_RING_factors_preserve_BOTH_column_prefixes
    (bound cut level period : Nat) (positive : 0<level) (periodPositive : 0<period) (within : period≤bound/level)
    (firstRoot lastRoot : RationalPolynomial) (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot)
    (xd yd : ElectionAVSourcePolynomialDual) (xSame : ElectionAVNetworkDualPrefix bound cut cut xd yd)
    (currentA lastA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (aSame : ∀ q,ElectionAVNetworkDualPrefix bound cut cut (currentA q) (lastA q))
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∃ a b,electionAVPolynomialBlockRingFactors firstRoot level period xd currentA (electionAVNetworkPolynomialXStock firstRoot none) first=some a ∧
      electionAVPolynomialBlockRingFactors lastRoot level period yd lastA (electionAVNetworkPolynomialXStock lastRoot none) last=some b ∧
      ElectionAVNetworkDualPrefix bound cut cut a.fst b.fst ∧ ElectionAVNetworkDualPrefix bound cut cut a.snd b.snd := by
  have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1
  by_cases one:period=1
  · subst period
    exact ⟨_,_,rfl,rfl,ops.mul _ _ _ _ xSame (aSame .c),ops.mul _ _ _ _ xSame (ops.add _ _ _ _ (aSame .rap) (.cons (aSame .e) .nil))⟩
  · have reached:level*period≤bound:=by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp within
    have timesPositive:=Nat.mul_pos positive periodPositive
    obtain ⟨nf,lf,firstRead,lastRead,fields⟩:=election_AV_public_convergence_ENTIRE_changed_NETWORK_prefix_DERIVES_every_actual_completed_read bound cut _ timesPositive reached first last domain same
    have firstX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound firstRoot sameRoot.1 (level*period) timesPositive reached
    have lastX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound lastRoot sameRoot.2.1 (level*period) timesPositive reached
    have xPrefix:=election_AV_public_convergence_ENTIRE_actual_Xk_preserves_changed_rooted_prefix bound cut (level*period) timesPositive firstRoot lastRoot sameRoot
    have sum:=election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ (fields.2.2 .rap).1 (.cons (fields.2.2 .e).1 .nil)
    exact ⟨_,_,by rw [electionAVPolynomialBlockRingFactors,ite_eq_right one,firstX,firstRead];rfl,
      by rw [electionAVPolynomialBlockRingFactors,ite_eq_right one,lastX,lastRead];rfl,
      ⟨election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ xPrefix (fields.2.2 .c).1,ops.zero.1⟩,
      ⟨election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ xPrefix sum,ops.zero.1⟩⟩

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_COMPLETE_RING_nested_loops_preserve_BOTH_column_prefixes
    (bound cut level : Nat) (positive : 0<level)
    (firstRoot lastRoot : RationalPolynomial) (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot)
    (xd yd : ElectionAVSourcePolynomialDual) (xSame : ElectionAVNetworkDualPrefix bound cut cut xd yd)
    (currentA lastA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (aSame : ∀ q,ElectionAVNetworkDualPrefix bound cut cut (currentA q) (lastA q))
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last)
    (initial final : ElectionAVSourcePolynomialDual) (initialSame : ElectionAVNetworkDualPrefix bound cut cut initial final) :
    ∀ steps,steps≤bound/level→∃ a b,
      electionAVPolynomialBlockRingOuterRun bound level firstRoot xd currentA (electionAVNetworkPolynomialXStock firstRoot none) first steps initial=some a ∧
      electionAVPolynomialBlockRingOuterRun bound level lastRoot yd lastA (electionAVNetworkPolynomialXStock lastRoot none) last steps final=some b ∧
      ElectionAVNetworkDualPrefix bound cut cut a b := by
  have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨initial,final,rfl,rfl,initialSame⟩
  | succ steps ih=>
    intro within
    obtain ⟨a,b,firstDone,lastDone,previous⟩:=ih (by omega)
    obtain ⟨f,g,firstFactors,lastFactors,emptySame,occupiedSame⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_RING_factors_preserve_BOTH_column_prefixes
      bound cut level (steps+1) positive (by omega) within firstRoot lastRoot sameRoot xd yd xSame currentA lastA aSame first last domain same
    have transfer:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ emptySame occupiedSame
    have result:=(election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace ops _ _ transfer (steps+1) a b previous (electionAVBlockRingTop bound level (steps+1))).2
    exact ⟨_,_,by rw [electionAVPolynomialBlockRingOuterRun,firstDone,firstFactors];rfl,
      by rw [electionAVPolynomialBlockRingOuterRun,lastDone,lastFactors];rfl,result⟩

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_pole_exchange_barPM_preserves_prefix
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (firstWidth : firstRoot.length=bound+1) (lastWidth : lastRoot.length=bound+1)
    (h g onepair lastpair : RationalPolynomial)
    (hSame : ElectionAVNetworkPolynomialPrefix bound cut h g)
    (pairSame : ElectionAVNetworkPolynomialPrefix bound cut onepair lastpair) :
    ElectionAVNetworkPolynomialPrefix bound cut
      (electionAVPolynomialBlockBarPM firstRoot h onepair) (electionAVPolynomialBlockBarPM lastRoot g lastpair) := by
  have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot firstWidth lastWidth
  exact election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _
    (election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ hSame 2)
    (.cons (election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ ops.one.1 (-2))
      (.cons (election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ pairSame (mkRat (-1) 2)) .nil))

/-- Every literal five-term BLOCK level, with both ordinary/pointed
columns, every actual lookup, three exponent/EXP loops and full nested
ring driver, transports a changed rooted input coefficient prefix. -/
theorem election_AV_public_convergence_ENTIRE_changed_input_actual_COMPLETE_BLOCK_level_ALL_five_terms_BOTH_columns_preserve_prefix
    (bound cut level : Nat) (positive : 0<level) (within : level≤bound)
    (firstRoot lastRoot : RationalPolynomial) (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∃ a b,electionAVPolynomialBlockLevel bound level firstRoot (electionAVNetworkPolynomialXStock firstRoot none) first=some a ∧
      electionAVPolynomialBlockLevel bound level lastRoot (electionAVNetworkPolynomialXStock lastRoot none) last=some b ∧
      ElectionAVBlockTermsModels (ElectionAVNetworkDualPrefix bound cut cut) a b := by
  have ops:=election_AV_public_convergence_ENTIRE_changed_rooted_shapes_dual_operations_preserve_prefix bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1
  have firstX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound firstRoot sameRoot.1 level positive within
  have lastX:=election_AV_public_convergence_ENTIRE_actual_default_X_stock_has_exact_reached_read bound lastRoot sameRoot.2.1 level positive within
  have xPrefix:=election_AV_public_convergence_ENTIRE_actual_Xk_preserves_changed_rooted_prefix bound cut level positive firstRoot lastRoot sameRoot
  obtain ⟨nf,lf,firstRead,lastRead,fields⟩:=election_AV_public_convergence_ENTIRE_changed_NETWORK_prefix_DERIVES_every_actual_completed_read bound cut level positive within first last domain same
  have xdSame:ElectionAVNetworkDualPrefix bound cut cut
      (electionAVSourcePolynomialXk firstRoot level,(electionAVSourcePolynomialZeroLike firstRoot).set 0 1)
      (electionAVSourcePolynomialXk lastRoot level,(electionAVSourcePolynomialZeroLike lastRoot).set 0 1):=⟨xPrefix,ops.one.1⟩
  obtain ⟨hc,gc,firstHC,lastHC,cSame⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_BLOCK_ALL_partial_exponents_preserve_prefix
    bound cut level positive .cc firstRoot lastRoot sameRoot.1 sameRoot.2.1 first last domain same (bound/level) (Nat.le_refl _)
  obtain ⟨hd,gd,firstHD,lastHD,dSame⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_BLOCK_ALL_partial_exponents_preserve_prefix
    bound cut level positive .dd firstRoot lastRoot sameRoot.1 sameRoot.2.1 first last domain same (bound/level) (Nat.le_refl _)
  obtain ⟨hp,gp,firstHP,lastHP,pairSame⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_BLOCK_ALL_partial_exponents_preserve_prefix
    bound cut level positive .pair firstRoot lastRoot sameRoot.1 sameRoot.2.1 first last domain same (bound/(2*level)) (Nat.le_refl _)
  have mcSame:=election_AV_network_convergence_ENTIRE_actual_EULER_EXP_preserves_prefix bound cut hc gc cSame
  have mdSame:=election_AV_network_convergence_ENTIRE_actual_EULER_EXP_preserves_prefix bound cut hd gd dSame
  have hSame:=election_AV_network_convergence_ENTIRE_actual_EULER_EXP_preserves_prefix bound cut hp gp pairSame
  obtain ⟨two,ltwo,firstTwo,lastTwo,twoSame,pairPrefix⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_guarded_two_level_preserves_prefix
    bound cut level positive firstRoot lastRoot sameRoot first last domain same
  have barSame:=election_AV_public_convergence_ENTIRE_changed_input_actual_pole_exchange_barPM_preserves_prefix
    bound cut firstRoot lastRoot sameRoot.1 sameRoot.2.1 _ _ _ _ hSame pairPrefix
  have exchangeSame:ElectionAVNetworkDualPrefix bound cut cut
      (electionAVSourcePolynomialMul two.fst (electionAVPolynomialBlockBarPM firstRoot (electionAVSourcePolynomialExp hp) two.snd),electionAVSourcePolynomialZeroLike firstRoot)
      (electionAVSourcePolynomialMul ltwo.fst (electionAVPolynomialBlockBarPM lastRoot (electionAVSourcePolynomialExp gp) ltwo.snd),electionAVSourcePolynomialZeroLike lastRoot):=
    ⟨election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ twoSame barSame,ops.zero.1⟩
  have cDualSame:ElectionAVNetworkDualPrefix bound cut cut
      (electionAVSourcePolynomialExp hc,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hc) (nf.series .c).snd)
      (electionAVSourcePolynomialExp gc,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp gc) (lf.series .c).snd):=
    ⟨mcSame,election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ mcSame (fields.1 .c).2⟩
  have dDualSame:ElectionAVNetworkDualPrefix bound cut cut
      (electionAVSourcePolynomialExp hd,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hd) (nf.series .d).snd)
      (electionAVSourcePolynomialExp gd,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp gd) (lf.series .d).snd):=
    ⟨mdSame,election_AV_network_convergence_ENTIRE_actual_MUL_preserves_prefix bound cut _ _ _ _ mdSame (fields.1 .d).2⟩
  obtain ⟨ring,lring,firstRing,lastRing,ringSame⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_COMPLETE_RING_nested_loops_preserve_BOTH_column_prefixes
    bound cut level positive firstRoot lastRoot sameRoot _ _ xdSame nf.promoted lf.promoted fields.2.2 first last domain same _ _ ops.zero (bound/level) (Nat.le_refl _)
  have twoPacket:ElectionAVNetworkDualPrefix bound cut cut
      (two.fst,electionAVSourcePolynomialZeroLike firstRoot) (ltwo.fst,electionAVSourcePolynomialZeroLike lastRoot):=⟨twoSame,ops.zero.1⟩
  have output:=election_AV_block_ENTIRE_actual_L_plus_R_plus_M_minus_RM_ALL_five_outputs_model_BOTH_WORD_columns ops
    _ _ _ _ _ ring _ _ _ _ _ lring nf.series nf.primitive lf.series lf.primitive
    xdSame twoPacket exchangeSame cDualSame dDualSame ringSame fields.1 fields.2.1
  refine ⟨_,_,?_,?_,output⟩
  · simp only [electionAVPolynomialBlockLevel,firstX,firstRead,firstHC,firstHD,firstHP,firstTwo,firstRing,Bind.bind,Option.bind,Pure.pure]
  · simp only [electionAVPolynomialBlockLevel,lastX,lastRead,lastHC,lastHD,lastHP,lastTwo,lastRing,Bind.bind,Option.bind,Pure.pure]

theorem election_AV_public_convergence_ENTIRE_changed_input_actual_DESCENDING_BLOCK_ALL_five_term_outputs_preserve_prefix
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot)
    (first last : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 first)
    (same : ElectionAVNetworkPolynomialStorePrefix bound cut first last) :
    ∀ steps,steps≤bound→∃ a b,
      electionAVPolynomialBlockLevelsRun bound firstRoot (electionAVNetworkPolynomialXStock firstRoot none) first steps=some a ∧
      electionAVPolynomialBlockLevelsRun bound lastRoot (electionAVNetworkPolynomialXStock lastRoot none) last steps=some b ∧
      ElectionAVBlockOutputModels (ElectionAVNetworkDualPrefix bound cut cut) a b ∧
      ElectionAVBlockOutputDomain bound (bound-steps) a ∧ ElectionAVBlockOutputDomain bound (bound-steps) b := by
  intro steps
  induction steps with
  | zero=>
    intro _
    have emptyDomain:ElectionAVBlockOutputDomain bound bound (fun _=>none (α:=ElectionAVBlockTermValues ElectionAVSourcePolynomialDual)):=by
      intro key
      constructor
      · rintro ⟨value,impossible⟩;cases impossible
      · intro impossible;omega
    exact ⟨_,_,rfl,rfl,(fun _=>True.intro),emptyDomain,emptyDomain⟩
  | succ steps ih=>
    intro within
    obtain ⟨a,b,firstDone,lastDone,related,firstDomain,lastDomain⟩:=ih (by omega)
    have positive:0<bound-steps:=by omega
    obtain ⟨nf,lf,firstLevel,lastLevel,fields⟩:=election_AV_public_convergence_ENTIRE_changed_input_actual_COMPLETE_BLOCK_level_ALL_five_terms_BOTH_columns_preserve_prefix
      bound cut (bound-steps) positive (Nat.sub_le _ _) firstRoot lastRoot sameRoot first last domain same
    refine ⟨_,_,?_,?_,election_AV_block_ENTIRE_descending_write_preserves_ALL_five_term_models a b related (bound-steps) nf lf fields,?_,?_⟩
    · rw [electionAVPolynomialBlockLevelsRun,firstDone,firstLevel];rfl
    · rw [electionAVPolynomialBlockLevelsRun,lastDone,lastLevel];rfl
    · have next:=election_AV_block_ENTIRE_descending_write_has_EXACT_updated_source_domain bound (bound-steps) positive (Nat.sub_le _ _) a firstDomain nf
      have count:bound-steps-1=bound-(steps+1):=by omega
      exact count ▸next
    · have next:=election_AV_block_ENTIRE_descending_write_has_EXACT_updated_source_domain bound (bound-steps) positive (Nat.sub_le _ _) b lastDomain lf
      have count:bound-steps-1=bound-(steps+1):=by omega
      exact count ▸next

/-- COMPLETE actual default BLOCK callers on different rooted inputs.
All native NETWORK operands are derived, all actual level calls succeed,
and all five terms/BOTH columns match below the original input cutoff
at EVERY key of both exact returned rosters. No grammar/count premise. -/
theorem election_AV_public_convergence_ENTIRE_COMPLETE_actual_default_BLOCK_callers_ALL_levels_five_terms_BOTH_columns_preserve_changed_input_prefix
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot) :
    ∃ first last,electionAVPolynomialDefaultBlockLevels firstRoot=some first ∧
      electionAVPolynomialDefaultBlockLevels lastRoot=some last ∧
      ElectionAVBlockOutputModels (ElectionAVNetworkDualPrefix bound cut cut) first last ∧
      ElectionAVBlockOutputDomain bound 0 first ∧ ElectionAVBlockOutputDomain bound 0 last := by
  obtain ⟨native,other,firstNetwork,lastNetwork,networkSame⟩:=
    election_AV_public_convergence_ENTIRE_COMPLETE_actual_default_NETWORK_callers_have_ALL_level_output_prefix_correspondence bound cut firstRoot lastRoot sameRoot
  have domain:=election_AV_public_convergence_ENTIRE_actual_completed_default_NETWORK_HAS_exact_legal_key_domain bound firstRoot sameRoot.1 native firstNetwork
  obtain ⟨first,last,firstDone,lastDone,related,firstDomain,lastDomain⟩:=
    election_AV_public_convergence_ENTIRE_changed_input_actual_DESCENDING_BLOCK_ALL_five_term_outputs_preserve_prefix
      bound cut firstRoot lastRoot sameRoot native other domain networkSame bound (Nat.le_refl _)
  refine ⟨first,last,?_,?_,related,?_,?_⟩
  · rw [electionAVPolynomialDefaultBlockLevels,firstNetwork]
    simpa only [Bind.bind,Option.bind,sameRoot.1,Nat.add_sub_cancel] using firstDone
  · rw [electionAVPolynomialDefaultBlockLevels,lastNetwork]
    simpa only [Bind.bind,Option.bind,sameRoot.2.1,Nat.add_sub_cancel] using lastDone
  · simpa only [Nat.sub_self] using firstDomain
  · simpa only [Nat.sub_self] using lastDomain

theorem election_AV_public_convergence_ENTIRE_changed_actual_Bprime_rosters_literal_h_ALL_partial_states_preserve_prefix
    (bound cut : Nat) (first last : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVBlockOutputDomain bound 0 first)
    (same : ElectionAVBlockOutputModels (ElectionAVNetworkDualPrefix bound cut cut) first last) :
    ∀ steps,steps≤bound→∃ a b,
      electionAVPublicScalarExponentState bound (electionAVBlockOutputColumn true first) steps=some a ∧
      electionAVPublicScalarExponentState bound (electionAVBlockOutputColumn true last) steps=some b ∧
      ElectionAVNetworkPolynomialPrefix bound cut a b := by
  intro steps
  induction steps with
  | zero=>
    intro _
    exact ⟨_,_,rfl,rfl,election_AV_network_convergence_ENTIRE_prefix_refl bound cut _ (List.length_replicate)⟩
  | succ steps ih=>
    intro within
    obtain ⟨a,b,firstDone,lastDone,hSame⟩:=ih (by omega)
    obtain ⟨nf,firstRead⟩:=(domain (steps+1)).mpr ⟨by omega,within⟩
    have related:=same (steps+1)
    rw [firstRead] at related
    cases lastRead:last (steps+1) with
    | none=>rw [lastRead] at related;cases related
    | some lf=>
      rw [lastRead] at related
      have firstColumn:electionAVBlockOutputColumn true first (steps+1)=some nf.total.snd:=by rw [electionAVBlockOutputColumn,firstRead];rfl
      have lastColumn:electionAVBlockOutputColumn true last (steps+1)=some lf.total.snd:=by rw [electionAVBlockOutputColumn,lastRead];rfl
      have scaled:=election_AV_network_convergence_ENTIRE_actual_SCALE_preserves_prefix bound cut _ _ related.2.2.2.2.2 (mkRat 1 (steps+1))
      exact ⟨_,_,by rw [electionAVPublicScalarExponentState,firstDone,firstColumn];rfl,
        by rw [electionAVPublicScalarExponentState,lastDone,lastColumn];rfl,
        election_AV_network_convergence_ENTIRE_actual_ADD_preserves_prefix bound cut _ _ _ _ hSame (.cons scaled .nil)⟩

/-- The ENTIRE literal scalar step, not a conditional formula:
actual default BLOCK produces BOTH complete rosters and h reads them;
its stored EXP preserves the prefix and the final actual X product gains
one degree. Holds for arbitrary width-correct input coefficients. -/
theorem election_AV_public_convergence_ENTIRE_COMPLETE_actual_raw_BLOCK_h_EXP_X_STEP_gains_ONE_degree_for_changed_inputs
    (bound cut : Nat) (firstRoot lastRoot : RationalPolynomial)
    (sameRoot : ElectionAVNetworkPolynomialPrefix bound cut firstRoot lastRoot) :
    ∃ first last,electionAVPublicScalarRootedStep bound firstRoot=some first ∧
      electionAVPublicScalarRootedStep bound lastRoot=some last ∧
      ElectionAVNetworkPolynomialPrefix bound (cut+1) first last := by
  obtain ⟨out,other,firstBlock,lastBlock,blocks,domain,_⟩:=
    election_AV_public_convergence_ENTIRE_COMPLETE_actual_default_BLOCK_callers_ALL_levels_five_terms_BOTH_columns_preserve_changed_input_prefix
      bound cut firstRoot lastRoot sameRoot
  obtain ⟨h,g,firstH,lastH,hSame⟩:=
    election_AV_public_convergence_ENTIRE_changed_actual_Bprime_rosters_literal_h_ALL_partial_states_preserve_prefix bound cut out other domain blocks bound (Nat.le_refl _)
  have expSame:=election_AV_network_convergence_ENTIRE_actual_EULER_EXP_preserves_prefix bound cut h g hSame
  have xModel:=election_AV_public_scalar_ENTIRE_literal_X_initialization_models_original_X bound
  have xZero:rationalPolynomialRead (electionAVPublicScalarX bound) 0=0:=by
    cases bound with
    | zero=>rfl
    | succ bound=>rw [electionAVPublicScalarX,ite_eq_right (Nat.succ_ne_zero _)];rfl
  exact ⟨_,_,by rw [electionAVPublicScalarRootedStep,firstBlock];dsimp only [Bind.bind,Option.bind];rw [firstH];rfl,
    by rw [electionAVPublicScalarRootedStep,lastBlock];dsimp only [Bind.bind,Option.bind];rw [lastH];rfl,
    election_AV_network_convergence_ENTIRE_actual_X_MUL_gains_one_degree bound cut _ _ _ xModel.1 xZero expSame⟩

theorem election_AV_public_convergence_ENTIRE_literal_STEP_gains_ONE_degree_toward_SAME_genuine_original_A
    (env : ElectionAVLiteralGlobalEnvironment) (bound cut : Nat) (input : RationalPolynomial)
    (same : ElectionAVNetworkPolynomialPrefix bound cut input
      (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound))) :
    ∃ next,electionAVPublicScalarRootedStep bound input=some next ∧
      ElectionAVNetworkPolynomialPrefix bound (cut+1) next
        (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)) := by
  obtain ⟨next,last,done,lastDone,related⟩:=
    election_AV_public_convergence_ENTIRE_COMPLETE_actual_raw_BLOCK_h_EXP_X_STEP_gains_ONE_degree_for_changed_inputs bound cut _ _ same
  rw [election_AV_public_scalar_ENTIRE_literal_COMPLETE_raw_BLOCK_h_EXP_X_iteration_BODY_FIXES_genuine_original_A env bound] at lastDone
  have equal:=Option.some.inj lastDone
  rw [←equal] at related
  exact ⟨next,done,related⟩

theorem election_AV_public_convergence_ENTIRE_any_actual_width_correct_fixed_point_IS_SAME_genuine_original_A
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (input : RationalPolynomial) (width : input.length=bound+1)
    (fixed : electionAVPublicScalarRootedStep bound input=some input) :
    input=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound) := by
  have target:=(election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound (electionBlockTreeActualRootedArticulationSource bound)).1
  have prefixes:∀ cut,ElectionAVNetworkPolynomialPrefix bound cut input
      (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)):=by
    intro cut
    induction cut with
    | zero=>exact ⟨width,target,fun _ _ impossible=>by omega⟩
    | succ cut ih=>
      obtain ⟨next,done,related⟩:=election_AV_public_convergence_ENTIRE_literal_STEP_gains_ONE_degree_toward_SAME_genuine_original_A env bound cut input ih
      rw [fixed] at done
      have equal:=Option.some.inj done
      exact equal.symm ▸related
  exact election_AV_network_convergence_ENTIRE_full_vector_prefix_IS_actual_equality bound (bound+1) _ _ (Nat.le_refl _) (prefixes (bound+1))

/-- Literal public rooted loop: compute next first; the equal branch
breaks and retains the old rooted value; only the unequal branch writes
next before continuing. The original range N+2 supplies its fuel. -/
def electionAVPublicScalarRootedRun (bound : Nat) : Nat→RationalPolynomial→Option RationalPolynomial
  | 0,rooted=>some rooted
  | fuel+1,rooted=>do
    let next←electionAVPublicScalarRootedStep bound rooted
    if next=rooted then return rooted else electionAVPublicScalarRootedRun bound fuel next

def electionAVPublicScalarRootedProducer (bound : Nat) : Option RationalPolynomial :=
  electionAVPublicScalarRootedRun bound (bound+2) (electionAVPublicScalarX bound)

theorem election_AV_public_convergence_ENTIRE_literal_initial_X_agrees_with_genuine_A_below_degree_ONE
    (bound : Nat) :
    ElectionAVNetworkPolynomialPrefix bound 1 (electionAVPublicScalarX bound)
      (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)) := by
  have x:=election_AV_public_scalar_ENTIRE_literal_X_initialization_models_original_X bound
  have target:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound (electionBlockTreeActualRootedArticulationSource bound)
  have zero:=election_AV_network_convergence_ENTIRE_positive_source_has_ZERO_constant _
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  refine ⟨x.1,target.1,?_⟩
  intro n within below
  have same:n=0:=by omega
  subst n
  rw [x.2 0 (Nat.zero_le _),target.2 0 (Nat.zero_le _),zero]
  change (1:Rat)*0+0=0
  rw [Rat.mul_zero,Rat.add_zero]

/-- Every actual loop prefix succeeds. A premature equal branch is a
genuine fixed point and therefore already the original A vector; an
unequal branch executes the actual rooted assignment before recursion. -/
theorem election_AV_public_convergence_ENTIRE_actual_EARLY_EXIT_and_retained_ROOTED_assignment_gain_ALL_iteration_prefixes
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    ∀ fuel cut input,
      ElectionAVNetworkPolynomialPrefix bound cut input
        (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound))→
      ∃ final,electionAVPublicScalarRootedRun bound fuel input=some final ∧
        ElectionAVNetworkPolynomialPrefix bound (cut+fuel) final
          (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)) := by
  intro fuel
  induction fuel with
  | zero=>intro cut input related;exact ⟨input,rfl,by simpa only [Nat.add_zero] using related⟩
  | succ fuel ih=>
    intro cut input related
    obtain ⟨next,done,nextRelated⟩:=election_AV_public_convergence_ENTIRE_literal_STEP_gains_ONE_degree_toward_SAME_genuine_original_A env bound cut input related
    by_cases stopped:next=input
    · have fixed:electionAVPublicScalarRootedStep bound input=some input:=by simpa only [stopped] using done
      have same:=election_AV_public_convergence_ENTIRE_any_actual_width_correct_fixed_point_IS_SAME_genuine_original_A env bound input related.1 fixed
      refine ⟨input,?_,?_⟩
      · rw [electionAVPublicScalarRootedRun,done];dsimp only [Bind.bind,Option.bind];rw [ite_eq_left stopped];rfl
      · rw [←same]
        exact election_AV_network_convergence_ENTIRE_prefix_refl bound (cut+(fuel+1)) input related.1
    · obtain ⟨final,finish,result⟩:=ih (cut+1) next nextRelated
      refine ⟨final,?_,?_⟩
      · rw [electionAVPublicScalarRootedRun,done];dsimp only [Bind.bind,Option.bind];rw [ite_eq_right stopped];exact finish
      · have count:cut+(fuel+1)=(cut+1)+fuel:=by omega
        exact count.symm ▸result

/-- COMPLETE original literal rooted producer: actual initial x,
actual raw default NETWORK/BLOCK at every step, actual h/EXP/X, N+2
iterations, equality break and retained rooted assignment yield the
SAME genuine original A. No successful-call/model/fixed-point premise. -/
theorem election_AV_public_convergence_ENTIRE_literal_initial_X_actual_N_PLUS_TWO_ROOTED_producer_RETURNS_SAME_genuine_original_A
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let original:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    electionAVPublicScalarRootedProducer bound=some original ∧
      electionAVPublicScalarRootedStep bound original=some original := by
  dsimp only
  obtain ⟨final,done,related⟩:=
    election_AV_public_convergence_ENTIRE_actual_EARLY_EXIT_and_retained_ROOTED_assignment_gain_ALL_iteration_prefixes
      env bound (bound+2) 1 (electionAVPublicScalarX bound)
      (election_AV_public_convergence_ENTIRE_literal_initial_X_agrees_with_genuine_A_below_degree_ONE bound)
  have same:=election_AV_network_convergence_ENTIRE_full_vector_prefix_IS_actual_equality bound (1+(bound+2)) _ _ (by omega) related
  exact ⟨done.trans (congrArg some same),
    election_AV_public_scalar_ENTIRE_literal_COMPLETE_raw_BLOCK_h_EXP_X_iteration_BODY_FIXES_genuine_original_A env bound⟩

end


section
open Classical

/-- Derive a spanning parent tree from a connected finite physical graph
whose actual edges are all bridges. No tree or grammar premise is given. -/
theorem election_AV_block_dissymmetry_ENTIRE_finite_connected_actual_BRIDGES_derive_parent_tree_with_EXACT_support
    {V : Type} (vertices : FiniteListing V) (root : V) {E : V→V→Prop}
    (symmetric : ∀ a b,E a b→E b a) (loopless : ∀ a,¬E a a) (connected : Strong E)
    (bridge : ∀ a b,E a b→¬Reach (ElectionTreeEdgeDeleted E a b) a b) :
    ∃ tree : RootedParentTree V root,E=UndirectedSupport (TreeArc tree) := by
  let F:=fun a b=>E a b ∧ Reach (ElectionTreeEdgeDeleted E a b) b root
  have noOpposite:∀ a b,F a b→F b a→False:=by
    intro a b first second
    have left:=second.2
    rw [election_tree_fixed_point_ENTIRE_deleted_edge_orientation_independent E b a] at left
    have right:=election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric symmetric a b first.2
    exact bridge a b first.1 (reach_trans left right)
  have acyclicF:Acyclic F:=election_tree_fixed_point_ENTIRE_bridge_orientation_IS_acyclic symmetric loopless bridge (fun _ _ hit=>hit.1) noOpposite
  have available:∀ v,v≠root→∃ p,F v p:=by
    intro v different
    exact election_tree_fixed_point_ENTIRE_path_supplies_first_deleted_edge_suffix (connected v root) different
  let parent:V→V:=fun v=>if same:v=root then root else Classical.choose (available v same)
  have rootEq:parent root=root:=by simp only [parent,dite_eq_left rfl]
  have parentEdge:∀ v,v≠root→F v (parent v):=by
    intro v different
    simp only [parent,dite_eq_right different]
    exact Classical.choose_spec (available v different)
  have included:∀ a b,(b≠root ∧ a=parent b)→F b a:=by
    intro a b edge
    rw [edge.2]
    exact parentEdge b edge.1
  have acyclicTree:Acyclic (fun a b=>b≠root ∧ a=parent b):=by
    intro a b edge back
    exact acyclicF b a (included a b edge) (reach_reverse (reach_mono included back))
  have well:=finite_acyclic_wellFounded vertices.elements vertices.complete acyclicTree
  have flow:Flow (fun a b=>b≠root ∧ a=parent b) root:=by
    intro v
    induction v using well.induction with
    | h v ih=>
      by_cases same:v=root
      · subst v;exact .refl
      · exact .tail (ih (parent v) ⟨same,rfl⟩) ⟨same,rfl⟩
  let tree:RootedParentTree V root:={parent,root:=rootEq,acyclic:=acyclicTree,flow}
  have supportIncluded:∀ a b,UndirectedSupport (TreeArc tree) a b→E a b:=by
    intro a b edge
    rcases edge.2 with forward|backward
    · exact symmetric b a (included a b forward).1
    · exact (included b a backward).1
  have supportComplete:∀ a b,E a b→UndirectedSupport (TreeArc tree) a b:=by
    intro a b edge
    apply Classical.byContradiction
    intro missing
    apply bridge a b edge
    have path:=(election_rmt_tree_ENTIRE_parent_support_CONNECTED tree) a b
    apply reach_mono (fun u v hit=>?_) path
    refine ⟨supportIncluded u v hit,?_⟩
    intro pair
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact missing hit
    · exact missing ⟨Ne.symm hit.1,hit.2.symm⟩
  refine ⟨tree,?_⟩
  funext a b
  exact propext ⟨supportComplete a b,supportIncluded a b⟩

/-- Every original NONEMPTY strong graph supplies the exact parent-tree
support of its COMPLETE actual vertex/block incidence graph. -/
theorem election_AV_block_dissymmetry_ENTIRE_original_graph_derives_COMPLETE_actual_incidence_parent_tree
    {V : Type} (vertices : FiniteListing V) (root : V) {E : V→V→Prop} (strong : Strong E) :
    ∃ tree : RootedParentTree (ElectionActualBlockCutNode E) (Sum.inl root),
      ElectionActualBlockCutEdge E=UndirectedSupport (TreeArc tree) := by
  have symmetric:∀ a b,ElectionActualBlockCutEdge E a b→ElectionActualBlockCutEdge E b a:=by
    intro a b
    cases a <;> cases b <;> exact id
  have loopless:∀ a,¬ElectionActualBlockCutEdge E a a:=by intro a;cases a <;> exact id
  exact election_AV_block_dissymmetry_ENTIRE_finite_connected_actual_BRIDGES_derive_parent_tree_with_EXACT_support
    (electionActualBlockCutNodeListing vertices E) (Sum.inl root) symmetric loopless
    (election_block_cut_ENTIRE_actual_incidence_graph_CONNECTED vertices strong)
    (election_block_cut_fixed_point_ENTIRE_actual_incidence_GENERIC_bridge strong)

noncomputable def electionAVActualProperSupportBlockListing {V : Type} (vertices : FiniteListing V) (E : V→V→Prop) :
    FiniteListing (ElectionActualProperSupportBlock E) :=
  subtypeListing (predicateListing vertices.elements vertices.complete)
    (fun B=>SupportBlock E B ∧ ∃ a b,B a ∧ B b ∧ a≠b)

abbrev ElectionAVActualFixedBlockCutIncidence {V : Type} (E : V→V→Prop)
    (labels : LabelIso V V) (invariant : PermutationInvariant labels E) :=
  {pair : V×ElectionActualProperSupportBlock E // pair.snd.val pair.fst ∧ labels.forward pair.fst=pair.fst ∧
    (electionActualProperSupportBlockPermutation labels invariant).forward pair.snd=pair.snd}

noncomputable def electionAVActualFixedBlockCutIncidenceListing {V : Type} (vertices : FiniteListing V) (E : V→V→Prop)
    (labels : LabelIso V V) (invariant : PermutationInvariant labels E) :
    FiniteListing (ElectionAVActualFixedBlockCutIncidence E labels invariant) :=
  subtypeListing (productListing vertices (electionAVActualProperSupportBlockListing vertices E))
    (fun pair=>pair.snd.val pair.fst ∧ labels.forward pair.fst=pair.fst ∧
      (electionActualProperSupportBlockPermutation labels invariant).forward pair.snd=pair.snd)

/-- BOTH inverse maps identify EVERY auxiliary fixed parent edge with
one actual fixed physical vertex/block incidence. The original endpoints
are retained, and the arbitrary reference root is not counted. -/
theorem election_AV_block_dissymmetry_ENTIRE_ALL_fixed_parent_edges_and_actual_physical_incidences_HAVE_BOTH_inverse_maps
    {V : Type} (root : V) {E : V→V→Prop} (labels : LabelIso V V) (invariant : PermutationInvariant labels E)
    (tree : RootedParentTree (ElectionActualBlockCutNode E) (Sum.inl root))
    (support : ElectionActualBlockCutEdge E=UndirectedSupport (TreeArc tree)) :
    Nonempty (LabelIso
      {v : ElectionActualBlockCutNode E // ElectionRMTTreeFixedParentEdge tree (electionActualBlockCutPermutation labels invariant).forward v}
      (ElectionAVActualFixedBlockCutIncidence E labels invariant)) := by
  let action:=electionActualBlockCutPermutation labels invariant
  let ParentEdge:={v : ElectionActualBlockCutNode E // ElectionRMTTreeFixedParentEdge tree action.forward v}
  let Incidence:=ElectionAVActualFixedBlockCutIncidence E labels invariant
  let endpoints:Incidence→(ElectionActualBlockCutNode E×ElectionActualBlockCutNode E):=fun edge=>(Sum.inl edge.val.fst,Sum.inr edge.val.snd)
  have canonicalUnique:∀ a b : Incidence,ElectionRMTSameUnorderedPolePair (endpoints a) (endpoints b)→a=b:=by
    intro a b same
    rcases same with same|opposite
    · apply Subtype.ext
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst same)) (Sum.inr.inj (congrArg Prod.snd same))
    · have impossible:=congrArg Prod.fst opposite
      cases impossible
  have represents:∀ x : ParentEdge,∃ edge : Incidence,
      ElectionRMTSameUnorderedPolePair (tree.parent x.val,x.val) (endpoints edge):=by
    intro x
    have edge:ElectionActualBlockCutEdge E (tree.parent x.val) x.val:=by
      rw [support]
      exact ⟨tree_parent_ne tree x.property.1,Or.inl ⟨x.property.1,rfl⟩⟩
    have fixed:=x.property.2.1
    have parentFixed:=x.property.2.2
    cases current:x.val with
    | inl v=>
      cases before:tree.parent x.val with
      | inl w=>rw [before,current] at edge;exact False.elim edge
      | inr B=>
        rw [before,current] at edge
        rw [current] at fixed
        rw [before] at parentFixed
        let actual:Incidence:=⟨(v,B),edge,Sum.inl.inj fixed,Sum.inr.inj parentFixed⟩
        exact ⟨actual,Or.inr (Prod.ext (by simpa only [current] using before) rfl)⟩
    | inr B=>
      cases before:tree.parent x.val with
      | inr C=>rw [before,current] at edge;exact False.elim edge
      | inl v=>
        rw [before,current] at edge
        rw [current] at fixed
        rw [before] at parentFixed
        let actual:Incidence:=⟨(v,B),edge,Sum.inl.inj parentFixed,Sum.inr.inj fixed⟩
        exact ⟨actual,Or.inl (Prod.ext (by simpa only [current] using before) rfl)⟩
  let forward:ParentEdge→Incidence:=fun x=>Classical.choose (represents x)
  have coordinates:∀ x,ElectionRMTSameUnorderedPolePair (tree.parent x.val,x.val) (endpoints (forward x)):=
    fun x=>Classical.choose_spec (represents x)
  have injective:∀ x y,forward x=forward y→x=y:=by
    intro x y same
    apply Subtype.ext
    apply election_rmt_euler_ENTIRE_nonroot_parent_pair_unique tree x.val y.val x.property.1 y.property.1
    exact election_rmt_MQ_ENTIRE_unordered_pole_pair_transitive (coordinates x)
      (election_rmt_MQ_ENTIRE_unordered_pole_pair_transitive (Or.inl (congrArg endpoints same))
        (election_rmt_MQ_ENTIRE_unordered_pole_pair_symmetric (coordinates y)))
  have surjective:∀ edge : Incidence,∃ x,forward x=edge:=by
    intro edge
    have inTree:UndirectedSupport (TreeArc tree) (Sum.inl edge.val.fst) (Sum.inr edge.val.snd):=by
      rw [←support]
      exact edge.property.1
    have fixedVertex:action.forward (Sum.inl edge.val.fst)=Sum.inl edge.val.fst:=congrArg Sum.inl edge.property.2.1
    have fixedBlock:action.forward (Sum.inr edge.val.snd)=Sum.inr edge.val.snd:=congrArg Sum.inr edge.property.2.2
    rcases inTree.2 with one|other
    · have parentFixed:action.forward (tree.parent (Sum.inr edge.val.snd))=tree.parent (Sum.inr edge.val.snd):=by rw [←one.2];exact fixedVertex
      let x:ParentEdge:=⟨Sum.inr edge.val.snd,one.1,fixedBlock,parentFixed⟩
      have same:ElectionRMTSameUnorderedPolePair (tree.parent x.val,x.val) (endpoints edge):=Or.inl (Prod.ext one.2.symm rfl)
      exact ⟨x,canonicalUnique _ _ (election_rmt_MQ_ENTIRE_unordered_pole_pair_transitive
        (election_rmt_MQ_ENTIRE_unordered_pole_pair_symmetric (coordinates x)) same)⟩
    · have parentFixed:action.forward (tree.parent (Sum.inl edge.val.fst))=tree.parent (Sum.inl edge.val.fst):=by rw [←other.2];exact fixedBlock
      let x:ParentEdge:=⟨Sum.inl edge.val.fst,other.1,fixedVertex,parentFixed⟩
      have same:ElectionRMTSameUnorderedPolePair (tree.parent x.val,x.val) (endpoints edge):=Or.inr (Prod.ext other.2.symm rfl)
      exact ⟨x,canonicalUnique _ _ (election_rmt_MQ_ENTIRE_unordered_pole_pair_transitive
        (election_rmt_MQ_ENTIRE_unordered_pole_pair_symmetric (coordinates x)) same)⟩
  exact ⟨{
    forward:=forward
    backward:=fun edge=>Classical.choose (surjective edge)
    left_inverse:=fun x=>injective _ _ (Classical.choose_spec (surjective (forward x)))
    right_inverse:=fun edge=>Classical.choose_spec (surjective edge)}⟩

/-- COMPLETE original fixed graph block-cut dissymmetry at every
nonempty physical population, including bridges and singleton graphs.
Counts actual fixed vertices + actual fixed proper blocks - actual fixed
incidences. All tree, support and action hypotheses are derived from
Strong E and its literal physical automorphism, with BOTH edge inverses. -/
theorem election_AV_block_dissymmetry_ENTIRE_original_NONEMPTY_strong_GRAPH_fixed_VERTICES_plus_BLOCKS_IS_ONE_plus_INCIDENCES
    {V : Type} (vertices : FiniteListing V) (root : V) {E : V→V→Prop} (strong : Strong E)
    (labels : LabelIso V V) (invariant : PermutationInvariant labels E) :
    1+(electionAVActualFixedBlockCutIncidenceListing vertices E labels invariant).elements.length=
      (subtypeListing vertices (fun v=>labels.forward v=v)).elements.length+
      (subtypeListing (electionAVActualProperSupportBlockListing vertices E)
        (fun B=>(electionActualProperSupportBlockPermutation labels invariant).forward B=B)).elements.length := by
  obtain ⟨tree,support⟩:=election_AV_block_dissymmetry_ENTIRE_original_graph_derives_COMPLETE_actual_incidence_parent_tree vertices root strong
  let action:=electionActualBlockCutPermutation labels invariant
  let nodes:=electionActualBlockCutNodeListing vertices E
  let auto:GraphIso (ElectionActualBlockCutEdge E) (ElectionActualBlockCutEdge E):={
    forward:=action.forward,backward:=action.backward,left_inverse:=action.left_inverse,right_inverse:=action.right_inverse,
    edge_iff:=election_block_cut_ENTIRE_actual_permutation_preserves_EVERY_incidence labels invariant}
  have notAcross:∀ a b,ElectionActualBlockCutEdge E a b→auto.forward a≠b:=by
    intro a b edge same
    cases a with
    | inl v=>cases b with | inl w=>exact edge | inr B=>cases same
    | inr B=>cases b with | inl v=>cases same | inr C=>exact edge
  have trace:=election_rmt_euler_ENTIRE_fixed_vertex_indicator_sum_EQUALS_ONE_plus_fixed_parent_edge_sum nodes tree support auto notAcross
  have vertexCount:=election_rmt_euler_ENTIRE_indicator_sum_IS_subtype_cardinality nodes (fun x=>auto.forward x=x)
  have parentCount:=election_rmt_euler_ENTIRE_indicator_sum_IS_subtype_cardinality nodes (ElectionRMTTreeFixedParentEdge tree auto.forward)
  obtain ⟨edgeLabels⟩:=election_AV_block_dissymmetry_ENTIRE_ALL_fixed_parent_edges_and_actual_physical_incidences_HAVE_BOTH_inverse_maps root labels invariant tree support
  have edgeCount:=bijection_listing_length (subtypeListing nodes (ElectionRMTTreeFixedParentEdge tree auto.forward))
    (electionAVActualFixedBlockCutIncidenceListing vertices E labels invariant) edgeLabels.forward edgeLabels.backward edgeLabels.left_inverse edgeLabels.right_inverse
  let vertexListing:=subtypeListing vertices (fun v=>labels.forward v=v)
  let blockListing:=subtypeListing (electionAVActualProperSupportBlockListing vertices E)
    (fun B=>(electionActualProperSupportBlockPermutation labels invariant).forward B=B)
  let nodeLabels:LabelIso {node : ElectionActualBlockCutNode E // auto.forward node=node}
      (Sum {v : V // labels.forward v=v}
        {B : ElectionActualProperSupportBlock E // (electionActualProperSupportBlockPermutation labels invariant).forward B=B}):={
    forward:=fun node=>by
      rcases node with ⟨node,fixed⟩
      cases node with
      | inl v=>exact Sum.inl ⟨v,Sum.inl.inj fixed⟩
      | inr B=>exact Sum.inr ⟨B,Sum.inr.inj fixed⟩
    backward:=fun marked=>by
      cases marked with
      | inl v=>exact ⟨Sum.inl v.val,congrArg Sum.inl v.property⟩
      | inr B=>exact ⟨Sum.inr B.val,congrArg Sum.inr B.property⟩
    left_inverse:=by rintro ⟨node,fixed⟩;cases node <;> rfl
    right_inverse:=by intro marked;cases marked <;> rfl}
  have nodeCount:=bijection_listing_length (subtypeListing nodes (fun node=>auto.forward node=node))
    (sumListing vertexListing blockListing) nodeLabels.forward nodeLabels.backward nodeLabels.left_inverse nodeLabels.right_inverse
  have sumCount:(sumListing vertexListing blockListing).elements.length=vertexListing.elements.length+blockListing.elements.length:=by
    simp only [sumListing,List.length_append,List.length_map]
  have nodeInteger:=congrArg (fun n:Nat=>(n:Int)) (nodeCount.trans sumCount)
  have edgeInteger:=congrArg (fun n:Nat=>(n:Int)) edgeCount
  change 1+(electionAVActualFixedBlockCutIncidenceListing vertices E labels invariant).elements.length=vertexListing.elements.length+blockListing.elements.length
  omega

noncomputable def electionAVBlockCutOriginalFixedGraphListing {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    FiniteListing (ElectionBlockCutOriginalFixedGraph labels) :=
  subtypeListing (rootSubsetGraphListing vertices (fun _=>True)) (fun graph=>PermutationInvariant labels graph.val)

theorem election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support
    {V : Type} {E : V→V→Prop} (labels : LabelIso V V) (invariant : PermutationInvariant labels E)
    (B : ElectionActualProperSupportBlock E) :
    (electionActualProperSupportBlockPermutation labels invariant).forward B=B↔∀ v,B.val v↔B.val (labels.forward v) := by
  have same:=election_block_cut_ENTIRE_fixed_actual_BLOCK_node_IFF_original_block_invariant labels invariant B
  constructor
  · intro fixed
    exact same.mp (congrArg Sum.inr fixed)
  · intro fixed
    exact Sum.inr.inj (same.mpr fixed)

abbrev ElectionAVOriginalFixedBlockMark {V : Type} (labels : LabelIso V V) :=
  Sigma (fun graph : ElectionBlockCutOriginalFixedGraph labels=>
    {B : ElectionActualProperSupportBlock graph.val.val //
      (electionActualProperSupportBlockPermutation labels graph.property).forward B=B})

/-- Whole original block-marked graph versus whole original graph and
one fixed actual block. Both maps preserve every graph arc and member. -/
def electionAVWholeOriginalFixedBlockMarkLabels {V : Type} (labels : LabelIso V V) :
    LabelIso (ElectionAVOriginalFixedBlockMark labels) (ElectionBlockTreeOriginalFixedMarkedGraph labels) where
  forward data:=⟨⟨⟨data.fst.val.val,data.fst.val.property.2.1,data.fst.val.property.1,
      fun r=>data.fst.val.property.2.2 r True.intro⟩,data.snd.val⟩,
    data.fst.property,(election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels data.fst.property data.snd.val).mp data.snd.property⟩
  backward graph:=⟨electionBlockCutOriginalForgetMarked labels graph,⟨graph.val.snd,
    (election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support labels graph.property.1 graph.val.snd).mpr graph.property.2⟩⟩
  left_inverse:=by rintro ⟨graph,block⟩;rfl
  right_inverse:=by intro graph;rfl

noncomputable def electionAVWholeOriginalFixedIncidenceGraphListing {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    FiniteListing (Sigma (fun graph : ElectionBlockCutOriginalFixedGraph labels=>
      ElectionAVActualFixedBlockCutIncidence graph.val.val labels graph.property)) :=
  sigmaListing (electionAVBlockCutOriginalFixedGraphListing vertices labels)
    (fun graph=>electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property)

theorem election_AV_block_dissymmetry_ENTIRE_ALL_original_fixed_BLOCK_marked_GRAPH_count_IS_complete_actual_BLOCK_sum
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    ((electionAVBlockCutOriginalFixedGraphListing vertices labels).elements.map (fun graph=>
      (subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
        (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)).elements.length)).sum=
      finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices labels⟩ := by
  let graphs:=electionAVBlockCutOriginalFixedGraphListing vertices labels
  let blocks:=fun graph : ElectionBlockCutOriginalFixedGraph labels=>
    subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
      (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)
  have sizes:(sigmaListing graphs blocks).elements.length=(graphs.elements.map (fun graph=>(blocks graph).elements.length)).sum:=
    listSigma_length graphs.elements (fun graph=>(blocks graph).elements)
  let marked:=electionAVWholeOriginalFixedBlockMarkLabels labels
  have counts:=bijection_listing_length (sigmaListing graphs blocks) (electionBlockTreeOriginalFixedMarkedGraphListing vertices labels)
    marked.forward marked.backward marked.left_inverse marked.right_inverse
  exact sizes.symm.trans (counts.trans (cardinality_from_listing _ _).symm)

/-- ENTIRE ORIGINAL fixed-graph dissymmetry across all graph stocks:
original unmarked + original fixed vertex/block incidences = original
fixed vertices times unmarked + original actual-block-marked graphs.
All graph, vertex, block and incidence rosters are complete physical
populations; no grammar or desired scalar counting identity is assumed. -/
theorem election_AV_block_dissymmetry_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_stocks_UNMARKED_plus_INCIDENCE_EQUALS_VERTEX_plus_BLOCK
    {V : Type} (vertices : FiniteListing V) (root : V) (labels : LabelIso V V) :
    actualAllValidStrongFixedNumber vertices labels+
      finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩=
      (subtypeListing vertices (fun v=>labels.forward v=v)).elements.length*actualAllValidStrongFixedNumber vertices labels+
      finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices labels⟩ := by
  let graphs:=electionAVBlockCutOriginalFixedGraphListing vertices labels
  let fixedVertices:=(subtypeListing vertices (fun v=>labels.forward v=v)).elements.length
  let incidences:=fun graph : ElectionBlockCutOriginalFixedGraph labels=>
    (electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property).elements.length
  let blocks:=fun graph : ElectionBlockCutOriginalFixedGraph labels=>
    (subtypeListing (electionAVActualProperSupportBlockListing vertices graph.val.val)
      (fun B=>(electionActualProperSupportBlockPermutation labels graph.property).forward B=B)).elements.length
  have every:∀ graph : ElectionBlockCutOriginalFixedGraph labels,1+incidences graph=fixedVertices+blocks graph:=by
    intro graph
    exact election_AV_block_dissymmetry_ENTIRE_original_NONEMPTY_strong_GRAPH_fixed_VERTICES_plus_BLOCKS_IS_ONE_plus_INCIDENCES
      vertices root graph.val.property.1 labels graph.property
  have totals:=congrArg List.sum (List.map_congr_left (fun graph (_:graph∈graphs.elements)=>every graph))
  rw [sum_map_add_weights,sum_map_add_weights,sum_map_constant,sum_map_constant,Nat.mul_one] at totals
  have original:actualAllValidStrongFixedNumber vertices labels=graphs.elements.length:=cardinality_from_listing _ graphs
  have incidence:finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩=(graphs.elements.map incidences).sum:=
    (cardinality_from_listing _ (electionAVWholeOriginalFixedIncidenceGraphListing vertices labels)).trans
      (listSigma_length graphs.elements (fun graph=>(electionAVActualFixedBlockCutIncidenceListing vertices graph.val.val labels graph.property).elements))
  have blockCount:=(election_AV_block_dissymmetry_ENTIRE_ALL_original_fixed_BLOCK_marked_GRAPH_count_IS_complete_actual_BLOCK_sum vertices labels)
  change (graphs.elements.map blocks).sum=_ at blockCount
  rw [original,incidence,←blockCount,Nat.mul_comm fixedVertices graphs.elements.length]
  exact totals

end


section
open Classical

abbrev ElectionAVActualRootSupportBlock {U : Type} (E : Sum Unit U→Sum Unit U→Prop) :=
  {B : ElectionActualProperSupportBlock E // B.val (Sum.inl ())}

theorem election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (B : ElectionAVActualRootSupportBlock E) :
    ∃ u : U,B.val.val (Sum.inr u) := by
  obtain ⟨v,member,apart⟩:=election_AV_rooted_SET_ENTIRE_original_proper_BLOCK_has_vertex_AWAY_from_root B.val.property.2 (Sum.inl ())
  cases v with
  | inl p=>cases p;exact False.elim (apart rfl)
  | inr u=>exact ⟨u,member⟩

noncomputable def electionAVActualRootBlockComponent {U : Type} (E : Sum Unit U→Sum Unit U→Prop)
    (B : ElectionAVActualRootSupportBlock E) : Quotient (electionAVOriginalRootDeletedPartition E) :=
  Quotient.mk _ (Classical.choose (election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member E B))

theorem election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (B : ElectionAVActualRootSupportBlock E)
    (u : U) (member : B.val.val (Sum.inr u)) :
    Quotient.mk (electionAVOriginalRootDeletedPartition E) u=electionAVActualRootBlockComponent E B := by
  unfold electionAVActualRootBlockComponent
  apply Quotient.sound
  exact B.val.property.1.2.1 (Sum.inr u) _ member
    (Classical.choose_spec (election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member E B))
    (Sum.inl ()) (by intro eq;cases eq) (by intro eq;cases eq)

theorem election_AV_incidence_product_ENTIRE_actual_ROOT_BLOCK_to_deleted_COMPONENT_INJECTIVE
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (strong : Strong E)
    (B D : ElectionAVActualRootSupportBlock E)
    (same : electionAVActualRootBlockComponent E B=electionAVActualRootBlockComponent E D) : B=D := by
  apply Subtype.ext
  apply Subtype.ext
  apply Classical.byContradiction
  intro different
  obtain ⟨u,inB⟩:=election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member E B
  obtain ⟨v,inD⟩:=election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member E D
  have keys:Quotient.mk (electionAVOriginalRootDeletedPartition E) v=Quotient.mk (electionAVOriginalRootDeletedPartition E) u:=
    (election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT E D v inD).trans
      (same.symm.trans (election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT E B u inB).symm)
  have path:Reach (deleteVertex (UndirectedSupport E) (Sum.inl ())) (Sum.inr v) (Sum.inr u):=Quotient.exact keys
  have owners:=election_block_cut_ENTIRE_distinct_actual_block_ONE_original_owner strong B.val.property.1 D.val.property.1
    (fun equal=>different equal.symm) (Sum.inr v) (Sum.inl ()) inD D.property
  have atRoot:=election_block_tree_ENTIRE_original_owner_AT_block_vertex strong B.val.property.1 ⟨Sum.inl (),B.property⟩
  have atV:(electionOriginalBlockOwner strong B.val.property.1 (Sum.inr v)).val=Sum.inl ():=
    congrArg Subtype.val (owners.trans atRoot)
  have atU:=election_AV_rooted_SET_ENTIRE_root_OWNER_fibre_is_closed_along_root_DELETED_paths strong B.val.property.1 ⟨Sum.inl (),B.property⟩ path atV
  have old:=congrArg Subtype.val (election_block_tree_ENTIRE_original_owner_AT_block_vertex strong B.val.property.1 ⟨Sum.inr u,inB⟩)
  have impossible:=old.symm.trans atU
  cases impossible

theorem election_AV_incidence_product_ENTIRE_every_actual_deleted_COMPONENT_has_original_ROOT_BLOCK
    {U : Type} (vertices : FiniteListing U) (E : Sum Unit U→Sum Unit U→Prop) (strong : Strong E)
    (C : Quotient (electionAVOriginalRootDeletedPartition E)) :
    ∃ B : ElectionAVActualRootSupportBlock E,electionAVActualRootBlockComponent E B=C := by
  obtain ⟨u,rfl⟩:=Quotient.exists_rep C
  obtain ⟨xs,path⟩:=reach_has_path (directed_reach_support (strong (Sum.inl ()) (Sum.inr u)))
  cases path with
  | @cons _ next _ xs edge suffix fresh=>
    have awayRoot:next≠Sum.inl ():=Ne.symm edge.1
    cases next with
    | inl p=>cases p;exact False.elim (awayRoot rfl)
    | inr v=>
      have retained:Reach (deleteVertex (UndirectedSupport E) (Sum.inl ())) (Sum.inr v) (Sum.inr u):=
        walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) fresh)
      have inseparable:SupportInseparable E (Sum.inl ()) (Sum.inr v):=by
        intro x notRoot notV
        exact reach_edge ⟨Ne.symm notRoot,Ne.symm notV,edge⟩
      have clique:SupportClique E (fun w=>w=Sum.inl ()∨w=Sum.inr v):=by
        intro a b first last
        rcases first with rfl|rfl <;> rcases last with rfl|rfl
        · exact support_inseparable_refl _ _
        · exact inseparable
        · exact support_inseparable_symm inseparable
        · exact support_inseparable_refl _ _
      obtain ⟨B,block,contains⟩:=support_block_containing_clique (sumListing unitListing vertices).elements (sumListing unitListing vertices).complete ⟨Sum.inl (),Or.inl rfl⟩ clique
      let actual:ElectionAVActualRootSupportBlock E:=⟨⟨B,block,Sum.inl (),Sum.inr v,contains _ (Or.inl rfl),contains _ (Or.inr rfl),by intro eq;cases eq⟩,contains _ (Or.inl rfl)⟩
      exact ⟨actual,(election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT E actual v (contains _ (Or.inr rfl))).symm.trans (Quotient.sound retained)⟩

/-- BOTH actual root-block/component maps preserve the complete original
graph and its physical root; no root-branch or SET grammar is assumed. -/
noncomputable def electionAVActualRootBlockComponentLabels {U : Type} (vertices : FiniteListing U)
    (E : Sum Unit U→Sum Unit U→Prop) (strong : Strong E) :
    LabelIso (ElectionAVActualRootSupportBlock E) (Quotient (electionAVOriginalRootDeletedPartition E)) where
  forward:=electionAVActualRootBlockComponent E
  backward C:=Classical.choose (election_AV_incidence_product_ENTIRE_every_actual_deleted_COMPONENT_has_original_ROOT_BLOCK vertices E strong C)
  left_inverse B:=election_AV_incidence_product_ENTIRE_actual_ROOT_BLOCK_to_deleted_COMPONENT_INJECTIVE E strong _ B
    (Classical.choose_spec (election_AV_incidence_product_ENTIRE_every_actual_deleted_COMPONENT_has_original_ROOT_BLOCK vertices E strong _))
  right_inverse C:=Classical.choose_spec (election_AV_incidence_product_ENTIRE_every_actual_deleted_COMPONENT_has_original_ROOT_BLOCK vertices E strong C)

def electionAVActualRootSupportBlockPermutation {U : Type} (E : Sum Unit U→Sum Unit U→Prop)
    (labels : LabelIso U U) (invariant : PermutationInvariant (electionNetworkProtectedAction labels) E) :
    LabelIso (ElectionAVActualRootSupportBlock E) (ElectionAVActualRootSupportBlock E) where
  forward B:=⟨(electionActualProperSupportBlockPermutation (electionNetworkProtectedAction labels) invariant).forward B.val,by
    change B.val.val (Sum.inl ())
    exact B.property⟩
  backward B:=⟨(electionActualProperSupportBlockPermutation (electionNetworkProtectedAction labels) invariant).backward B.val,by
    change B.val.val (Sum.inl ())
    exact B.property⟩
  left_inverse B:=Subtype.ext ((electionActualProperSupportBlockPermutation (electionNetworkProtectedAction labels) invariant).left_inverse B.val)
  right_inverse B:=Subtype.ext ((electionActualProperSupportBlockPermutation (electionNetworkProtectedAction labels) invariant).right_inverse B.val)

def electionAVActualRootDeletedEquivariantPartition {U : Type} (E : Sum Unit U→Sum Unit U→Prop)
    (labels : LabelIso U U) (invariant : PermutationInvariant (electionNetworkProtectedAction labels) E) :
    EquivariantSetPartition labels :=
  ⟨electionAVOriginalRootDeletedPartition E,
    election_AV_rooted_SET_ENTIRE_original_fixed_GRAPH_DERIVES_actual_component_partition_equivariance E labels invariant⟩

theorem election_AV_incidence_product_ENTIRE_actual_ROOT_BLOCK_component_correspondence_COMMUTES_with_original_physical_permutation
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (labels : LabelIso U U)
    (invariant : PermutationInvariant (electionNetworkProtectedAction labels) E) (B : ElectionAVActualRootSupportBlock E) :
    electionAVActualRootBlockComponent E ((electionAVActualRootSupportBlockPermutation E labels invariant).forward B)=
      (equivariantPartitionBlockPermutation (electionAVActualRootDeletedEquivariantPartition E labels invariant)).forward
        (electionAVActualRootBlockComponent E B) := by
  obtain ⟨u,member⟩:=election_AV_incidence_product_ENTIRE_every_actual_ROOT_block_has_PRIVATE_member E B
  have moved:((electionAVActualRootSupportBlockPermutation E labels invariant).forward B).val.val (Sum.inr (labels.forward u)):=by
    change B.val.val (Sum.inr (labels.backward (labels.forward u)))
    rw [labels.left_inverse]
    exact member
  rw [←election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT E B u member]
  exact (election_AV_incidence_product_ENTIRE_ALL_original_ROOT_block_PRIVATE_members_HAVE_SAME_actual_deleted_COMPONENT E _ (labels.forward u) moved).symm

/-- Actual invariant root blocks correspond to actual FIXED deleted
components, not arbitrary component orbits. The period is genuinely one. -/
noncomputable def electionAVActualFixedRootBlockComponentLabels {U : Type} (vertices : FiniteListing U)
    (E : Sum Unit U→Sum Unit U→Prop) (strong : Strong E) (labels : LabelIso U U)
    (invariant : PermutationInvariant (electionNetworkProtectedAction labels) E) :
    LabelIso {B : ElectionAVActualRootSupportBlock E // (electionAVActualRootSupportBlockPermutation E labels invariant).forward B=B}
      {C : Quotient (electionAVOriginalRootDeletedPartition E) //
        (equivariantPartitionBlockPermutation (electionAVActualRootDeletedEquivariantPartition E labels invariant)).forward C=C} := by
  let all:=electionAVActualRootBlockComponentLabels vertices E strong
  let blocks:=electionAVActualRootSupportBlockPermutation E labels invariant
  let components:=equivariantPartitionBlockPermutation (electionAVActualRootDeletedEquivariantPartition E labels invariant)
  have commute:∀ B,all.forward (blocks.forward B)=components.forward (all.forward B):=
    election_AV_incidence_product_ENTIRE_actual_ROOT_BLOCK_component_correspondence_COMMUTES_with_original_physical_permutation E labels invariant
  exact {
    forward:=fun B=>⟨all.forward B.val,(commute B.val).symm.trans (congrArg all.forward B.property)⟩
    backward:=fun C=>⟨all.backward C.val,by
      apply label_iso_injective all
      exact (commute (all.backward C.val)).trans ((congrArg components.forward (all.right_inverse C.val)).trans
        (C.property.trans (all.right_inverse C.val).symm))⟩
    left_inverse:=fun B=>Subtype.ext (all.left_inverse B.val)
    right_inverse:=fun C=>Subtype.ext (all.right_inverse C.val)}

abbrev ElectionAVOriginalFixedRootBlockIncidence {U : Type} (labels : LabelIso U U) :=
  Sigma (fun graph : ElectionAVOriginalFixedRootedGraph labels=>
    {B : ElectionAVActualRootSupportBlock graph.val.val //
      (electionAVActualRootSupportBlockPermutation graph.val.val labels graph.property).forward B=B})

abbrev ElectionAVPointedEquivariantRootPartitionAssembly {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  Sigma (fun data : ElectionAVEquivariantRootPartitionAssembly vertices labels=>
    {C : Quotient data.fst.val // (equivariantPartitionBlockPermutation data.fst).forward C=C})

/-- BOTH full original fixed-root incidence / complete pointed SET
SOURCE maps. Every original graph and every covariant branch remains
in the data; the selected component is DERIVED from its actual block. -/
noncomputable def electionAVOriginalFixedRootIncidencePointedSetLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionAVOriginalFixedRootBlockIncidence labels)
      (ElectionAVPointedEquivariantRootPartitionAssembly vertices labels) :=
  (sigmaFiberwiseLabels
    (fun graph : ElectionAVOriginalFixedRootedGraph labels=>
      {B : ElectionAVActualRootSupportBlock graph.val.val //
        (electionAVActualRootSupportBlockPermutation graph.val.val labels graph.property).forward B=B})
    (fun graph : ElectionAVOriginalFixedRootedGraph labels=>
      {C : Quotient (electionAVOriginalFixedRootPartitionExtract vertices labels graph).fst.val //
        (equivariantPartitionBlockPermutation (electionAVOriginalFixedRootPartitionExtract vertices labels graph).fst).forward C=C})
    (fun graph=>electionAVActualFixedRootBlockComponentLabels vertices graph.val.val graph.val.property.2.1 labels graph.property)).trans
      (dependentSigmaReindexLabels (electionAVOriginalFixedRootPartitionGraphLabels vertices labels)
        (fun data=>{C : Quotient data.fst.val // (equivariantPartitionBlockPermutation data.fst).forward C=C}))

theorem election_AV_incidence_product_ENTIRE_complete_pointed_SET_forward_retains_actual_original_component_partition_and_ALL_branch_graphs
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionAVOriginalFixedRootBlockIncidence labels) :
    ((electionAVOriginalFixedRootIncidencePointedSetLabels vertices labels).forward graph).fst=
      electionAVOriginalFixedRootPartitionExtract vertices labels graph.fst := rfl

abbrev ElectionAVWholeOriginalCanonicalRootIncidence {U : Type} (labels : LabelIso U U) :=
  {data : Sigma (fun graph : ElectionBlockCutOriginalFixedGraph (electionNetworkProtectedAction labels)=>
    ElectionAVActualFixedBlockCutIncidence graph.val.val (electionNetworkProtectedAction labels) graph.property) //
      data.snd.val.fst=Sum.inl ()}

/-- The literal physical incidence stock from the whole original Euler
identity, restricted to its actual protected root. No graph, block or
root-membership condition is dropped in converting its representation. -/
def electionAVWholeOriginalCanonicalRootIncidenceLabels {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionAVWholeOriginalCanonicalRootIncidence labels) (ElectionAVOriginalFixedRootBlockIncidence labels) where
  forward data:=by
    let graph:ElectionAVOriginalFixedRootedGraph labels:=⟨⟨data.val.fst.val.val,data.val.fst.val.property.2.1,
      data.val.fst.val.property.1,fun r=>data.val.fst.val.property.2.2 r True.intro⟩,data.val.fst.property⟩
    have contains:data.val.snd.val.snd.val (Sum.inl ()):=
      Eq.mp (congrArg (fun v : Sum Unit U=>data.val.snd.val.snd.val v) data.property) data.val.snd.property.1
    let B:ElectionAVActualRootSupportBlock graph.val.val:=⟨data.val.snd.val.snd,contains⟩
    exact ⟨graph,⟨B,Subtype.ext data.val.snd.property.2.2⟩⟩
  backward data:=by
    let graph:ElectionBlockCutOriginalFixedGraph (electionNetworkProtectedAction labels):=
      ⟨⟨data.fst.val.val,data.fst.val.property.2.1,data.fst.val.property.1,fun r _=>data.fst.val.property.2.2 r⟩,data.fst.property⟩
    let pair:ElectionAVActualFixedBlockCutIncidence graph.val.val (electionNetworkProtectedAction labels) graph.property:=
      ⟨(Sum.inl (),data.snd.val.val),data.snd.val.property,rfl,congrArg Subtype.val data.snd.property⟩
    exact ⟨⟨graph,pair⟩,rfl⟩
  left_inverse:=by
    rintro ⟨⟨graph,⟨⟨v,B⟩,member,fixedVertex,fixedBlock⟩⟩,same⟩
    change v=Sum.inl () at same
    subst v
    rfl
  right_inverse:=by intro data;rfl

noncomputable def electionAVWholeOriginalRootIncidencePointedSetLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionAVWholeOriginalCanonicalRootIncidence labels) (ElectionAVPointedEquivariantRootPartitionAssembly vertices labels) :=
  (electionAVWholeOriginalCanonicalRootIncidenceLabels labels).trans
    (electionAVOriginalFixedRootIncidencePointedSetLabels vertices labels)

noncomputable def electionAVWholeOriginalCanonicalRootIncidenceListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionAVWholeOriginalCanonicalRootIncidence labels) :=
  subtypeListing (electionAVWholeOriginalFixedIncidenceGraphListing (sumListing unitListing vertices) (electionNetworkProtectedAction labels))
    (fun data=>data.snd.val.fst=Sum.inl ())

noncomputable def electionAVPointedEquivariantRootPartitionAssemblyListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionAVPointedEquivariantRootPartitionAssembly vertices labels) :=
  sigmaListing (electionAVEquivariantRootPartitionAssemblyListing vertices labels)
    (fun data=>subtypeListing (quotientListing vertices data.fst.val) (fun C=>(equivariantPartitionBlockPermutation data.fst).forward C=C))

/-- ENTIRE original canonical-root incidence count equals the COMPLETE
pointed equivariant SET SOURCE stock, with all physical branches and the
actual period-one component selected. Both global graph/SOURCE inverses
are derived; the subsequent independent-subset convolution is separate. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_fixed_ROOT_INCIDENCE_count_IS_complete_pointed_equivariant_SET_SOURCE_count
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      finiteCardinality ⟨electionAVPointedEquivariantRootPartitionAssemblyListing vertices labels⟩ := by
  let full:=electionAVWholeOriginalRootIncidencePointedSetLabels vertices labels
  exact cardinality_bijection _ _ full.forward full.backward full.left_inverse full.right_inverse

/-- Exact complete SOURCE sum: every actual equivariant partition and
all covariant graph rosters are kept; the number of eligible selections
is the number of FIXED component slots, with no chosen representative. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_fixed_ROOT_INCIDENCE_count_IS_complete_SOURCE_fixed_COMPONENT_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      ((electionAVEquivariantRootPartitionAssemblyListing vertices labels).elements.map (fun data=>
        (subtypeListing (quotientListing vertices data.fst.val) (fun C=>(equivariantPartitionBlockPermutation data.fst).forward C=C)).elements.length)).sum :=
  (election_AV_incidence_product_ENTIRE_WHOLE_original_fixed_ROOT_INCIDENCE_count_IS_complete_pointed_equivariant_SET_SOURCE_count vertices labels).trans
    ((cardinality_from_listing _ (electionAVPointedEquivariantRootPartitionAssemblyListing vertices labels)).trans
      (listSigma_length (electionAVEquivariantRootPartitionAssemblyListing vertices labels).elements _))

end


section
open Classical

abbrev ElectionAVNonemptyInvariantBranchSubset {U : Type} (labels : LabelIso U U) :=
  {selected : InvariantPredicate labels // ∃ v,selected.val v}

def electionAVSingleClassEquivariantPartition {U : Type} (labels : LabelIso U U) : EquivariantSetPartition labels :=
  ⟨{r:=fun _ _=>True,iseqv:=⟨(fun _=>True.intro),(fun _=>True.intro),(fun _ _=>True.intro)⟩},fun _ _=>Iff.rfl⟩

def ElectionAVSelectedSingleComponent {U : Type} {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : ElectionAVNonemptyInvariantBranchSubset labels) : Prop :=
  PartitionSaturated partition.val selected.val.val ∧ ∀ a b,selected.val.val a→selected.val.val b→partition.val.r a b

/-- A fixed component is its whole nonempty invariant physical subset;
all selected vertices lie in one actual equivalence class. -/
noncomputable def electionAVFixedComponentSubsetLabels {U : Type} {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    LabelIso {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}
      {selected : ElectionAVNonemptyInvariantBranchSubset labels // ElectionAVSelectedSingleComponent partition selected} := by
  let action:=equivariantPartitionBlockPermutation partition
  let selection:=fun C : {C : Quotient partition.val // action.forward C=C}=>
    (⟨(⟨(fun v=>Quotient.mk partition.val v=C.val),by
      intro v
      constructor
      · intro same;exact (congrArg action.forward same).trans C.property
      · intro same;exact label_iso_injective action (same.trans C.property.symm)⟩ : InvariantPredicate labels),by
      obtain ⟨v,same⟩:=Quotient.exists_rep C.val
      exact ⟨v,same⟩⟩ : ElectionAVNonemptyInvariantBranchSubset labels)
  have selected:∀ C,ElectionAVSelectedSingleComponent partition (selection C):=by
    intro C
    constructor
    · intro a b related
      change Quotient.mk partition.val a=C.val↔Quotient.mk partition.val b=C.val
      rw [Quotient.sound related]
    · intro a b first last
      exact Quotient.exact (first.trans last.symm)
  let component:=fun selected : {s : ElectionAVNonemptyInvariantBranchSubset labels // ElectionAVSelectedSingleComponent partition s}=>
    Quotient.mk partition.val (Classical.choose selected.val.property)
  have fixed:∀ s,action.forward (component s)=component s:=by
    intro s
    apply Quotient.sound
    exact s.property.2 _ _ ((s.val.val.property _).mp (Classical.choose_spec s.val.property)) (Classical.choose_spec s.val.property)
  refine {
    forward:=fun C=>⟨selection C,selected C⟩
    backward:=fun s=>⟨component s,fixed s⟩
    left_inverse:=?_
    right_inverse:=?_}
  · intro C
    apply Subtype.ext
    exact Classical.choose_spec (selection C).property
  · intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v
    apply propext
    change Quotient.mk partition.val v=component s↔s.val.val.val v
    constructor
    · intro same
      exact (s.property.1 _ _ (Quotient.exact same)).mpr (Classical.choose_spec s.val.property)
    · intro member
      exact Quotient.sound (s.property.2 _ _ member (Classical.choose_spec s.val.property))

noncomputable def electionAVSelectedSingleComponentComplementLabels {U : Type} (labels : LabelIso U U)
    (selected : ElectionAVNonemptyInvariantBranchSubset labels) :
    LabelIso {partition : EquivariantSetPartition labels // ElectionAVSelectedSingleComponent partition selected}
      (EquivariantSetPartition (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))) where
  forward partition:=equivariantPartitionRestriction partition.val (complementInvariantPredicate labels selected.val)
  backward remaining:=⟨joinEquivariantPartitions labels selected.val
      (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels selected.val)) remaining,
    joined_equivariant_partition_saturated labels selected.val _ remaining,by
      intro a b first last
      exact (joined_equivariant_partition_selected_relation labels selected.val _ remaining ⟨a,first⟩ ⟨b,last⟩).mpr True.intro⟩
  left_inverse:=by
    intro partition
    apply Subtype.ext
    have one:equivariantPartitionRestriction partition.val selected.val=
        electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels selected.val):=by
      apply Subtype.ext
      apply setoid_relation_ext
      intro a b
      exact ⟨fun _=>True.intro,fun _=>partition.property.2 a.val b.val a.property b.property⟩
    change joinEquivariantPartitions labels selected.val
      (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels selected.val))
      (equivariantPartitionRestriction partition.val (complementInvariantPredicate labels selected.val))=partition.val
    rw [←one]
    exact join_restrict_saturated_equivariant_partition partition.val selected.val partition.property.1
  right_inverse remaining:=restrict_join_equivariant_partition_right labels selected.val _ remaining

abbrev ElectionAVFixedComponentPartition {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels=>
    {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})

abbrev ElectionAVIndependentComponentPartitionSplit {U : Type} (labels : LabelIso U U) :=
  Sigma (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>
    EquivariantSetPartition (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))

/-- BOTH independent physical allocation maps for one fixed component:
nonempty invariant subset + arbitrary complement partition. -/
noncomputable def electionAVFixedComponentIndependentSubsetLabels {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionAVFixedComponentPartition labels) (ElectionAVIndependentComponentPartitionSplit labels) :=
  (sigmaFiberwiseLabels
    (fun partition : EquivariantSetPartition labels=>{C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (fun partition : EquivariantSetPartition labels=>{selected : ElectionAVNonemptyInvariantBranchSubset labels // ElectionAVSelectedSingleComponent partition selected})
    (fun partition=>electionAVFixedComponentSubsetLabels partition)).trans
  (({
    forward:=fun data=>⟨data.snd.val,⟨data.fst,data.snd.property⟩⟩
    backward:=fun data=>⟨data.snd.val,⟨data.fst,data.snd.property⟩⟩
    left_inverse:=fun _=>rfl
    right_inverse:=fun _=>rfl} : LabelIso
      (Sigma (fun partition : EquivariantSetPartition labels=>{selected : ElectionAVNonemptyInvariantBranchSubset labels // ElectionAVSelectedSingleComponent partition selected}))
      (Sigma (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>{partition : EquivariantSetPartition labels // ElectionAVSelectedSingleComponent partition selected}))).trans
    (sigmaFiberwiseLabels
      (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>{partition : EquivariantSetPartition labels // ElectionAVSelectedSingleComponent partition selected})
      (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>EquivariantSetPartition (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))
      (fun selected=>electionAVSelectedSingleComponentComplementLabels labels selected)))

theorem election_AV_incidence_product_ENTIRE_independent_subset_reconstruction_HAS_exact_single_class_and_complement_partition
    {U : Type} (labels : LabelIso U U) (data : ElectionAVIndependentComponentPartitionSplit labels) :
    ((electionAVFixedComponentIndependentSubsetLabels labels).backward data).fst=
      joinEquivariantPartitions labels data.fst.val
        (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels data.fst.val)) data.snd := rfl

abbrev ElectionAVIndependentSingleBranchFamily {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (selected : ElectionAVNonemptyInvariantBranchSubset labels) :=
  ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices selected.val.val)
    (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels selected.val))

abbrev ElectionAVIndependentRootIncidenceAllocation {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  Sigma (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>
    ElectionAVIndependentSingleBranchFamily vertices selected ×
      ElectionAVOriginalFixedRootedGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))

/-- The complete pointed equivariant SET splits into independent actual
single-branch and remaining rooted-graph populations on DISJOINT private
subsets. All covariant graph data are transported by the existing literal
physical cell maps, not by a grammar or assumed coefficient model. -/
noncomputable def electionAVPointedSetIndependentRootIncidenceAllocationLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionAVPointedEquivariantRootPartitionAssembly vertices labels)
      (ElectionAVIndependentRootIncidenceAllocation vertices labels) := by
  let fibers:=fun point : ElectionAVFixedComponentPartition labels=>ElectionAVEquivariantRootPartitionBranches vertices point.fst
  let reorder:LabelIso (ElectionAVPointedEquivariantRootPartitionAssembly vertices labels) (Sigma fibers):={
    forward:=fun data=>⟨⟨data.fst.fst,data.snd⟩,data.fst.snd⟩
    backward:=fun data=>⟨⟨data.fst.fst,data.snd⟩,data.fst.snd⟩
    left_inverse:=fun _=>rfl
    right_inverse:=fun _=>rfl}
  let joined:=fun data : ElectionAVIndependentComponentPartitionSplit labels=>
    joinEquivariantPartitions labels data.fst.val
      (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels data.fst.val)) data.snd
  have reindex:LabelIso (Sigma fibers)
      (Sigma (fun data : ElectionAVIndependentComponentPartitionSplit labels=>ElectionAVEquivariantRootPartitionBranches vertices (joined data))):=
    (dependentSigmaReindexLabels (electionAVFixedComponentIndependentSubsetLabels labels).symm fibers).symm
  let pairs:=fun data : ElectionAVIndependentComponentPartitionSplit labels=>
    ElectionAVIndependentSingleBranchFamily vertices data.fst ×
      ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices (complementInvariantPredicate labels data.fst.val).val) data.snd
  have split:∀ data,LabelIso (ElectionAVEquivariantRootPartitionBranches vertices (joined data)) (pairs data):=by
    intro data
    have result:=electionAVRootPartitionBranchesSplitLabels vertices (joined data) data.fst.val
      (joined_equivariant_partition_saturated labels data.fst.val _ data.snd)
    rw [restrict_join_equivariant_partition_left,restrict_join_equivariant_partition_right] at result
    exact result
  let decorate:=sigmaFiberwiseLabels
    (fun data : ElectionAVIndependentComponentPartitionSplit labels=>ElectionAVEquivariantRootPartitionBranches vertices (joined data)) pairs split
  let sets:=fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>
    ElectionAVEquivariantRootPartitionAssembly (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
      (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))
  let regroup:LabelIso (Sigma pairs)
      (Sigma (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>ElectionAVIndependentSingleBranchFamily vertices selected × sets selected)):={
    forward:=fun data=>⟨data.fst.fst,(data.snd.fst,⟨data.fst.snd,data.snd.snd⟩)⟩
    backward:=fun data=>⟨⟨data.fst,data.snd.snd.fst⟩,(data.snd.fst,data.snd.snd.snd)⟩
    left_inverse:=fun _=>rfl
    right_inverse:=fun _=>rfl}
  let graphs:=sigmaFiberwiseLabels
    (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>ElectionAVIndependentSingleBranchFamily vertices selected × sets selected)
    (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>ElectionAVIndependentSingleBranchFamily vertices selected ×
      ElectionAVOriginalFixedRootedGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))
    (fun selected=>{
      forward:=fun pair=>(pair.fst,(electionAVOriginalFixedRootPartitionGraphLabels (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
        (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))).backward pair.snd)
      backward:=fun pair=>(pair.fst,(electionAVOriginalFixedRootPartitionGraphLabels (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
        (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))).forward pair.snd)
      left_inverse:=fun pair=>Prod.ext rfl ((electionAVOriginalFixedRootPartitionGraphLabels (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
        (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))).right_inverse pair.snd)
      right_inverse:=fun pair=>Prod.ext rfl ((electionAVOriginalFixedRootPartitionGraphLabels (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
        (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))).left_inverse pair.snd)})
  exact reorder.trans (reindex.trans (decorate.trans (regroup.trans graphs)))

/-- BOTH COMPLETE whole original root-incidence / independent physical
allocation maps, across the actual selected and complementary stocks. -/
noncomputable def electionAVWholeOriginalRootIncidenceIndependentAllocationLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionAVWholeOriginalCanonicalRootIncidence labels) (ElectionAVIndependentRootIncidenceAllocation vertices labels) :=
  (electionAVWholeOriginalRootIncidencePointedSetLabels vertices labels).trans
    (electionAVPointedSetIndependentRootIncidenceAllocationLabels vertices labels)

/-- Every selected quotient class is the SAME unique component; its
root cell includes the whole selected physical population. -/
theorem election_AV_incidence_product_ENTIRE_independent_single_branch_has_ONE_actual_class_and_ENTIRE_physical_root_cell
    {U : Type} (labels : LabelIso U U) (C D : Quotient (electionAVSingleClassEquivariantPartition labels).val) :
    C=D ∧ ∀ v : Sum Unit U,electionAVRootPartitionCell (electionAVSingleClassEquivariantPartition labels).val C v := by
  have unique:∀ a b : Quotient (electionAVSingleClassEquivariantPartition labels).val,a=b:=by
    intro a b
    induction a using Quotient.inductionOn with
    | h a=>induction b using Quotient.inductionOn with | h b=>exact Quotient.sound True.intro
  refine ⟨unique C D,?_⟩
  intro v
  cases v with
  | inl _=>exact True.intro
  | inr v=>exact unique _ _

noncomputable def electionAVNonemptyInvariantBranchSubsetListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionAVNonemptyInvariantBranchSubset labels) :=
  subtypeListing (invariantPredicateListing vertices labels) (fun selected=>∃ v,selected.val v)

noncomputable def electionAVIndependentSingleBranchFamilyListing {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (selected : ElectionAVNonemptyInvariantBranchSubset labels) : FiniteListing (ElectionAVIndependentSingleBranchFamily vertices selected) :=
  electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices selected.val.val)
    (electionAVSingleClassEquivariantPartition (invariantSubsetPermutation labels selected.val))

noncomputable def electionAVIndependentRootIncidenceAllocationListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionAVIndependentRootIncidenceAllocation vertices labels) :=
  sigmaListing (electionAVNonemptyInvariantBranchSubsetListing vertices labels) (fun selected=>productListing
    (electionAVIndependentSingleBranchFamilyListing vertices selected)
    (electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
      (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))))

/-- ENTIRE original physical incidence count IS the count of independent
selected single-branch and complementary whole-rooted graph stocks. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_independent_physical_allocation_count
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      finiteCardinality ⟨electionAVIndependentRootIncidenceAllocationListing vertices labels⟩ := by
  let full:=electionAVWholeOriginalRootIncidenceIndependentAllocationLabels vertices labels
  exact cardinality_bijection _ _ full.forward full.backward full.left_inverse full.right_inverse

/-- Exact all-subset scalar product sum: no source-model/grammar premise,
no omitted original graph, no extra counted class or root representative. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_independent_SUBSET_product_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      ((electionAVNonemptyInvariantBranchSubsetListing vertices labels).elements.map (fun selected=>
        finiteCardinality ⟨electionAVIndependentSingleBranchFamilyListing vertices selected⟩*
        finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
          (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))⟩)).sum := by
  rw [election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_independent_physical_allocation_count,
    cardinality_sigma (electionAVNonemptyInvariantBranchSubsetListing vertices labels)
      (fun selected=>⟨productListing (electionAVIndependentSingleBranchFamilyListing vertices selected)
        (electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
          (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact cardinality_product _ _ _

abbrev ElectionAVIndependentPhysicalBranchGraph {U : Type} (labels : LabelIso U U) :=
  {graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) //
    PermutationInvariant (electionNetworkProtectedAction labels) graph.val}

theorem election_AV_incidence_product_ENTIRE_actual_root_DELETED_connected_IFF_complete_extraction_HAS_SINGLE_class
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionAVOriginalFixedRootedGraph labels) :
    ElectionAVRootDeletedSupportConnected graph.val.val (Sum.inl ())↔
      (electionAVOriginalFixedRootPartitionExtract vertices labels graph).fst=electionAVSingleClassEquivariantPartition labels := by
  constructor
  · intro connected
    apply Subtype.ext
    apply setoid_relation_ext
    intro u v
    exact ⟨fun _=>True.intro,fun _=>connected (Sum.inr u) (Sum.inr v) (by intro eq;cases eq) (by intro eq;cases eq)⟩
  · intro same a b notA notB
    have partition:electionAVOriginalRootDeletedPartition graph.val.val=(electionAVSingleClassEquivariantPartition labels).val:=congrArg Subtype.val same
    cases a with
    | inl p=>cases p;exact False.elim (notA rfl)
    | inr u=>cases b with
      | inl p=>cases p;exact False.elim (notB rfl)
      | inr v=>
        change (electionAVOriginalRootDeletedPartition graph.val.val).r u v
        rw [partition]
        exact True.intro

/-- The complete single-class covariant graph roster is EXACTLY one
original fixed branch on the SAME Sum Unit U population. No counted
reference class or graph-representation premise is added. -/
noncomputable def electionAVOriginalFixedBranchSingleClassRosterLabels {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) (nonempty : Nonempty U) :
    LabelIso (ElectionAVIndependentPhysicalBranchGraph labels)
      (ElectionAVEquivariantRootPartitionBranches vertices (electionAVSingleClassEquivariantPartition labels)) := by
  let connected:=fun graph : ElectionAVOriginalFixedRootedGraph labels=>ElectionAVRootDeletedSupportConnected graph.val.val (Sum.inl ())
  let unmark:LabelIso (ElectionAVIndependentPhysicalBranchGraph labels) {graph : ElectionAVOriginalFixedRootedGraph labels // connected graph}:={
    forward:=fun graph=>⟨⟨⟨graph.val.val,graph.val.property.1,graph.val.property.2.1,graph.val.property.2.2.1⟩,graph.property⟩,graph.val.property.2.2.2.1⟩
    backward:=fun graph=>⟨⟨graph.val.val.val,graph.val.val.property.1,graph.val.val.property.2.1,graph.val.val.property.2.2,graph.property,by
      obtain ⟨u⟩:=nonempty
      exact ⟨Sum.inr u,by intro eq;cases eq⟩⟩,graph.val.property⟩
    left_inverse:=fun _=>rfl
    right_inverse:=fun _=>rfl}
  let source:=restrictedLabelIso (electionAVOriginalFixedRootPartitionGraphLabels vertices labels) connected
    (fun data=>data.fst=electionAVSingleClassEquivariantPartition labels)
    (election_AV_incidence_product_ENTIRE_actual_root_DELETED_connected_IFF_complete_extraction_HAS_SINGLE_class vertices labels)
  let exactFiber:LabelIso
      {data : ElectionAVEquivariantRootPartitionAssembly vertices labels // data.fst=electionAVSingleClassEquivariantPartition labels}
      (ElectionAVEquivariantRootPartitionBranches vertices (electionAVSingleClassEquivariantPartition labels)):={
    forward:=fun data=>Eq.mp (congrArg (fun partition=>ElectionAVEquivariantRootPartitionBranches vertices partition) data.property) data.val.snd
    backward:=fun branches=>⟨⟨electionAVSingleClassEquivariantPartition labels,branches⟩,rfl⟩
    left_inverse:=by rintro ⟨⟨partition,branches⟩,same⟩;cases same;rfl
    right_inverse:=fun _=>rfl}
  exact unmark.trans (source.trans exactFiber)

abbrev ElectionAVIndependentOriginalIncidenceGraphPair {U : Type} (_vertices : FiniteListing U) (labels : LabelIso U U) :=
  Sigma (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>
    ElectionAVIndependentPhysicalBranchGraph (invariantSubsetPermutation labels selected.val) ×
      ElectionAVOriginalFixedRootedGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))

/-- BOTH complete original incidence / independent genuine branch and
whole rooted graph maps. Each private subset keeps its original physical
labels and induced permutation; the sole common point is the pinned root. -/
noncomputable def electionAVWholeOriginalRootIncidenceIndependentGraphPairLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionAVWholeOriginalCanonicalRootIncidence labels) (ElectionAVIndependentOriginalIncidenceGraphPair vertices labels) :=
  (electionAVWholeOriginalRootIncidenceIndependentAllocationLabels vertices labels).trans
    (sigmaFiberwiseLabels
      (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>ElectionAVIndependentSingleBranchFamily vertices selected ×
        ElectionAVOriginalFixedRootedGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))
      (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>ElectionAVIndependentPhysicalBranchGraph (invariantSubsetPermutation labels selected.val) ×
        ElectionAVOriginalFixedRootedGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))
      (fun selected=>by
        have nonempty:Nonempty {u : U // selected.val.val u}:=by obtain ⟨u,member⟩:=selected.property;exact ⟨⟨u,member⟩⟩
        let branch:=electionAVOriginalFixedBranchSingleClassRosterLabels (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation labels selected.val) nonempty
        exact {
          forward:=fun pair=>(branch.backward pair.fst,pair.snd)
          backward:=fun pair=>(branch.forward pair.fst,pair.snd)
          left_inverse:=fun pair=>Prod.ext (branch.right_inverse pair.fst) rfl
          right_inverse:=fun pair=>Prod.ext (branch.left_inverse pair.fst) rfl}))

noncomputable def electionAVIndependentOriginalIncidenceGraphPairListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionAVIndependentOriginalIncidenceGraphPair vertices labels) :=
  sigmaListing (electionAVNonemptyInvariantBranchSubsetListing vertices labels) (fun selected=>productListing
    (electionAVOriginalRootBranchFixedListing (subtypeListing vertices selected.val.val) (invariantSubsetPermutation labels selected.val))
    (electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
      (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))))

/-- COMPLETE original physical incidence count: the selected factor is
THE proved genuine original Bprime counter and the complement is THE
original F(C) fixed-root graph count, for EVERY independent nonempty
invariant subset. No expected product or graph model is a hypothesis. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_original_Bprime_times_F_C_subset_CONVOLUTION
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      ((electionAVNonemptyInvariantBranchSubsetListing vertices labels).elements.map (fun selected : ElectionAVNonemptyInvariantBranchSubset labels=>
        electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile (subtypeListing vertices selected.val.val) (invariantSubsetPermutation labels selected.val))*
        electionRootedAllValidFixedNumber (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
          (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))).sum := by
  let graphPairs:=electionAVIndependentOriginalIncidenceGraphPairListing vertices labels
  let whole:=electionAVWholeOriginalRootIncidenceIndependentGraphPairLabels vertices labels
  have counts:finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=finiteCardinality ⟨graphPairs⟩:=
    cardinality_bijection _ _ whole.forward whole.backward whole.left_inverse whole.right_inverse
  rw [counts,cardinality_sigma (electionAVNonemptyInvariantBranchSubsetListing vertices labels)
    (fun selected=>⟨productListing
      (electionAVOriginalRootBranchFixedListing (subtypeListing vertices selected.val.val) (invariantSubsetPermutation labels selected.val))
      (electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
        (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val)))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [cardinality_product
    ⟨electionAVOriginalRootBranchFixedListing (subtypeListing vertices selected.val.val) (invariantSubsetPermutation labels selected.val)⟩
    ⟨electionAVOriginalFixedRootedGraphListing (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
      (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))⟩,
    ←election_AV_rooted_SET_ENTIRE_original_Bprime_numeric_counter_IS_complete_UNMARKED_original_root_BRANCH_fixed_GRAPH_count,
    election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count]

end


section
open Classical

noncomputable def electionAVOriginalRootIncidenceSubsetMass (selected remainder : NumericCycleProfile) : Nat :=
  electionBOriginalWholeBlockNumericSourceCount true selected*electionNumericRootedAllValidFixedNumber remainder

theorem election_AV_incidence_product_ENTIRE_genuine_original_subset_mass_depends_ONLY_on_BOTH_full_cycle_inventories
    (a b c d : NumericCycleProfile) (first : a.multiplicity=b.multiplicity) (last : c.multiplicity=d.multiplicity) :
    electionAVOriginalRootIncidenceSubsetMass a c=electionAVOriginalRootIncidenceSubsetMass b d := by
  unfold electionAVOriginalRootIncidenceSubsetMass
  rw [election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant a b first,
    election_numeric_rooted_all_valid_ENTIRE_profile_invariant c d last]

theorem election_AV_incidence_product_ENTIRE_empty_selected_physical_population_contributes_exactly_ZERO
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (selected : InvariantPredicate labels)
    (empty : ¬∃ v,selected.val v) :
    electionAVOriginalRootIncidenceSubsetMass (actualMarkedNumericProfile vertices labels selected)
      (actualUnmarkedNumericProfile vertices labels selected)=0 := by
  have zero:finiteCardinality ⟨subtypeListing vertices selected.val⟩=0:=
    cardinality_empty _ (fun v=>empty ⟨v.val,v.property⟩)
  rw [cardinality_from_listing _ (subtypeListing vertices selected.val)] at zero
  have weight:numericCycleProfileWeight (actualMarkedNumericProfile vertices labels selected)=0:=
    (actual_permutation_numeric_profile_weight (subtypeListing vertices selected.val) (invariantSubsetPermutation labels selected)).trans zero
  unfold electionAVOriginalRootIncidenceSubsetMass
  rw [election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_ZERO_weight_profile_count_IS_ZERO _ weight,Nat.zero_mul]

/-- Extend the actual independent nonempty subset sum by its genuinely
zero empty-branch term. This preserves the empty/private graph boundary. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_ALL_invariant_subsets_genuine_original_mass
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      ((invariantPredicateListing vertices labels).elements.map (fun selected=>
        electionAVOriginalRootIncidenceSubsetMass (actualMarkedNumericProfile vertices labels selected)
          (actualUnmarkedNumericProfile vertices labels selected))).sum := by
  have original:=election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_original_Bprime_times_F_C_subset_CONVOLUTION vertices labels
  have mass:finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      ((electionAVNonemptyInvariantBranchSubsetListing vertices labels).elements.map (fun selected=>
        electionAVOriginalRootIncidenceSubsetMass (actualMarkedNumericProfile vertices labels selected.val)
          (actualUnmarkedNumericProfile vertices labels selected.val))).sum:=by
    refine original.trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    unfold electionAVOriginalRootIncidenceSubsetMass
    rw [election_rooted_all_valid_ENTIRE_numeric_profile_model
      (subtypeListing vertices (complementInvariantPredicate labels selected.val).val)
      (invariantSubsetPermutation labels (complementInvariantPredicate labels selected.val))
      (actualUnmarkedNumericProfile vertices labels selected.val) rfl]
    rfl
  refine mass.trans ?_
  change ((subtypeListing (invariantPredicateListing vertices labels) (fun selected=>∃ v,selected.val v)).elements.map _).sum=_
  refine (weighted_subtype_sum (invariantPredicateListing vertices labels)
    (fun selected : InvariantPredicate labels=>∃ v,selected.val v)
    (fun selected : InvariantPredicate labels=>electionAVOriginalRootIncidenceSubsetMass
      (actualMarkedNumericProfile vertices labels selected) (actualUnmarkedNumericProfile vertices labels selected))).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases nonempty:∃ v,selected.val v
  · rw [ite_eq_left nonempty]
  · rw [ite_eq_right nonempty]
    exact (election_AV_incidence_product_ENTIRE_empty_selected_physical_population_contributes_exactly_ZERO vertices labels selected nonempty).symm

/-- EVERY actual physical subset is grouped by BOTH complete cycle
inventories; repeated cycles retain their full binomial multiplicities. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_cycle_BINOMIAL_convolution
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩=
      electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
        electionNumericRootedAllValidFixedNumber (actualPermutationNumericProfile vertices labels) :=
  (election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_ALL_invariant_subsets_genuine_original_mass vertices labels).trans
    (election_head_product_ENTIRE_actual_PHYSICAL_support_sum_IS_numeric_WHOLE_convolution vertices labels
      (electionBOriginalWholeBlockNumericSourceCount true) electionNumericRootedAllValidFixedNumber
      election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant
      election_numeric_rooted_all_valid_ENTIRE_profile_invariant)

/-- Full actual centralizer normalization of the independently counted
original root-incidence stock. The complete cycle product is derived. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_full_CENTRALIZER_IS_complete_original_CAUCHY_product
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    let profile:=actualPermutationNumericProfile vertices labels
    mkRat (finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩ : Int)
      (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
        electionAVBprimeCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionOriginalRootedCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
  dsimp only
  rw [election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_cycle_BINOMIAL_convolution]
  exact election_head_product_ENTIRE_WHOLE_convolution_FULL_centralizer_IS_CAUCHY
    (electionBOriginalWholeBlockNumericSourceCount true) electionNumericRootedAllValidFixedNumber _

/-- The SAME actual sparse Bprime and F(C) source operands produce the
complete normalized original root-incidence count at EVERY profile,
cutoff and physical population. No operand-getter or model premise. -/
theorem election_AV_incidence_product_ENTIRE_actual_SAME_WHOLE_Bprime_times_F_C_SOURCE_MUL_get_COUNTS_complete_original_ROOT_INCIDENCES
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionBOriginalWholeTotalSource true bound)
      (electionRationalCycleAllValidRootedResult bound)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat (finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing vertices labels⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  have first:∀ profile,numericCycleProfileWeight profile≤bound→
      electionRationalCycleGet (electionBOriginalWholeTotalSource true bound) (unrestrictedCycleProfileWord profile)=
        mkRat (electionBOriginalWholeBlockNumericSourceCount true profile : Int) (numericCycleCentralizerFactor profile):=by
    intro profile fits
    rw [election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_getters_ARE_full_original_WHOLE_GRAPH_counts_EVERY_N,ite_eq_left fits]
  have last:∀ profile,numericCycleProfileWeight profile≤bound→
      electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)=
        mkRat (electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile):=by
    intro profile fits
    rw [election_original_rooted_ENTIRE_actual_source_result_count,ite_eq_left fits]
    rfl
  have product:=election_head_product_ENTIRE_actual_SOURCE_MUL_IS_complete_WHOLE_support_coefficient
    bound (electionBOriginalWholeBlockNumericSourceCount true) electionNumericRootedAllValidFixedNumber
    (electionBOriginalWholeTotalSource true bound) (electionRationalCycleAllValidRootedResult bound)
    (election_rational_cycle_ENTIRE_compose_ordered bound _ _) (election_rational_cycle_ENTIRE_compose_ordered bound _ _)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) (election_rational_cycle_ENTIRE_compose_unique bound _ _)
    first last (actualPermutationNumericProfile vertices labels) (by rw [actual_permutation_numeric_profile_weight];exact within)
  exact product.trans (congrArg (fun n:Nat=>mkRat (n:Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)))
    (election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_cycle_BINOMIAL_convolution vertices labels).symm)

/-- Every original normalized key is its actual same SOURCE get; the
chosen cutoff adds no roots/classes, and changing a containing cutoff
cannot alter this original physical graph count. -/
theorem election_AV_incidence_product_ENTIRE_actual_SAME_Bprime_F_C_MUL_profile_get_is_independent_of_containing_cutoff
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (first last : Nat)
    (left : vertices.elements.length≤first) (right : vertices.elements.length≤last) :
    electionRationalCycleGet (electionRationalCycleMul first (electionBOriginalWholeTotalSource true first)
      (electionRationalCycleAllValidRootedResult first)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
    electionRationalCycleGet (electionRationalCycleMul last (electionBOriginalWholeTotalSource true last)
      (electionRationalCycleAllValidRootedResult last)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) :=
  (election_AV_incidence_product_ENTIRE_actual_SAME_WHOLE_Bprime_times_F_C_SOURCE_MUL_get_COUNTS_complete_original_ROOT_INCIDENCES vertices labels first left).trans
    (election_AV_incidence_product_ENTIRE_actual_SAME_WHOLE_Bprime_times_F_C_SOURCE_MUL_get_COUNTS_complete_original_ROOT_INCIDENCES vertices labels last right).symm

/-- Relabel one complete physical fixed incidence; its actual support
block and both literal fixed endpoints survive in both graph domains. -/
def electionAVActualFixedIncidenceTransport {V W : Type} {E : V→V→Prop} {F : W→W→Prop}
    (iso : GraphIso E F) (first : LabelIso V V) (last : LabelIso W W)
    (firstFixed : PermutationInvariant first E) (lastFixed : PermutationInvariant last F)
    (commutes : ∀ v,iso.forward (first.forward v)=last.forward (iso.forward v))
    (data : ElectionAVActualFixedBlockCutIncidence E first firstFixed) : ElectionAVActualFixedBlockCutIncidence F last lastFixed := by
  let physical:LabelIso V W:=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  let block:ElectionActualProperSupportBlock F:=⟨(fun w=>data.val.snd.val (iso.backward w)),
    election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport iso data.val.snd.property.1,by
      obtain ⟨a,b,one,two,different⟩:=data.val.snd.property.2
      exact ⟨iso.forward a,iso.forward b,by simpa only [iso.left_inverse] using one,by simpa only [iso.left_inverse] using two,
        fun same=>different (iso_injective iso same)⟩⟩
  have invariant:∀ v,data.val.snd.val v↔data.val.snd.val (first.forward v):=
    (election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support first firstFixed data.val.snd).mp data.property.2.2
  let target:=relabelInvariantPredicate physical first last commutes ⟨data.val.snd.val,invariant⟩
  have targetFixed:∀ v,block.val v↔block.val (last.forward v):=by
    intro v
    change data.val.snd.val (iso.backward v)↔data.val.snd.val (iso.backward (last.forward v))
    exact target.property v
  exact ⟨(iso.forward data.val.fst,block),by change data.val.snd.val (iso.backward (iso.forward data.val.fst));rw [iso.left_inverse];exact data.property.1,
    (commutes data.val.fst).symm.trans (congrArg iso.forward data.property.2.1),
    (election_AV_block_dissymmetry_ENTIRE_actual_fixed_BLOCK_IFF_original_invariant_support last lastFixed block).mpr targetFixed⟩

def electionAVActualFixedIncidenceTransportLabels {V W : Type} {E : V→V→Prop} {F : W→W→Prop}
    (iso : GraphIso E F) (first : LabelIso V V) (last : LabelIso W W)
    (firstFixed : PermutationInvariant first E) (lastFixed : PermutationInvariant last F)
    (commutes : ∀ v,iso.forward (first.forward v)=last.forward (iso.forward v)) :
    LabelIso (ElectionAVActualFixedBlockCutIncidence E first firstFixed) (ElectionAVActualFixedBlockCutIncidence F last lastFixed) where
  forward:=electionAVActualFixedIncidenceTransport iso first last firstFixed lastFixed commutes
  backward:=electionAVActualFixedIncidenceTransport iso.symm last first lastFixed firstFixed
    (conjugate_backward_commutes ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ first last commutes)
  left_inverse data:=by
    apply Subtype.ext
    apply Prod.ext
    · exact iso.left_inverse data.val.fst
    · apply Subtype.ext;funext v;exact congrArg data.val.snd.val (iso.left_inverse v)
  right_inverse data:=by
    apply Subtype.ext
    apply Prod.ext
    · exact iso.right_inverse data.val.fst
    · apply Subtype.ext;funext v;exact congrArg data.val.snd.val (iso.right_inverse v)

abbrev ElectionAVWholeOriginalFixedIncidenceStock {V : Type} (labels : LabelIso V V) :=
  Sigma (fun graph : ElectionBlockCutOriginalFixedGraph labels=>ElectionAVActualFixedBlockCutIncidence graph.val.val labels graph.property)

def electionAVWholeOriginalFixedGraphRelabelLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (physical : LabelIso V W) (first : LabelIso V V) (last : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=last.forward (physical.forward v)) :
    LabelIso (ElectionBlockCutOriginalFixedGraph first) (ElectionBlockCutOriginalFixedGraph last) :=
  (allValidStrongInvariantOriginalGraphLabels first).symm.trans
    ((allValidStrongInvariantTransportLabels source target physical first last commutes).trans (allValidStrongInvariantOriginalGraphLabels last))

/-- BOTH full original fixed-incidence relabeling maps on arbitrary
physical populations, retaining every graph arc, block and endpoint. -/
def electionAVWholeOriginalFixedIncidenceRelabelLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (physical : LabelIso V W) (first : LabelIso V V) (last : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=last.forward (physical.forward v)) :
    LabelIso (ElectionAVWholeOriginalFixedIncidenceStock first) (ElectionAVWholeOriginalFixedIncidenceStock last) := by
  let graphs:=electionAVWholeOriginalFixedGraphRelabelLabels source target physical first last commutes
  let fibers:=fun graph : ElectionBlockCutOriginalFixedGraph last=>ElectionAVActualFixedBlockCutIncidence graph.val.val last graph.property
  have cells:∀ graph : ElectionBlockCutOriginalFixedGraph first,
      LabelIso (ElectionAVActualFixedBlockCutIncidence graph.val.val first graph.property) (fibers (graphs.forward graph)):=by
    intro graph
    let iso:GraphIso graph.val.val (graphs.forward graph).val.val:=transportedRelationIso physical graph.val.val
    exact electionAVActualFixedIncidenceTransportLabels iso first last graph.property (graphs.forward graph).property commutes
  exact (sigmaFiberwiseLabels
    (fun graph : ElectionBlockCutOriginalFixedGraph first=>ElectionAVActualFixedBlockCutIncidence graph.val.val first graph.property)
    (fun graph=>fibers (graphs.forward graph)) cells).trans (dependentSigmaReindexLabels graphs fibers)

abbrev ElectionAVWholeOriginalFixedRootIncidenceSlice {V : Type} (labels : LabelIso V V) (root : V) :=
  {data : ElectionAVWholeOriginalFixedIncidenceStock labels // data.snd.val.fst=root}

noncomputable def electionAVWholeOriginalFixedRootIncidenceSliceListing {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (root : V) :
    FiniteListing (ElectionAVWholeOriginalFixedRootIncidenceSlice labels root) :=
  subtypeListing (electionAVWholeOriginalFixedIncidenceGraphListing vertices labels) (fun data=>data.snd.val.fst=root)

/-- The complete whole incidence stock is partitioned by its ACTUAL
fixed physical root. Every incidence occurs exactly once. -/
def electionAVWholeOriginalIncidenceFixedRootSumLabels {V : Type} (labels : LabelIso V V) :
    LabelIso (ElectionAVWholeOriginalFixedIncidenceStock labels)
      (Sigma (fun root : {v : V // labels.forward v=v}=>ElectionAVWholeOriginalFixedRootIncidenceSlice labels root.val)) where
  forward data:=⟨⟨data.snd.val.fst,data.snd.property.2.1⟩,⟨data,rfl⟩⟩
  backward data:=data.snd.val
  left_inverse _:=rfl
  right_inverse:=by
    rintro ⟨⟨root,fixed⟩,⟨⟨graph,⟨⟨v,B⟩,member,vertexFixed,blockFixed⟩⟩,same⟩⟩
    change v=root at same
    subst v
    rfl

/-- All original fixed incidences, not a chosen-root subset, are the
complete sum over their original fixed-vertex fibers. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_INCIDENCE_count_IS_sum_OVER_EVERY_actual_FIXED_ROOT
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩=
      ((subtypeListing vertices (fun v=>labels.forward v=v)).elements.map (fun root=>
        finiteCardinality ⟨electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root.val⟩)).sum := by
  let rootListing:=subtypeListing vertices (fun v=>labels.forward v=v)
  let all:=sigmaListing rootListing (fun root=>electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root.val)
  let complete:=electionAVWholeOriginalIncidenceFixedRootSumLabels labels
  exact (cardinality_bijection _ ⟨all⟩ complete.forward complete.backward complete.left_inverse complete.right_inverse).trans
    (cardinality_sigma rootListing (fun root=>⟨electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root.val⟩) _)

/-- The arbitrary actual fixed root is moved to the protected Unit
root, with every other original physical label in its actual complement. -/
noncomputable def electionAVWholeOriginalFixedRootSliceCanonicalLabels {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (root : V) (fixed : labels.forward root=root) :
    LabelIso (ElectionAVWholeOriginalFixedRootIncidenceSlice labels root)
      (ElectionAVWholeOriginalCanonicalRootIncidence (fixedRootComplementPermutation labels root fixed)) := by
  let rest:=subtypeListing vertices (fun v=>v≠root)
  let remaining:=fixedRootComplementPermutation labels root fixed
  let physical:LabelIso V (Sum Unit (RootComplement root)):=(splitRootLabels root).trans optionSumRootLabels
  have commutes:∀ v,physical.forward (labels.forward v)=(electionNetworkProtectedAction remaining).forward (physical.forward v):=by
    intro v
    change optionSumRootLabels.forward ((splitRootLabels root).forward (labels.forward v))=
      (electionNetworkProtectedAction remaining).forward (optionSumRootLabels.forward ((splitRootLabels root).forward v))
    rw [split_fixed_root_permutation_commutes labels root fixed]
    cases (splitRootLabels root).forward v <;> rfl
  have atRoot:physical.forward root=Sum.inl ():=by
    change optionSumRootLabels.forward ((splitRootLabels root).forward root)=Sum.inl ()
    rw [split_root_at_mark];rfl
  let whole:=electionAVWholeOriginalFixedIncidenceRelabelLabels vertices (sumListing unitListing rest) physical labels
    (electionNetworkProtectedAction remaining) commutes
  exact restrictedLabelIso whole (fun data=>data.snd.val.fst=root) (fun data=>data.snd.val.fst=Sum.inl ()) (by
    intro data
    change data.snd.val.fst=root↔physical.forward data.snd.val.fst=Sum.inl ()
    exact ⟨fun same=>(congrArg physical.forward same).trans atRoot,
      fun same=>label_iso_injective physical (same.trans atRoot.symm)⟩)

/-- EVERY actual root fiber has the derived complete unit-removed
cycle-binomial count; no arbitrary root or source count is assumed. -/
theorem election_AV_incidence_product_ENTIRE_each_actual_fixed_ROOT_slice_counts_SAME_unit_removed_complete_cycle_convolution
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices labels=profile.multiplicity) (root : V) (fixed : labels.forward root=root) :
    finiteCardinality ⟨electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root⟩=
      electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
        electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) := by
  let rest:=subtypeListing vertices (fun v=>v≠root)
  let remaining:=fixedRootComplementPermutation labels root fixed
  let iso:=electionAVWholeOriginalFixedRootSliceCanonicalLabels vertices labels root fixed
  have counts:finiteCardinality ⟨electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root⟩=
      finiteCardinality ⟨electionAVWholeOriginalCanonicalRootIncidenceListing rest remaining⟩:=
    cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact counts.trans ((election_AV_incidence_product_ENTIRE_WHOLE_original_ROOT_INCIDENCE_count_IS_complete_cycle_BINOMIAL_convolution rest remaining).trans
    (election_head_product_ENTIRE_numeric_WHOLE_convolution_PROFILE_invariant
      (electionBOriginalWholeBlockNumericSourceCount true) electionNumericRootedAllValidFixedNumber
      election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant
      election_numeric_rooted_all_valid_ENTIRE_profile_invariant _ _
      (numeric_unit_cycle_removal_complement_profile vertices labels profile same root fixed)))

/-- COMPLETE whole incidence graph count after summing EVERY actual
fixed physical root. The unit-removed original Bprime/F(C) convolution
is independently derived, rather than supplied as a counting premise. -/
theorem election_AV_incidence_product_ENTIRE_WHOLE_original_INCIDENCE_graph_stock_count_IS_ALL_fixed_ROOTS_times_complete_unit_removed_cycle_convolution
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices labels=profile.multiplicity) :
    finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩=
      (subtypeListing vertices (fun v=>labels.forward v=v)).elements.length*
        electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
          electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) := by
  rw [election_AV_incidence_product_ENTIRE_WHOLE_original_INCIDENCE_count_IS_sum_OVER_EVERY_actual_FIXED_ROOT]
  have all:((subtypeListing vertices (fun v=>labels.forward v=v)).elements.map (fun root=>
      finiteCardinality ⟨electionAVWholeOriginalFixedRootIncidenceSliceListing vertices labels root.val⟩)).sum=
      ((subtypeListing vertices (fun v=>labels.forward v=v)).elements.map (fun _=>
        electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
          electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile))).sum:=by
    apply congrArg List.sum
    apply List.map_congr_left
    intro root _
    exact election_AV_incidence_product_ENTIRE_each_actual_fixed_ROOT_slice_counts_SAME_unit_removed_complete_cycle_convolution vertices labels profile same root.val root.property
  exact all.trans (sum_map_constant _ _)

/-- Original NONEMPTY unmarked fixed graphs satisfy the COMPLETE
block-cut subtraction with the independently derived WHOLE incidence
convolution. This joins Euler and the genuine Bprime/F(C) graph counts;
identifying the literal p1-shifted sparse product is the remaining port. -/
theorem election_AV_incidence_product_ENTIRE_original_NONEMPTY_unmarked_GRAPH_count_IS_actual_VERTEX_plus_BLOCK_minus_complete_incidence_convolution
    {V : Type} (vertices : FiniteListing V) (root : V) (labels : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices labels=profile.multiplicity) :
    (actualAllValidStrongFixedNumber vertices labels : Int)=
      ((subtypeListing vertices (fun v=>labels.forward v=v)).elements.length : Int)*(actualAllValidStrongFixedNumber vertices labels : Int)+
      (finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices labels⟩ : Int)-
      ((subtypeListing vertices (fun v=>labels.forward v=v)).elements.length : Int)*
        (electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
          electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) : Int) := by
  have original:=election_AV_block_dissymmetry_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_stocks_UNMARKED_plus_INCIDENCE_EQUALS_VERTEX_plus_BLOCK vertices root labels
  rw [election_AV_incidence_product_ENTIRE_WHOLE_original_INCIDENCE_graph_stock_count_IS_ALL_fixed_ROOTS_times_complete_unit_removed_cycle_convolution vertices labels profile same] at original
  have cast:=congrArg (fun n:Nat=>(n:Int)) original
  simp only [Int.natCast_add,Int.natCast_mul] at cast
  omega

end


section
open Classical

/-- The actual independent SOURCE operands may have different containing
cutoffs. In particular F(C) retains its literal N-minus-one cutoff. -/
theorem election_AV_incidence_source_ENTIRE_actual_Bprime_F_C_MUL_ALL_independent_containing_cutoffs
    (bound first last : Nat) (profile : NumericCycleProfile)
    (within : numericCycleProfileWeight profile≤bound)
    (left : numericCycleProfileWeight profile≤first)
    (right : numericCycleProfileWeight profile≤last) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionBOriginalWholeTotalSource true first)
      (electionRationalCycleAllValidRootedResult last)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
        electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile) := by
  have firstOrdered:ElectionRationalCycleOrdered (electionBOriginalWholeTotalSource true first):=
    election_rational_cycle_ENTIRE_compose_ordered first _ _
  have lastOrdered:ElectionRationalCycleOrdered (electionRationalCycleAllValidRootedResult last):=
    election_rational_cycle_ENTIRE_compose_ordered last _ _
  have firstUnique:electionRationalCycleUnique (electionBOriginalWholeTotalSource true first):=
    election_rational_cycle_ENTIRE_compose_unique first _ _
  have lastUnique:electionRationalCycleUnique (electionRationalCycleAllValidRootedResult last):=
    election_rational_cycle_ENTIRE_compose_unique last _ _
  rw [election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound _ _ firstOrdered lastOrdered firstUnique lastUnique profile within]
  refine (congrArg List.sum (List.map_congr_left (fun selected _=>?_))).trans
    ((election_full_profile_ENTIRE_rational_selection_sum_listing profile _).trans
      (election_head_product_ENTIRE_WHOLE_convolution_FULL_centralizer_IS_CAUCHY
        (electionBOriginalWholeBlockNumericSourceCount true) electionNumericRootedAllValidFixedNumber profile).symm)
  rw [election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_getters_ARE_full_original_WHOLE_GRAPH_counts_EVERY_N,
    ite_eq_left (Nat.le_trans (numeric_selected_profile_weight_le profile selected) left),
    election_original_rooted_ENTIRE_actual_source_result_count,
    ite_eq_left (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) right)]
  rfl

/-- The actual A*Bprime expression is reassociated only by the proved
literal sparse multiplication laws, then evaluated with its actual
F(C)(N-1) producer. No source getter premise is supplied. -/
theorem election_AV_incidence_source_ENTIRE_literal_A_times_Bprime_get_IS_actual_pONE_shift
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound)
      (electionBOriginalWholeTotalSource true bound)) (unrestrictedCycleProfileWord profile)=
      if 0<profile.multiplicity 1 then
        mkRat (electionHeadNumericWholeConvolution (electionBOriginalWholeBlockNumericSourceCount true)
          electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) : Int)
          (numericCycleCentralizerFactor (numericCycleProfileRemoveUnit profile)) else 0 := by
  let rooted:=electionRationalCycleAllValidRootedResult (bound-1)
  let branch:=electionBOriginalWholeTotalSource true bound
  let observe:=fun key=>if key=unrestrictedCycleProfileWord profile then (1:Rat) else 0
  have association:=election_rational_cycle_ENTIRE_mul_assoc_observation bound electionRationalCycleX rooted branch observe
  have commute:=election_rational_cycle_ENTIRE_mul_right_observation_congr bound electionRationalCycleX
    (electionRationalCycleMul bound rooted branch) (electionRationalCycleMul bound branch rooted)
    (election_rational_cycle_ENTIRE_mul_comm_observation bound rooted branch) observe
  have law:=association.trans commute
  simp only [observe,election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique _ _ _)] at law
  change electionRationalCycleGet (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound) branch)
    (unrestrictedCycleProfileWord profile)=_ at law
  refine law.trans ?_
  rw [election_rational_cycle_ENTIRE_literal_X_product_get bound _
    (election_rational_cycle_ENTIRE_mul_unique _ _ _) (election_rational_cycle_ENTIRE_mul_ordered _ _ _) profile]
  by_cases present:0<profile.multiplicity 1
  · rw [ite_eq_left ⟨within,present⟩,ite_eq_left present]
    obtain ⟨root,fixed⟩:=numeric_unit_cycle_fixed_vertex profile present
    have weight:=numeric_unit_cycle_removal_weight_model _ _ profile (numeric_cycle_profile_permutation_inventory profile) root fixed
    exact election_AV_incidence_source_ENTIRE_actual_Bprime_F_C_MUL_ALL_independent_containing_cutoffs bound bound (bound-1)
      (numericCycleProfileRemoveUnit profile) (by rw [weight];omega) (by rw [weight];omega) (by rw [weight];omega)
  · rw [ite_eq_right (fun yes=>present yes.2),ite_eq_right present]

/-- The whole incidence stock is normalized by the full physical
centralizer. The unit multiplicity cancels exactly once. -/
theorem election_AV_incidence_source_ENTIRE_actual_A_times_Bprime_get_COUNTS_WHOLE_original_INCIDENCE_stock
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound)
      (electionBOriginalWholeTotalSource true bound)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat (finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  let profile:=actualPermutationNumericProfile vertices labels
  rw [election_AV_incidence_source_ENTIRE_literal_A_times_Bprime_get_IS_actual_pONE_shift bound profile
    (by rw [actual_permutation_numeric_profile_weight];exact within),
    election_AV_incidence_product_ENTIRE_WHOLE_original_INCIDENCE_graph_stock_count_IS_ALL_fixed_ROOTS_times_complete_unit_removed_cycle_convolution vertices labels profile rfl]
  have roots:(subtypeListing vertices (fun v=>labels.forward v=v)).elements.length=profile.multiplicity 1:=
    permutation_fixed_point_inventory vertices labels
  rw [roots]
  change (if 0<profile.multiplicity 1 then _ else 0)=mkRat ((profile.multiplicity 1*_:Nat):Int) _
  by_cases present:0<profile.multiplicity 1
  · rw [ite_eq_left present,election_numeric_centralizer_ENTIRE_remove_one_unit profile present,Int.natCast_mul]
    exact (Rat.mkRat_mul_left (Nat.ne_of_gt present)).symm
  · rw [ite_eq_right present,show profile.multiplicity 1=0 by omega,Nat.zero_mul,Int.natCast_zero,Rat.zero_mkRat]

theorem election_AV_incidence_source_ENTIRE_actual_A_times_Bprime_WHOLE_get_is_independent_of_containing_cutoff
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (first last : Nat)
    (left : vertices.elements.length≤first) (right : vertices.elements.length≤last) :
    electionRationalCycleGet (electionRationalCycleMul first (electionBlockTreeActualRootedArticulationSource first)
      (electionBOriginalWholeTotalSource true first)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
    electionRationalCycleGet (electionRationalCycleMul last (electionBlockTreeActualRootedArticulationSource last)
      (electionBOriginalWholeTotalSource true last)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) :=
  (election_AV_incidence_source_ENTIRE_actual_A_times_Bprime_get_COUNTS_WHOLE_original_INCIDENCE_stock vertices labels first left).trans
    (election_AV_incidence_source_ENTIRE_actual_A_times_Bprime_get_COUNTS_WHOLE_original_INCIDENCE_stock vertices labels last right).symm

/-- Literal final sparse source expression on the genuinely produced A. -/
noncomputable def electionAVPublicUnmarkedActualSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionBlockTreeActualRootedArticulationSource bound,
    electionBOriginalWholeTotalSource false bound,
    electionRationalCycleScale bound (electionRationalCycleMul bound
      (electionBlockTreeActualRootedArticulationSource bound) (electionBOriginalWholeTotalSource true bound)) (-1)]

/-- The SAME actual A getter counts every original graph and every
actual fixed choice of its marked vertex exactly once. -/
theorem election_AV_unmarked_source_ENTIRE_actual_A_get_COUNTS_original_VERTEX_marked_graphs
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionBlockTreeActualRootedArticulationSource bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat (((subtypeListing vertices (fun v=>labels.forward v=v)).elements.length*
        actualAllValidStrongFixedNumber vertices labels : Nat):Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  rw [election_head_product_ENTIRE_actual_rooted_X_SOURCE_getter_IS_WHOLE_numeric_stock bound _
    (by rw [actual_permutation_numeric_profile_weight];exact within),
    ←election_head_product_ENTIRE_genuine_rooted_X_count_IS_actual_numeric_profile vertices labels (actualPermutationNumericProfile vertices labels) rfl,
    election_head_factorized_ENTIRE_genuine_rooted_X_count_IS_actual_root_choices_times_WHOLE_graph_count]

/-- For EVERY NONEMPTY original physical population, the literal final
A+B-A*Bprime SOURCE getter counts the ENTIRE unmarked graph stock.
The actual arrays, integer conversion and public cache remain separate. -/
theorem election_AV_unmarked_source_ENTIRE_literal_A_plus_B_minus_A_Bprime_get_COUNTS_WHOLE_original_NONEMPTY_graphs
    {V : Type} (vertices : FiniteListing V) (root : V) (labels : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionAVPublicUnmarkedActualSource bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat (actualAllValidStrongFixedNumber vertices labels : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  have fits:(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum≤bound:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within
  have unique:∀ table,table∈[electionBlockTreeActualRootedArticulationSource bound,electionBOriginalWholeTotalSource false bound,
      electionRationalCycleScale bound (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound)
        (electionBOriginalWholeTotalSource true bound)) (-1)]→electionRationalCycleUnique table:=by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact election_rational_cycle_ENTIRE_mul_unique _ _ _
    · exact election_rational_cycle_ENTIRE_compose_unique _ _ _
    · exact election_rational_cycle_ENTIRE_scale_unique _ _ _ (election_rational_cycle_ENTIRE_mul_unique _ _ _)
  unfold electionAVPublicUnmarkedActualSource
  rw [election_rational_cycle_ENTIRE_add_get bound _ unique,ite_eq_left fits]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_AV_unmarked_source_ENTIRE_actual_A_get_COUNTS_original_VERTEX_marked_graphs vertices labels bound within,
    election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_getters_ARE_full_original_WHOLE_GRAPH_counts_EVERY_N,
    ite_eq_left (show numericCycleProfileWeight (actualPermutationNumericProfile vertices labels)≤bound by
      rw [actual_permutation_numeric_profile_weight];exact within),
    election_B_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_full_original_PHYSICAL_GRAPH_counts false vertices labels,
    election_rational_cycle_ENTIRE_scale_get bound _ _ (election_rational_cycle_ENTIRE_mul_unique _ _ _),ite_eq_left fits,
    election_AV_incidence_source_ENTIRE_actual_A_times_Bprime_get_COUNTS_WHOLE_original_INCIDENCE_stock vertices labels bound within]
  have original:=election_AV_block_dissymmetry_ENTIRE_ALL_original_NONEMPTY_fixed_GRAPH_stocks_UNMARKED_plus_INCIDENCE_EQUALS_VERTEX_plus_BLOCK vertices root labels
  have counted:=congrArg (fun n:Nat=>(n:Int)) original
  simp only [Int.natCast_add,Int.natCast_mul] at counted
  have difference:(actualAllValidStrongFixedNumber vertices labels : Int)=
      (((subtypeListing vertices (fun v=>labels.forward v=v)).elements.length*actualAllValidStrongFixedNumber vertices labels : Nat):Int)+
      (finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices labels⟩ : Int)-
      (finiteCardinality ⟨electionAVWholeOriginalFixedIncidenceGraphListing vertices labels⟩ : Int):=by
    rw [Int.natCast_mul];omega
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [Rat.neg_mul,Rat.one_mul,Rat.neg_mkRat,←mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    ←mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _))]
  exact congrArg (fun n:Int=>mkRat n (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))) (by
    rw [Int.sub_eq_add_neg] at difference
    omega)

/-- The original numeric stock is used at EVERY positive-weight cycle
type, including profiles without fixed vertices. -/
theorem election_AV_unmarked_source_ENTIRE_ALL_positive_profiles_literal_plain_get_IS_normalized_original_graph_count
    (bound : Nat) (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile)
    (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionAVPublicUnmarkedActualSource bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNumericAllValidStrongCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let vertices:=numericCycleProfileVertexListing profile
  let labels:=numericCycleProfilePermutation profile
  have inhabited:∃ root : NumericCycleProfileVertex profile,True:=by
    have length:0<vertices.elements.length:=by rw [numeric_cycle_profile_vertex_weight];exact positive
    cases found:vertices.elements with
    | nil=>rw [found,List.length_nil] at length;omega
    | cons root rest=>exact ⟨root,True.intro⟩
  obtain ⟨root,_⟩:=inhabited
  have actual:=election_AV_unmarked_source_ENTIRE_literal_A_plus_B_minus_A_Bprime_get_COUNTS_WHOLE_original_NONEMPTY_graphs
    vertices root labels bound (by rw [numeric_cycle_profile_vertex_weight];exact within)
  have inventory:(actualPermutationNumericProfile vertices labels).multiplicity=profile.multiplicity:=
    numeric_cycle_profile_permutation_inventory profile
  rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at actual
  exact actual

/-- An independently counted sparse representative of the SAME literal
plain expression. Equality is proved for EVERY linear observation. -/
noncomputable def electionAVPublicUnmarkedCountSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionBlockTreeActualRootedArticulationSource bound,
    electionBOriginalWholeBlockCountSpecificationSource false bound,
    electionRationalCycleScale bound (electionRationalCycleMul bound
      (electionBlockTreeActualRootedArticulationSource bound) (electionBOriginalWholeBlockCountSpecificationSource true bound)) (-1)]

theorem election_AV_unmarked_source_ENTIRE_literal_plain_and_independent_count_source_have_SAME_ALL_word_observations
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionAVPublicUnmarkedActualSource bound) observe=
      electionRationalCycleObservation (electionAVPublicUnmarkedCountSource bound) observe := by
  have blocks:∀ pointed,ElectionRationalCycleAgreeThrough bound (electionBOriginalWholeTotalSource pointed bound)
      (electionBOriginalWholeBlockCountSpecificationSource pointed bound):=by
    intro pointed
    exact election_rational_cycle_ENTIRE_agree_of_observations bound _ _
      (election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_columns_ARE_independent_original_WHOLE_GRAPH_sources_ALL_N_WORDS pointed bound)
  have rooted:=election_rational_cycle_ENTIRE_agree_refl bound (electionBlockTreeActualRootedArticulationSource bound)
  have product:=election_rational_cycle_ENTIRE_agree_mul bound bound _ _ _ _ rooted (blocks true)
  have scaled:=election_rational_cycle_ENTIRE_agree_scale bound bound _ _ product (-1)
  have added:=election_rational_cycle_ENTIRE_agree_add bound bound _ _ (.cons rooted (.cons (blocks false) (.cons scaled .nil)))
  exact election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) added observe

theorem election_AV_unmarked_source_ENTIRE_SAME_plain_count_representative_dictionary_unique_ordered_positive_and_bounded (bound : Nat) :
    electionRationalCycleUnique (electionAVPublicUnmarkedCountSource bound) ∧
    ElectionRationalCycleOrdered (electionAVPublicUnmarkedCountSource bound) ∧
    ElectionRationalCyclePositiveKeys (electionAVPublicUnmarkedCountSource bound) ∧
    ElectionRationalCycleBounded bound (electionAVPublicUnmarkedCountSource bound) := by
  have branch:∀ pointed,ElectionRationalCyclePositiveKeys (electionBOriginalWholeBlockCountSpecificationSource pointed bound):=by
    intro pointed
    exact election_rational_cycle_ENTIRE_compose_positive_keys bound _ _
      (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
      (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound)
  unfold electionAVPublicUnmarkedCountSource
  refine ⟨election_rational_cycle_ENTIRE_add_unique bound _,?_,?_,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  · apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact election_rational_cycle_ENTIRE_mul_ordered _ _ _
    · exact election_rational_cycle_ENTIRE_compose_ordered _ _ _
    · exact election_rational_cycle_ENTIRE_scale_ordered _ _ (election_rational_cycle_ENTIRE_mul_ordered _ _ _) _
  · apply election_rational_cycle_ENTIRE_add_positive_keys
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound
    · exact branch false
    · exact election_rational_cycle_ENTIRE_scale_positive_keys bound _
        (election_rational_cycle_ENTIRE_mul_positive_keys bound _ _
          (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound) (branch true)) (-1)

/-- Full action on the original strongly connected everywhere-valid
graphs, with no chosen root and no restriction of the physical labels. -/
noncomputable def electionAVOriginalUnmarkedStrongGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (RootSubsetGraph V (fun _=>True)) where
  one:=(labelIsoPointAction V).one
  multiply:=(labelIsoPointAction V).multiply
  inverse:=(labelIsoPointAction V).inverse
  one_multiply:=(labelIsoPointAction V).one_multiply
  multiply_one:=(labelIsoPointAction V).multiply_one
  multiply_assoc:=(labelIsoPointAction V).multiply_assoc
  inverse_multiply:=(labelIsoPointAction V).inverse_multiply
  multiply_inverse:=(labelIsoPointAction V).multiply_inverse
  act labels:=transportRootSubsetGraph vertices labels (fun _=>True) (fun _=>True) (fun _=>Iff.rfl)
  one_act:=fun _=>Subtype.ext rfl
  multiply_act:=fun _ _ _=>Subtype.ext rfl

theorem election_AV_unmarked_source_ENTIRE_original_strong_graph_action_ORBITS_IFF_full_plain_GRAPH_ISO
    {V : Type} (vertices : FiniteListing V) (first second : RootSubsetGraph V (fun _=>True)) :
    (∃ labels,(electionAVOriginalUnmarkedStrongGraphAction vertices).act labels first=second)↔Nonempty (GraphIso first.val second.val) := by
  constructor
  · rintro ⟨labels,same⟩
    have edges:=congrArg Subtype.val same
    refine ⟨{forward:=labels.forward,backward:=labels.backward,left_inverse:=labels.left_inverse,right_inverse:=labels.right_inverse,edge_iff:=?_}⟩
    intro a b
    rw [←edges]
    exact (transportedRelationIso labels first.val).edge_iff a b
  · rintro ⟨iso⟩
    let labels:LabelIso V V:=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    refine ⟨labels,Subtype.ext ?_⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

noncomputable def electionAVOriginalUnmarkedStrongGraphOrbitCount {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionAVOriginalUnmarkedStrongGraphAction vertices) (rootSubsetGraphListing vertices (fun _=>True))).elements.length

/-- Every original physical fixed graph occurs once in the actual
action-fixed stock. Burnside sums over ALL physical permutations. -/
theorem election_AV_unmarked_source_ENTIRE_ALL_original_FIXED_graph_counts_SUM_IS_true_unmarked_strong_GRAPH_orbits_times_FACTORIAL
    {V : Type} (vertices : FiniteListing V) :
    ((labelIsoListing vertices).elements.map (actualAllValidStrongFixedNumber vertices)).sum=
      electionAVOriginalUnmarkedStrongGraphOrbitCount vertices*Factorial vertices.elements.length := by
  let action:=electionAVOriginalUnmarkedStrongGraphAction vertices
  let graphs:=rootSubsetGraphListing vertices (fun _=>True)
  have total:=finite_group_burnside_sum action (labelIsoListing vertices) graphs
  rw [label_iso_listing_factorial] at total
  refine Eq.trans ?_ total
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  let iso:LabelIso {graph : RootSubsetGraph V (fun _=>True) // action.act labels graph=graph}
      {graph : RootSubsetGraph V (fun _=>True) // PermutationInvariant labels graph.val}:={
    forward:=fun graph=>⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.val.val).mpr (congrArg Subtype.val graph.property)⟩
    backward:=fun graph=>⟨graph.val,Subtype.ext ((election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.val.val).mp graph.property)⟩
    left_inverse:=fun _=>Subtype.ext rfl
    right_inverse:=fun _=>Subtype.ext rfl}
  exact (cardinality_from_listing _ (subtypeListing graphs (fun graph=>PermutationInvariant labels graph.val))).trans
    (bijection_listing_length (groupActionFixedPointListing action graphs labels)
      (subtypeListing graphs (fun graph=>PermutationInvariant labels graph.val)) iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

theorem election_AV_unmarked_source_ENTIRE_complete_CYCLE_CLASS_numerator_COUNTS_true_original_UNMARKED_strong_GRAPH_orbits
    {V : Type} (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=>
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
        electionNumericAllValidStrongCount (cyclePartitionNumericProfile vertices.elements.length partition))).sum=
      electionAVOriginalUnmarkedStrongGraphOrbitCount vertices*Factorial vertices.elements.length := by
  have regroup:=election_AV_loops_ENTIRE_original_permutation_class_regrouping_ALL_natural_weights vertices
    (fun partition=>electionNumericAllValidStrongCount (cyclePartitionNumericProfile vertices.elements.length partition))
  refine regroup.symm.trans (Eq.trans ?_
    (election_AV_unmarked_source_ENTIRE_ALL_original_FIXED_graph_counts_SUM_IS_true_unmarked_strong_GRAPH_orbits_times_FACTORIAL vertices))
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  exact (election_all_valid_strong_ENTIRE_numeric_profile_model vertices labels _ rfl).symm

/-- Complete scalar specialization of the SAME literal plain SOURCE.
The original empty graph is not substituted for its warm zero cell. -/
theorem election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits
    {V : Type} (vertices : FiniteListing V) (root : V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionAVPublicUnmarkedActualSource bound) vertices.elements.length=
      (electionAVOriginalUnmarkedStrongGraphOrbitCount vertices : Rat) := by
  obtain ⟨unique,ordered,positive,bounded⟩:=election_AV_unmarked_source_ENTIRE_SAME_plain_count_representative_dictionary_unique_ordered_positive_and_bounded bound
  have same:=election_AV_unmarked_source_ENTIRE_literal_plain_and_independent_count_source_have_SAME_ALL_word_observations bound
    (fun word=>if word.sum=vertices.elements.length then 1 else 0)
  have projected:=election_AV_degree_ENTIRE_original_sparse_source_IS_complete_CYCLE_PARTITION_sum bound vertices.elements.length within
    (electionAVPublicUnmarkedCountSource bound) unique ordered positive bounded
  have combine:=sum_mk_rat_common_den (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (fun partition=>((arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
      electionNumericAllValidStrongCount (cyclePartitionNumericProfile vertices.elements.length partition):Nat):Int))
    (Factorial vertices.elements.length) (factorial_nonzero vertices.elements.length)
  rw [sum_map_nat_cast] at combine
  have average:electionAVCycleDegreeSeries (electionAVPublicUnmarkedActualSource bound) vertices.elements.length=
      mkRat (((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=>
        arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
          electionNumericAllValidStrongCount (cyclePartitionNumericProfile vertices.elements.length partition))).sum : Int) (Factorial vertices.elements.length):=by
    refine same.trans (projected.trans (Eq.trans ?_ combine.symm))
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    have wordSame:=election_AV_unmarked_source_ENTIRE_literal_plain_and_independent_count_source_have_SAME_ALL_word_observations bound
      (fun word=>if word=unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length partition) then 1 else 0)
    have actualUnique:electionRationalCycleUnique (electionAVPublicUnmarkedActualSource bound):=
      election_rational_cycle_ENTIRE_add_unique bound _
    rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,
      election_rational_cycle_ENTIRE_observation_actual_get _ unique] at wordSame
    rw [←wordSame,election_AV_unmarked_source_ENTIRE_ALL_positive_profiles_literal_plain_get_IS_normalized_original_graph_count bound _
      (by rw [cycle_partition_numeric_profile_weight];exact finite_listing_positive vertices root)
      (by rw [cycle_partition_numeric_profile_weight];exact within),
      election_AV_degree_ENTIRE_fixed_count_OVER_centralizer_IS_full_class_fraction,cycle_partition_numeric_profile_weight]
  rw [average,election_AV_unmarked_source_ENTIRE_complete_CYCLE_CLASS_numerator_COUNTS_true_original_UNMARKED_strong_GRAPH_orbits,Int.natCast_mul]
  have cancel:=Rat.mkRat_mul_right (n:=(electionAVOriginalUnmarkedStrongGraphOrbitCount vertices:Int)) (d:=1) (factorial_nonzero vertices.elements.length)
  simpa only [Nat.one_mul,mk_rat_integer,Rat.intCast_natCast] using cancel

/-- Literal final BLOCK, actual b[1]/bp[1] reads, and final plain
assignment. A missing dictionary key remains a failure. -/
def electionAVPublicScalarUnmarkedFinal (rooted : RationalPolynomial) : Option RationalPolynomial := do
  let out←electionAVPolynomialDefaultBlockLevels rooted
  let block←electionAVBlockOutputColumn false out 1
  let prime←electionAVBlockOutputColumn true out 1
  return electionAVSourcePolynomialAdd rooted [block,
    electionAVSourcePolynomialScale (electionAVSourcePolynomialMul rooted prime) (-1)]

def electionAVPublicScalarUnmarkedProducer (bound : Nat) : Option RationalPolynomial := do
  let rooted←electionAVPublicScalarRootedProducer bound
  electionAVPublicScalarUnmarkedFinal rooted

/-- Join the literal N+2 rooted producer, SAME raw default BLOCK and
actual plain array. Every returned coefficient models the original
sparse plain expression, with no success or input-model premise. -/
theorem election_AV_unmarked_source_ENTIRE_literal_ROOTED_producer_actual_final_raw_BLOCK_and_plain_ARRAY_model_SAME_original_SOURCE
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ plain,electionAVPublicScalarUnmarkedProducer bound=some plain ∧
      RationalPolynomialModels bound plain (electionAVCycleDegreeSeries (electionAVPublicUnmarkedActualSource bound)) := by
  let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
  have original:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound (electionBlockTreeActualRootedArticulationSource bound)
  obtain ⟨out,result,done,domain,present,columns,getters⟩:=
    election_AV_unrestricted_total_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_source_degree_getters env bound positive
  have nonempty:rooted≠[]:=by
    intro zero
    have width:rooted.length=bound+1:=original.1
    rw [zero,List.length_nil] at width;omega
  rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty] at done
  obtain ⟨actual,actualDone⟩:∃ actual,electionAVPolynomialDefaultBlockLevels rooted=some actual:=by
    cases found:electionAVPolynomialDefaultBlockLevels rooted with
    | none=>rw [found] at done;cases done
    | some actual=>exact ⟨actual,rfl⟩
  rw [actualDone] at done
  have same:=election_AV_public_scalar_ENTIRE_rational_block_store_embedding_injective actual out (Option.some.inj done)
  have finalBlock:electionAVPolynomialDefaultBlockLevels rooted=some out:=actualDone.trans (congrArg some same)
  have models:∀ pointed,RationalPolynomialModels bound (electionAVSourceDualColumn pointed result.total)
      (electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound)):=by
    intro pointed
    refine ⟨election_AV_public_scalar_ENTIRE_actual_raw_BLOCK_returned_TOTAL_arrays_HAVE_exact_input_width env bound rooted _ original
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) out
      (by rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty,finalBlock];rfl) 1 result present pointed,?_⟩
    intro n within
    have read:=getters pointed n within
    have numeric:electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.total)) n=
        Sum.inr (rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n):=by
      cases pointed <;> exact election_AV_numeric_dispatch_ENTIRE_read _ _
    exact Sum.inr.inj (numeric.symm.trans read)
  let plain:=electionAVSourcePolynomialAdd rooted [(result.total).fst,
    electionAVSourcePolynomialScale (electionAVSourcePolynomialMul rooted (result.total).snd) (-1)]
  refine ⟨plain,?_,?_⟩
  · have produced:=(election_AV_public_convergence_ENTIRE_literal_initial_X_actual_N_PLUS_TWO_ROOTED_producer_RETURNS_SAME_genuine_original_A env bound).1
    rw [electionAVPublicScalarUnmarkedProducer,produced]
    change electionAVPublicScalarUnmarkedFinal rooted=some plain
    rw [electionAVPublicScalarUnmarkedFinal,finalBlock]
    dsimp only [Bind.bind,Option.bind]
    unfold electionAVBlockOutputColumn
    rw [present,Option.map_some,Option.map_some]
    rfl
  · have product:=election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ original (models true)
    have scaled:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound _ _ product (-1)
    exact election_AV_scalar_degree_ENTIRE_add_list bound rooted _ _ _ original (.cons (models false) (.cons scaled .nil))

/-- All positive output degrees of the literal public producer are
integers counting full plain graph-isomorphism orbits. Zero/caches/API
are still distinct clauses; no finite-prefix experiment is used. -/
theorem election_AV_unmarked_source_ENTIRE_literal_public_ROOTED_BLOCK_plain_ARRAY_ALL_positive_cells_count_original_GRAPH_orbits_and_ARE_integral
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ plain,electionAVPublicScalarUnmarkedProducer bound=some plain ∧ plain.length=bound+1 ∧
      ∀ n,0<n→n≤bound→
        let count:=electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing n)
        rationalPolynomialRead plain n=(count : Rat) ∧
        (rationalPolynomialRead plain n).den=1 ∧ (rationalPolynomialRead plain n).num=(count : Int) ∧
        (rationalPolynomialRead plain n).floor.toNat=count := by
  obtain ⟨plain,done,model⟩:=election_AV_unmarked_source_ENTIRE_literal_ROOTED_producer_actual_final_raw_BLOCK_and_plain_ARRAY_model_SAME_original_SOURCE env bound positive
  refine ⟨plain,done,model.1,?_⟩
  intro n nonzero within
  dsimp only
  have scalar:=election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits
    (finListing n) (⟨0,nonzero⟩ : Fin n) bound (by rw [fin_listing_length];exact within)
  rw [fin_listing_length] at scalar
  have counted:=(model.2 n within).trans scalar
  refine ⟨counted,?_,?_,?_⟩
  · rw [counted,←Rat.intCast_natCast,Rat.den_intCast]
  · rw [counted,←Rat.intCast_natCast,Rat.num_intCast]
  · rw [counted,←Rat.intCast_natCast,Rat.floor_intCast,Int.toNat_natCast]

end



section
open Classical

/-- No original proper support block can exist on the empty population;
this proves the actual B source constant, without changing empty graphs. -/
theorem election_AV_public_terms_ENTIRE_actual_WHOLE_B_scalar_constant_IS_ZERO (bound : Nat) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource false bound) 0=0 := by
  let vertices:=finListing 0
  let action:=electionAVOriginalMarkedGraphAction vertices
  let graphs:=electionBlockTreeOriginalMarkedGraphListing vertices
  have empty:∀ graph : ElectionBlockTreeOriginalMarkedGraph (Fin 0),False:=by
    intro graph
    obtain ⟨a,b,_,_,_⟩:=graph.snd.property.2
    exact Fin.elim0 a
  have noOrbit:∀ orbit : GroupActionOrbit action,False:=by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph=>exact empty graph
  have zero:=cardinality_empty ⟨groupActionOrbitListing action graphs⟩ noOrbit
  rw [cardinality_from_listing _ (groupActionOrbitListing action graphs)] at zero
  have count:=election_AV_degree_ENTIRE_original_WHOLE_B_scalar_coefficient_IS_true_MARKED_GRAPH_orbit_count vertices bound
    (by rw [fin_listing_length];exact Nat.zero_le bound)
  change electionAVOriginalMarkedGraphOrbitCount vertices=0 at zero
  rw [fin_listing_length,zero] at count
  exact count

/-- The SAME actual final plain expression has literal zero constant.
It is distinct from the original empty unmarked graph, whose count is one. -/
theorem election_AV_public_terms_ENTIRE_actual_literal_plain_SOURCE_zero_cell_IS_ZERO (bound : Nat) :
    electionAVCycleDegreeSeries (electionAVPublicUnmarkedActualSource bound) 0=0 := by
  have rooted:=election_AV_network_convergence_ENTIRE_positive_source_has_ZERO_constant _
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  unfold electionAVPublicUnmarkedActualSource
  rw [election_AV_projection_ENTIRE_ADD_ALL_original_degree_coefficients bound 0 (Nat.zero_le _)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [rooted,election_AV_public_terms_ENTIRE_actual_WHOLE_B_scalar_constant_IS_ZERO,
    election_AV_projection_ENTIRE_SCALE_ALL_original_degree_coefficients bound 0 (Nat.zero_le _),
    election_AV_projection_ENTIRE_MUL_ALL_original_degree_coefficients bound 0 (Nat.zero_le _)]
  change 0+(0+(-1)*(electionAVCycleDegreeSeries (electionBlockTreeActualRootedArticulationSource bound) 0*
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource true bound) 0+0))=0
  rw [rooted,Rat.zero_mul,Rat.add_zero,Rat.mul_zero,Rat.add_zero,Rat.add_zero]

/-- The literal public output convention at zero; positive terms are
the full original plain graph-isomorphism counts, not a grammar count. -/
noncomputable def electionAVPublicScalarTermCount (n : Nat) : Nat :=
  if n=0 then 0 else electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing n)

noncomputable def electionAVPublicScalarOriginalTerms (bound : Nat) : List Int :=
  List.ofFn (fun i : Fin (bound+1)=>(electionAVPublicScalarTermCount i.val : Int))

/-- Every actual returned cell, including zero, has its original
count. This is uniform in the cutoff and all vector positions. -/
theorem election_AV_public_terms_ENTIRE_literal_ROOTED_final_BLOCK_plain_ALL_cells_IS_original_count_with_actual_ZERO_convention
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ plain,electionAVPublicScalarUnmarkedProducer bound=some plain ∧ plain.length=bound+1 ∧
      ∀ n,n≤bound→rationalPolynomialRead plain n=(electionAVPublicScalarTermCount n : Rat) := by
  obtain ⟨plain,done,model⟩:=election_AV_unmarked_source_ENTIRE_literal_ROOTED_producer_actual_final_raw_BLOCK_and_plain_ARRAY_model_SAME_original_SOURCE env bound positive
  refine ⟨plain,done,model.1,?_⟩
  intro n within
  by_cases zero:n=0
  · subst n
    rw [model.2 0 (Nat.zero_le _),election_AV_public_terms_ENTIRE_actual_literal_plain_SOURCE_zero_cell_IS_ZERO]
    rfl
  · have scalar:=election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits
      (finListing n) (⟨0,by omega⟩ : Fin n) bound (by rw [fin_listing_length];exact within)
    rw [fin_listing_length] at scalar
    exact (model.2 n within).trans (by simpa only [electionAVPublicScalarTermCount,ite_eq_right zero] using scalar)

/-- At cold zero the actual final raw BLOCK has no key 1. The rooted
loop succeeds; its final b[1] read is precisely the failing operation. -/
theorem election_AV_public_terms_ENTIRE_literal_ROOTED_succeeds_at_ZERO_but_final_actual_b_ONE_is_missing
    (env : ElectionAVLiteralGlobalEnvironment) :
    electionAVPublicScalarUnmarkedProducer 0=none := by
  let rooted:=electionAVCycleDegreeVector 0 (electionBlockTreeActualRootedArticulationSource 0)
  have original:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees 0 (electionBlockTreeActualRootedArticulationSource 0)
  have nonempty:rooted≠[]:=by
    intro same
    have width:rooted.length=1:=original.1
    rw [same,List.length_nil] at width;omega
  obtain ⟨out,done,domain,_⟩:=election_AV_public_scalar_ENTIRE_actual_raw_B_Bprime_arrays_ALL_legal_LEVELS_HAVE_complete_original_Adams_models env 0
  rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty] at done
  obtain ⟨actual,actualDone⟩:∃ actual,electionAVPolynomialDefaultBlockLevels rooted=some actual:=by
    cases found:electionAVPolynomialDefaultBlockLevels rooted with
    | none=>rw [found] at done;cases done
    | some actual=>exact ⟨actual,rfl⟩
  rw [actualDone] at done
  have same:=election_AV_public_scalar_ENTIRE_rational_block_store_embedding_injective actual out (Option.some.inj done)
  have finalBlock:electionAVPolynomialDefaultBlockLevels rooted=some out:=actualDone.trans (congrArg some same)
  have missing:out 1=none:=by
    cases found:out 1 with
    | none=>rfl
    | some value=>have impossible:=(domain 1).mp ⟨value,found⟩;omega
  have produced:=(election_AV_public_convergence_ENTIRE_literal_initial_X_actual_N_PLUS_TWO_ROOTED_producer_RETURNS_SAME_genuine_original_A env 0).1
  rw [electionAVPublicScalarUnmarkedProducer,produced]
  change electionAVPublicScalarUnmarkedFinal rooted=none
  rw [electionAVPublicScalarUnmarkedFinal,finalBlock]
  dsimp only [Bind.bind,Option.bind]
  unfold electionAVBlockOutputColumn
  rw [missing]
  rfl

/-- Python Fraction.__int__ truncates its exact numerator/denominator
toward zero. No floor approximation replaces this source operation. -/
def electionAVPublicScalarFractionInt (value : Rat) : Int :=
  value.num.tdiv (value.den : Int)

inductive ElectionAVPublicScalarError where
  | keyError (key : Nat)
  | assertion (plain : RationalPolynomial)
  | indexError (message : String)

/-- Literal all-denominators assertion with the SAME plain payload,
followed by the actual ordered integer-list comprehension. -/
def electionAVPublicScalarAssertConvert (plain : RationalPolynomial) : Except ElectionAVPublicScalarError (List Int) :=
  if plain.all (fun value=>value.den==1) then .ok (plain.map electionAVPublicScalarFractionInt)
  else .error (.assertion plain)

theorem election_AV_public_terms_ENTIRE_actual_assert_ALL_denominators_then_Python_INT_comprehension_returns_original_terms
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ plain,electionAVPublicScalarUnmarkedProducer bound=some plain ∧
      (plain.all (fun value=>value.den==1))=true ∧
      electionAVPublicScalarAssertConvert plain=.ok (electionAVPublicScalarOriginalTerms bound) := by
  obtain ⟨plain,done,width,cells⟩:=election_AV_public_terms_ENTIRE_literal_ROOTED_final_BLOCK_plain_ALL_cells_IS_original_count_with_actual_ZERO_convention env bound positive
  have vector:plain=List.ofFn (fun i : Fin (bound+1)=>(electionAVPublicScalarTermCount i.val : Rat)):=by
    apply List.ext_getElem
    · rw [List.length_ofFn,width]
    · intro n inside right
      rw [List.getElem_ofFn,List.getElem_eq_getD]
      exact cells n (by omega)
  have integral:(plain.all (fun value=>value.den==1))=true:=by
    rw [vector]
    apply List.all_eq_true.mpr
    intro value member
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp member
    rw [←Rat.intCast_natCast,Rat.den_intCast]
    rfl
  refine ⟨plain,done,integral,?_⟩
  rw [electionAVPublicScalarAssertConvert,integral]
  apply congrArg Except.ok
  rw [vector,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_def]
  unfold electionAVPublicScalarFractionInt
  rw [←Rat.intCast_natCast,Rat.num_intCast,Rat.den_intCast]
  exact Int.tdiv_one _

theorem election_AV_public_terms_ENTIRE_original_terms_exact_length (bound : Nat) :
    (electionAVPublicScalarOriginalTerms bound).length=bound+1 := List.length_ofFn

theorem election_AV_public_terms_ENTIRE_original_terms_EVERY_containing_prefix (first last : Nat) (within : first≤last) :
    (electionAVPublicScalarOriginalTerms last).take (first+1)=electionAVPublicScalarOriginalTerms first := by
  apply List.ext_getElem
  · simp only [List.length_take,election_AV_public_terms_ENTIRE_original_terms_exact_length];omega
  · intro i left right
    simp only [List.getElem_take,electionAVPublicScalarOriginalTerms,List.getElem_ofFn]

theorem election_AV_public_terms_ENTIRE_original_terms_native_index (bound index : Nat) (within : index≤bound) :
    (electionAVPublicScalarOriginalTerms bound)[index]?=some (electionAVPublicScalarTermCount index : Int) := by
  rw [List.getElem?_eq_getElem (by rw [election_AV_public_terms_ENTIRE_original_terms_exact_length];omega)]
  simp only [electionAVPublicScalarOriginalTerms,List.getElem_ofFn]

/-- Only the actual terms key is written. The independent other global
fields are retained exactly; no cache contents are trusted in the port. -/
structure ElectionAVPublicScalarState (Other : Type) where
  terms : Option (List Int)
  other : Other

structure ElectionAVPublicScalarReply (Other : Type) where
  cache : ElectionAVPublicScalarState Other
  value : Except ElectionAVPublicScalarError (List Int)

def electionAVPublicScalarCold {Other : Type} (other : Other) : ElectionAVPublicScalarState Other := ⟨none,other⟩

/-- Actual cache MISS body: execute the literal producer, assert ALL
denominators, convert in order, then store exactly the returned terms.
The zero failure and assertion preserve the existing cache. -/
def electionAVPublicScalarMiss {Other : Type} (bound : Nat) (state : ElectionAVPublicScalarState Other) : ElectionAVPublicScalarReply Other :=
  match electionAVPublicScalarUnmarkedProducer bound with
  | none=>⟨state,.error (.keyError 1)⟩
  | some plain=>match electionAVPublicScalarAssertConvert plain with
    | .error error=>⟨state,.error error⟩
    | .ok terms=>⟨{state with terms:=some terms},.ok terms⟩

/-- Literal public guard/read/length-test/slice/miss schedule. Negative
requests return before reading terms; an undersized cache is recomputed. -/
def electionAVPublicScalarQuery {Other : Type} (request : Int) (state : ElectionAVPublicScalarState Other) : ElectionAVPublicScalarReply Other :=
  if request<0 then ⟨state,.ok []⟩ else
    match state.terms with
    | none=>electionAVPublicScalarMiss request.toNat state
    | some old=>if request.toNat<old.length then ⟨state,.ok (old.take (request.toNat+1))⟩
      else electionAVPublicScalarMiss request.toNat state

def ElectionAVPublicScalarCacheModels {Other : Type} (state : ElectionAVPublicScalarState Other) : Prop :=
  ∀ terms,state.terms=some terms→∃ bound,0<bound ∧ terms=electionAVPublicScalarOriginalTerms bound

theorem election_AV_public_terms_ENTIRE_cold_cache_has_NO_assumed_stored_terms {Other : Type} (other : Other) :
    ElectionAVPublicScalarCacheModels (electionAVPublicScalarCold other) := by
  intro terms impossible
  cases impossible

/-- The actual MISS is proved from the literal producer and conversion,
not from a cached count table or supplied successful computation. -/
theorem election_AV_public_terms_ENTIRE_actual_positive_MISS_executes_SAME_producer_assertion_conversion_store_and_return
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound)
    {Other : Type} (state : ElectionAVPublicScalarState Other) :
    electionAVPublicScalarMiss bound state=
      ⟨{state with terms:=some (electionAVPublicScalarOriginalTerms bound)},.ok (electionAVPublicScalarOriginalTerms bound)⟩ := by
  obtain ⟨plain,done,_,converted⟩:=election_AV_public_terms_ENTIRE_actual_assert_ALL_denominators_then_Python_INT_comprehension_returns_original_terms env bound positive
  rw [electionAVPublicScalarMiss,done]
  dsimp only
  rw [converted]

theorem election_AV_public_terms_ENTIRE_actual_ZERO_MISS_raises_original_b_ONE_KeyError_without_cache_write
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionAVPublicScalarState Other) :
    electionAVPublicScalarMiss 0 state=⟨state,.error (.keyError 1)⟩ := by
  rw [electionAVPublicScalarMiss,election_AV_public_terms_ENTIRE_literal_ROOTED_succeeds_at_ZERO_but_final_actual_b_ONE_is_missing env]

theorem election_AV_public_terms_ENTIRE_actual_negative_guard_returns_EMPTY_before_any_cache_or_body
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionAVPublicScalarState Other) :
    electionAVPublicScalarQuery request state=⟨state,.ok []⟩ := by
  rw [electionAVPublicScalarQuery,ite_eq_left negative]

theorem election_AV_public_terms_ENTIRE_actual_warm_HIT_returns_SAME_prefix_and_identical_ALL_global_state
    {Other : Type} (request : Int) (nonnegative : 0≤request) (state : ElectionAVPublicScalarState Other)
    (old : List Int) (stored : state.terms=some old) (within : request.toNat<old.length) :
    electionAVPublicScalarQuery request state=⟨state,.ok (old.take (request.toNat+1))⟩ := by
  rw [electionAVPublicScalarQuery,ite_eq_right (by omega),stored]
  dsimp only
  rw [ite_eq_left within]

theorem election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (bound : Nat) (positive : 0<bound)
    (state : ElectionAVPublicScalarState Other) (safe : ElectionAVPublicScalarCacheModels state) :
    (electionAVPublicScalarQuery (bound:Int) state).value=.ok (electionAVPublicScalarOriginalTerms bound) ∧
    ElectionAVPublicScalarCacheModels (electionAVPublicScalarQuery (bound:Int) state).cache ∧
    (electionAVPublicScalarQuery (bound:Int) state).cache.other=state.other := by
  have nonnegative:¬(bound:Int)<0:=by omega
  have miss:electionAVPublicScalarMiss bound state=
      ⟨{state with terms:=some (electionAVPublicScalarOriginalTerms bound)},.ok (electionAVPublicScalarOriginalTerms bound)⟩:=
    election_AV_public_terms_ENTIRE_actual_positive_MISS_executes_SAME_producer_assertion_conversion_store_and_return env bound positive state
  have missSafe:ElectionAVPublicScalarCacheModels {state with terms:=some (electionAVPublicScalarOriginalTerms bound)}:=by
    intro terms found
    exact ⟨bound,positive,(Option.some.inj found).symm⟩
  rw [electionAVPublicScalarQuery,ite_eq_right nonnegative,Int.toNat_natCast]
  cases found:state.terms with
  | none=>rw [miss];exact ⟨rfl,missSafe,rfl⟩
  | some old=>
    dsimp only
    by_cases within:bound<old.length
    · rw [ite_eq_left within]
      obtain ⟨storedBound,_,original⟩:=safe old found
      have fits:bound≤storedBound:=by rw [original,election_AV_public_terms_ENTIRE_original_terms_exact_length] at within;omega
      have rowPrefix:old.take (bound+1)=electionAVPublicScalarOriginalTerms bound:=
        (congrArg (fun row:List Int=>row.take (bound+1)) original).trans
          (election_AV_public_terms_ENTIRE_original_terms_EVERY_containing_prefix bound storedBound fits)
      exact ⟨congrArg Except.ok rowPrefix,safe,rfl⟩
    · rw [ite_eq_right within,miss];exact ⟨rfl,missSafe,rfl⟩

theorem election_AV_public_terms_ENTIRE_actual_ZERO_query_cold_error_or_warm_ZERO_prefix_and_identical_ALL_global_state
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionAVPublicScalarState Other)
    (safe : ElectionAVPublicScalarCacheModels state) :
    electionAVPublicScalarQuery 0 state=
      match state.terms with
      | none=>⟨state,.error (.keyError 1)⟩
      | some _=>⟨state,.ok [0]⟩ := by
  rw [electionAVPublicScalarQuery,ite_eq_right (by omega : ¬(0:Int)<0)]
  cases found:state.terms with
  | none=>exact election_AV_public_terms_ENTIRE_actual_ZERO_MISS_raises_original_b_ONE_KeyError_without_cache_write env state
  | some old=>
    dsimp only
    obtain ⟨storedBound,positive,original⟩:=safe old found
    have fits:0<old.length:=by rw [original,election_AV_public_terms_ENTIRE_original_terms_exact_length];omega
    change (if 0<old.length then ⟨state,.ok (old.take 1)⟩ else electionAVPublicScalarMiss 0 state)=_
    rw [ite_eq_left fits]
    apply congrArg (fun values=>({cache:=state,value:=Except.ok values} : ElectionAVPublicScalarReply Other))
    exact (congrArg (fun row:List Int=>row.take 1) original).trans
      (election_AV_public_terms_ENTIRE_original_terms_EVERY_containing_prefix 0 storedBound (Nat.zero_le _))

theorem election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (request : Int) (state : ElectionAVPublicScalarState Other)
    (safe : ElectionAVPublicScalarCacheModels state) :
    ElectionAVPublicScalarCacheModels (electionAVPublicScalarQuery request state).cache ∧
      (electionAVPublicScalarQuery request state).cache.other=state.other := by
  by_cases negative:request<0
  · rw [election_AV_public_terms_ENTIRE_actual_negative_guard_returns_EMPTY_before_any_cache_or_body request negative state]
    exact ⟨safe,rfl⟩
  · have cast:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
    by_cases zero:request=0
    · subst request
      rw [election_AV_public_terms_ENTIRE_actual_ZERO_query_cold_error_or_warm_ZERO_prefix_and_identical_ALL_global_state env state safe]
      cases state.terms <;> exact ⟨safe,rfl⟩
    · rw [←cast]
      exact (election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals env request.toNat (by omega) state safe).2

def electionAVPublicScalarHistory {Other : Type} : List Int→ElectionAVPublicScalarState Other→ElectionAVPublicScalarState Other
  | [],state=>state
  | request::rest,state=>electionAVPublicScalarHistory rest (electionAVPublicScalarQuery request state).cache

/-- Cache contents are DERIVED through every cold hit/miss/error history;
no stored count or successful-call premise enters the final theorem. -/
theorem election_AV_public_terms_ENTIRE_ALL_cold_public_histories_DERIVE_cache_safety_and_frame_ALL_other_globals
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List Int) (other : Other) :
    ElectionAVPublicScalarCacheModels (electionAVPublicScalarHistory requests (electionAVPublicScalarCold other)) ∧
      (electionAVPublicScalarHistory requests (electionAVPublicScalarCold other)).other=other := by
  have general:∀ requests (state : ElectionAVPublicScalarState Other),ElectionAVPublicScalarCacheModels state→
      ElectionAVPublicScalarCacheModels (electionAVPublicScalarHistory requests state) ∧
      (electionAVPublicScalarHistory requests state).other=state.other:=by
    intro requests
    induction requests with
    | nil=>intro state safe;exact ⟨safe,rfl⟩
    | cons request rest ih=>
      intro state safe
      have next:=election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields env request state safe
      have tail:=ih (electionAVPublicScalarQuery request state).cache next.1
      exact ⟨tail.1,tail.2.trans next.2⟩
  exact general requests (electionAVPublicScalarCold other) (election_AV_public_terms_ENTIRE_cold_cache_has_NO_assumed_stored_terms other)

theorem election_AV_public_terms_ENTIRE_after_EVERY_actual_cold_history_positive_public_request_RETURNS_complete_original_GRAPH_terms
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List Int) (other : Other)
    (bound : Nat) (positive : 0<bound) :
    (electionAVPublicScalarQuery (bound:Int) (electionAVPublicScalarHistory requests (electionAVPublicScalarCold other))).value=
      .ok (electionAVPublicScalarOriginalTerms bound) ∧
    (electionAVPublicScalarQuery (bound:Int) (electionAVPublicScalarHistory requests (electionAVPublicScalarCold other))).cache.other=other := by
  have history:=election_AV_public_terms_ENTIRE_ALL_cold_public_histories_DERIVE_cache_safety_and_frame_ALL_other_globals env requests other
  have query:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
    env bound positive _ history.1
  exact ⟨query.1,query.2.2.trans history.2⟩

/-- Exact Python list indexing, including negative indices and the
original IndexError message. The public wrapper indexes AFTER its call. -/
def electionAVPublicScalarPythonIndex (terms : List Int) (request : Int) : Except ElectionAVPublicScalarError Int :=
  let index:=if request<0 then (terms.length:Int)+request else request
  if index<0 then .error (.indexError "list index out of range") else
    match terms[index.toNat]? with
    | none=>.error (.indexError "list index out of range")
    | some value=>.ok value

structure ElectionAVPublicScalarCountReply (Other : Type) where
  cache : ElectionAVPublicScalarState Other
  value : Except ElectionAVPublicScalarError Int

/-- Literal count_nonisomorphic_strong_all_valid_closed(n): preserve
all effects of the sequence call, then index its SAME actual return. -/
def electionAVPublicScalarCountQuery {Other : Type} (request : Int) (state : ElectionAVPublicScalarState Other) : ElectionAVPublicScalarCountReply Other :=
  let reply:=electionAVPublicScalarQuery request state
  ⟨reply.cache,reply.value.bind (fun terms=>electionAVPublicScalarPythonIndex terms request)⟩

theorem election_AV_public_terms_ENTIRE_actual_count_WRAPPER_retains_SAME_sequence_cache_before_indexing
    {Other : Type} (request : Int) (state : ElectionAVPublicScalarState Other) :
    (electionAVPublicScalarCountQuery request state).cache=(electionAVPublicScalarQuery request state).cache := rfl

theorem election_AV_public_terms_ENTIRE_actual_count_WRAPPER_positive_index_RETURNS_original_GRAPH_orbit_count
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (bound : Nat) (positive : 0<bound)
    (state : ElectionAVPublicScalarState Other) (safe : ElectionAVPublicScalarCacheModels state) :
    (electionAVPublicScalarCountQuery (bound:Int) state).value=
      .ok (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing bound) : Int) := by
  have query:=(election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals env bound positive state safe).1
  change Except.bind _ _=_
  rw [query]
  change electionAVPublicScalarPythonIndex (electionAVPublicScalarOriginalTerms bound) (bound:Int)=_
  rw [electionAVPublicScalarPythonIndex,ite_eq_right (by omega : ¬(bound:Int)<0),ite_eq_right (by omega : ¬(bound:Int)<0),Int.toNat_natCast,
    election_AV_public_terms_ENTIRE_original_terms_native_index bound bound (Nat.le_refl _)]
  change Except.ok (electionAVPublicScalarTermCount bound:Int)=_
  rw [electionAVPublicScalarTermCount,ite_eq_right (by omega : bound≠0)]

theorem election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionAVPublicScalarState Other) :
    electionAVPublicScalarCountQuery request state=⟨state,.error (.indexError "list index out of range")⟩ := by
  unfold electionAVPublicScalarCountQuery
  rw [election_AV_public_terms_ENTIRE_actual_negative_guard_returns_EMPTY_before_any_cache_or_body request negative state]
  change ({cache:=state,value:=electionAVPublicScalarPythonIndex [] request} : ElectionAVPublicScalarCountReply Other)=_
  rw [electionAVPublicScalarPythonIndex,ite_eq_left negative]
  simp only [List.length_nil,Int.natCast_zero,Int.zero_add]
  rw [ite_eq_left negative]

theorem election_AV_public_terms_ENTIRE_actual_count_WRAPPER_ZERO_retains_original_cold_KeyError_or_warm_ZERO
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionAVPublicScalarState Other)
    (safe : ElectionAVPublicScalarCacheModels state) :
    electionAVPublicScalarCountQuery 0 state=
      match state.terms with
      | none=>⟨state,.error (.keyError 1)⟩
      | some _=>⟨state,.ok 0⟩ := by
  unfold electionAVPublicScalarCountQuery
  rw [election_AV_public_terms_ENTIRE_actual_ZERO_query_cold_error_or_warm_ZERO_prefix_and_identical_ALL_global_state env state safe]
  cases state.terms <;> rfl

/-- SAME complete previously verified shared PARTS/native runtime, with
the independent scalar terms dictionary added as its own source field. -/
abbrev ElectionAVPublicScalarJoinedState (Other : Type) :=
  ElectionAVPublicScalarState (ElectionPartsRuntimeState Other)

inductive ElectionAVPublicScalarJoinedRequest where
  | lower (request : ElectionPartsPublicRequest)
  | sequence (request : Int)
  | count (request : Int)

noncomputable def electionAVPublicScalarJoinedStep {Other : Type} (state : ElectionAVPublicScalarJoinedState Other) :
    ElectionAVPublicScalarJoinedRequest→ElectionAVPublicScalarJoinedState Other
  | .lower request=>{state with other:=electionPartsPublicStep state.other request}
  | .sequence request=>(electionAVPublicScalarQuery request state).cache
  | .count request=>(electionAVPublicScalarCountQuery request state).cache

def ElectionAVPublicScalarJoinedModels {Other : Type} (state : ElectionAVPublicScalarJoinedState Other) : Prop :=
  ElectionAVPublicScalarCacheModels state ∧ ElectionCFGGlobalModels state.other

noncomputable def electionAVPublicScalarJoinedCold {Other : Type} : ElectionAVPublicScalarJoinedState Other :=
  electionAVPublicScalarCold (electionPartsPublicHistory [])

theorem election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionAVPublicScalarJoinedState Other)
    (models : ElectionAVPublicScalarJoinedModels state) (request : ElectionAVPublicScalarJoinedRequest) :
    ElectionAVPublicScalarJoinedModels (electionAVPublicScalarJoinedStep state request) := by
  cases request with
  | lower request=>
    exact ⟨models.1,election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models state.other models.2 request⟩
  | sequence request=>
    have next:=election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields env request state models.1
    refine ⟨next.1,?_⟩
    change ElectionCFGGlobalModels (electionAVPublicScalarQuery request state).cache.other
    rw [next.2];exact models.2
  | count request=>
    have next:=election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields env request state models.1
    refine ⟨next.1,?_⟩
    change ElectionCFGGlobalModels (electionAVPublicScalarQuery request state).cache.other
    rw [next.2];exact models.2

noncomputable def electionAVPublicScalarJoinedHistory {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest) : ElectionAVPublicScalarJoinedState Other :=
  requests.foldl electionAVPublicScalarJoinedStep electionAVPublicScalarJoinedCold

/-- Arbitrary actual scalar SEQUENCE/COUNT calls and the complete
existing PARTS/native APIs may interleave. Cold execution DERIVES both
cache models; scalar calls preserve every lower field, lower calls the
entire scalar terms dictionary. No grammar or cache-content premise. -/
theorem election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest) :
    ElectionAVPublicScalarJoinedModels (electionAVPublicScalarJoinedHistory (Other:=Other) requests) := by
  have loop:∀ (requests : List ElectionAVPublicScalarJoinedRequest) (state : ElectionAVPublicScalarJoinedState Other),ElectionAVPublicScalarJoinedModels state→
      ElectionAVPublicScalarJoinedModels (requests.foldl electionAVPublicScalarJoinedStep state):=by
    intro requests
    induction requests with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches env state models request)
  exact loop requests electionAVPublicScalarJoinedCold
    ⟨election_AV_public_terms_ENTIRE_cold_cache_has_NO_assumed_stored_terms _,
      election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models []⟩

/-- END-TO-END public scalar SEQUENCE and COUNT after EVERY actual
mixed cold history. All literal loops, reads, assertions, conversion,
hit/miss/slice/write and wrapper indexing are joined to original graphs. -/
theorem election_AV_public_terms_ENTIRE_after_EVERY_mixed_actual_HISTORY_closed_SEQUENCE_and_COUNT_return_original_unmarked_GRAPH_orbits
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest)
    (bound : Nat) (positive : 0<bound) :
    let state:=electionAVPublicScalarJoinedHistory (Other:=Other) requests
    (electionAVPublicScalarQuery (bound:Int) state).value=.ok (electionAVPublicScalarOriginalTerms bound) ∧
    (electionAVPublicScalarCountQuery (bound:Int) state).value=.ok (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing bound) : Int) ∧
    ElectionAVPublicScalarJoinedModels (electionAVPublicScalarQuery (bound:Int) state).cache ∧
    (electionAVPublicScalarQuery (bound:Int) state).cache.other=state.other := by
  dsimp only
  let state:=electionAVPublicScalarJoinedHistory (Other:=Other) requests
  have models:=election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models env (Other:=Other) requests
  have sequence:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals env bound positive state models.1
  have count:=election_AV_public_terms_ENTIRE_actual_count_WRAPPER_positive_index_RETURNS_original_GRAPH_orbit_count env bound positive state models.1
  refine ⟨sequence.1,count,⟨sequence.2.1,?_⟩,sequence.2.2⟩
  rw [sequence.2.2];exact models.2

theorem election_AV_public_terms_ENTIRE_actual_ALL_lower_PARTS_native_requests_preserve_ENTIRE_scalar_terms_dictionary
    {Other : Type} (state : ElectionAVPublicScalarJoinedState Other) (request : ElectionPartsPublicRequest) :
    (electionAVPublicScalarJoinedStep state (.lower request)).terms=state.terms := rfl

/-- Previously proved full CFG/election entrypoints still return their
original graphs and exact rooted-effect replay after arbitrary new
closed scalar sequence/count calls, clears and native helper calls. -/
theorem election_AV_public_terms_ENTIRE_after_EVERY_mixed_actual_HISTORY_BOTH_existing_CFG_entrypoints_KEEP_original_GRAPH_counts_and_ROOTED_replay
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest)
    (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool) :
    let state:=(electionAVPublicScalarJoinedHistory (Other:=Other) requests).other
    let reply:=electionPartsGlobalPublicQuery mode bound loops state
    reply.value=some (.ok (electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)) ∧
      ElectionCFGGlobalModels reply.cache ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  dsimp only
  have models:=election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models env (Other:=Other) requests
  have original:=election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD
    mode bound loops _ models.2
  exact ⟨original.1,original.2.1,original.2.2.2.2.1⟩

/-- The source's genuine boundary behaviors hold after EVERY actual
mixed history: negative sequence gives [], its count wrapper raises the
exact IndexError, cold zero raises KeyError(1), and warm zero returns 0.
The original empty graph count is not changed by these API conventions. -/
theorem election_AV_public_terms_ENTIRE_after_EVERY_mixed_actual_HISTORY_original_negative_cold_ZERO_and_warm_ZERO_API_behaviors
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest) :
    let state:=electionAVPublicScalarJoinedHistory (Other:=Other) requests
    (electionAVPublicScalarQuery 0 state=
      match state.terms with | none=>⟨state,.error (.keyError 1)⟩ | some _=>⟨state,.ok [0]⟩) ∧
    (electionAVPublicScalarCountQuery 0 state=
      match state.terms with | none=>⟨state,.error (.keyError 1)⟩ | some _=>⟨state,.ok 0⟩) ∧
    ∀ request,request<0→electionAVPublicScalarQuery request state=⟨state,.ok []⟩ ∧
      electionAVPublicScalarCountQuery request state=⟨state,.error (.indexError "list index out of range")⟩ := by
  dsimp only
  have models:=election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models env (Other:=Other) requests
  refine ⟨election_AV_public_terms_ENTIRE_actual_ZERO_query_cold_error_or_warm_ZERO_prefix_and_identical_ALL_global_state env _ models.1,
    election_AV_public_terms_ENTIRE_actual_count_WRAPPER_ZERO_retains_original_cold_KeyError_or_warm_ZERO env _ models.1,?_⟩
  intro request negative
  exact ⟨election_AV_public_terms_ENTIRE_actual_negative_guard_returns_EMPTY_before_any_cache_or_body request negative _,
    election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change request negative _⟩

end



section
open Classical

/-- Actual normalized rooted SOURCE getters, with the manuscript's
one-unit centralizer correction and EVERY private cycle partition. -/
def electionAVFixedPointLiftSourceSum (size : Nat) (rooted : ElectionRationalCycleTable) : Rat :=
  ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition=>
    electionRationalCycleGet rooted (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition))*
      mkRat 1 (partition.val 1+1))).sum

noncomputable def electionAVDerangementLiftSourceSum (size : Nat) (blocks : ElectionRationalCycleTable) : Rat :=
  ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>partition.val 1=0)).elements.map
    (fun partition=>electionRationalCycleGet blocks (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition.val)))).sum

/-- Join the already-proved ENTIRE original fixed-point contribution to
the SAME actual F(C) producer, at every containing cutoff. -/
theorem election_AV_fixed_point_lift_ENTIRE_original_fixed_point_contribution_IS_actual_F_C_SOURCE_with_exact_unit_divisor
    (size bound : Nat) (within : size≤bound) :
    ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>0<partition.val 1)).elements.map
      (fun partition=>electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile (size+1) partition.val))).sum=
      electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult bound) := by
  rw [election_original_rooted_ENTIRE_fixed_point_burnside_contribution]
  unfold electionAVFixedPointLiftSourceSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_original_rooted_ENTIRE_actual_source_result_count,cycle_partition_numeric_profile_weight,ite_eq_left within]

/-- The literal p1-shift really kills BOTH A terms on every derangement
profile. Its surviving B is the SAME original whole block source. -/
theorem election_AV_fixed_point_lift_ENTIRE_literal_plain_DERANGEMENT_get_IS_SAME_actual_WHOLE_B_SOURCE
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound)
    (absent : profile.multiplicity 1=0) :
    electionRationalCycleGet (electionAVPublicUnmarkedActualSource bound) (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionBOriginalWholeTotalSource false bound) (unrestrictedCycleProfileWord profile) := by
  have fits:(unrestrictedCycleProfileWord profile).sum≤bound:=by rw [unrestricted_profile_word_weight];exact within
  have unique:∀ table,table∈[electionBlockTreeActualRootedArticulationSource bound,electionBOriginalWholeTotalSource false bound,
      electionRationalCycleScale bound (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound)
        (electionBOriginalWholeTotalSource true bound)) (-1)]→electionRationalCycleUnique table:=by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact election_rational_cycle_ENTIRE_mul_unique _ _ _
    · exact election_rational_cycle_ENTIRE_compose_unique _ _ _
    · exact election_rational_cycle_ENTIRE_scale_unique _ _ _ (election_rational_cycle_ENTIRE_mul_unique _ _ _)
  unfold electionAVPublicUnmarkedActualSource
  rw [election_rational_cycle_ENTIRE_add_get bound _ unique,ite_eq_left fits]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_head_product_ENTIRE_actual_rooted_X_SOURCE_getter_IS_WHOLE_numeric_stock bound profile within,
    election_rational_cycle_ENTIRE_scale_get bound _ _ (election_rational_cycle_ENTIRE_mul_unique _ _ _),ite_eq_left fits,
    election_AV_incidence_source_ENTIRE_literal_A_times_Bprime_get_IS_actual_pONE_shift bound profile within,
    ite_eq_right (by omega : ¬0<profile.multiplicity 1)]
  unfold electionHeadGenuineRootedXNumericCount
  rw [absent,Nat.zero_mul,Int.natCast_zero,Rat.zero_mkRat,Rat.mul_zero,Rat.add_zero,Rat.zero_add]

/-- Complete scalar specialization keeps EVERY cycle type. The actual
plain expression and its independent positive representative have the
same observations, rather than an assumed alphabet or grammar. -/
theorem election_AV_fixed_point_lift_ENTIRE_actual_plain_scalar_IS_complete_cycle_partition_get_sum
    (bound n : Nat) (within : n≤bound) :
    electionAVCycleDegreeSeries (electionAVPublicUnmarkedActualSource bound) n=
      ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition=>
        electionRationalCycleGet (electionAVPublicUnmarkedActualSource bound)
          (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)))).sum := by
  obtain ⟨unique,ordered,positive,bounded⟩:=election_AV_unmarked_source_ENTIRE_SAME_plain_count_representative_dictionary_unique_ordered_positive_and_bounded bound
  have same:=election_AV_unmarked_source_ENTIRE_literal_plain_and_independent_count_source_have_SAME_ALL_word_observations bound
    (fun word=>if word.sum=n then 1 else 0)
  have projected:=election_AV_degree_ENTIRE_original_sparse_source_IS_complete_CYCLE_PARTITION_sum bound n within
    (electionAVPublicUnmarkedCountSource bound) unique ordered positive bounded
  refine same.trans (projected.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have actualUnique:electionRationalCycleUnique (electionAVPublicUnmarkedActualSource bound):=election_rational_cycle_ENTIRE_add_unique bound _
  have wordSame:=election_AV_unmarked_source_ENTIRE_literal_plain_and_independent_count_source_have_SAME_ALL_word_observations bound
    (fun word=>if word=unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition) then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,election_rational_cycle_ENTIRE_observation_actual_get _ unique] at wordSame
  exact wordSame.symm

/-- All original NONEMPTY graph orbits are the actual rooted lift plus
the actual derangement-only whole B source. No permutation-fixed graph
scan, missing cycle type, or grammar/count premise is introduced. -/
theorem election_AV_fixed_point_lift_ENTIRE_original_UNMARKED_GRAPH_orbit_count_IS_actual_fixed_point_F_C_plus_DERANGEMENT_B_SOURCE
    (size : Nat) :
    (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing (size+1)) : Rat)=
      electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult size)+
      electionAVDerangementLiftSourceSum size (electionBOriginalWholeTotalSource false (size+1)) := by
  let weight:=fun partition : CyclePartition (size+1)=>electionRationalCycleGet (electionAVPublicUnmarkedActualSource (size+1))
    (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition))
  have counted:=election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits
    (finListing (size+1)) (⟨0,by omega⟩ : Fin (size+1)) (size+1) (by rw [fin_listing_length];exact Nat.le_refl _)
  rw [fin_listing_length] at counted
  have full:=election_AV_fixed_point_lift_ENTIRE_actual_plain_scalar_IS_complete_cycle_partition_get_sum (size+1) (size+1) (Nat.le_refl _)
  have split:((oeisArithmeticCyclePartitionListing (size+1)).elements.map weight).sum=
      ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>0<partition.val 1)).elements.map (fun partition=>weight partition.val)).sum+
      ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>partition.val 1=0)).elements.map (fun partition=>weight partition.val)).sum:=by
    rw [weighted_subtype_sum_rational,weighted_subtype_sum_rational]
    refine Eq.trans ?_ (election_sparse_rational_ENTIRE_sum_add _ _ _)
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    by_cases present:0<partition.val 1
    · rw [ite_eq_left present,ite_eq_right (by omega : partition.val 1≠0),Rat.add_zero]
    · rw [ite_eq_right present,ite_eq_left (by omega : partition.val 1=0),Rat.zero_add]
  have fixed:((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>0<partition.val 1)).elements.map
      (fun partition=>weight partition.val)).sum=
      electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult size):=by
    refine Eq.trans ?_ (election_AV_fixed_point_lift_ENTIRE_original_fixed_point_contribution_IS_actual_F_C_SOURCE_with_exact_unit_divisor size size (Nat.le_refl _))
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    exact election_AV_unmarked_source_ENTIRE_ALL_positive_profiles_literal_plain_get_IS_normalized_original_graph_count (size+1) _
      (by rw [cycle_partition_numeric_profile_weight];omega) (by rw [cycle_partition_numeric_profile_weight];exact Nat.le_refl _)
  have derangement:((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>partition.val 1=0)).elements.map
      (fun partition=>weight partition.val)).sum=
      electionAVDerangementLiftSourceSum size (electionBOriginalWholeTotalSource false (size+1)):=by
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    exact election_AV_fixed_point_lift_ENTIRE_literal_plain_DERANGEMENT_get_IS_SAME_actual_WHOLE_B_SOURCE (size+1) _
      (by rw [cycle_partition_numeric_profile_weight];exact Nat.le_refl _) partition.property
  exact counted.symm.trans (full.trans (split.trans (congr (congrArg Rat.add fixed) derangement)))

/-- The actual shared ROOTED helper gives the manuscript's ENTIRE
fixed-point contribution after arbitrary FOUR-API cold histories. -/
theorem election_AV_fixed_point_lift_ENTIRE_actual_shared_ROOTED_cache_ALL_histories_fixed_point_contribution
    (requests : List ElectionAVSourceFixedMixedRequest) (size : Nat) :
    electionAVFixedPointLiftSourceSum size
      (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).value=
      electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult size) := by
  unfold electionAVFixedPointLiftSourceSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_AV_source_fixed_ENTIRE_actual_ROOTED_query_AFTER_ALL_FOUR_API_histories_COUNTS_original_GRAPH,
    election_original_rooted_ENTIRE_actual_source_result_count]

/-- One ACTUAL returned derangement dictionary supplies ALL remaining
cycle types at once; its model is derived from the literal cold history. -/
theorem election_AV_fixed_point_lift_ENTIRE_actual_ROOTED_then_single_DERANGEMENT_memo_query_returns_ALL_source_terms_and_original_UNMARKED_orbit_count
    (requests : List ElectionAVSourceFixedMixedRequest) (size : Nat) :
    ∃ dictionary,
      (electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower ((size+1:Nat):Int)).value=some (.ok dictionary) ∧
      electionAVDerangementTermsAssertion (size+1) dictionary=true ∧
      (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing (size+1)) : Rat)=
        electionAVFixedPointLiftSourceSum size
          (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).value+
        electionAVDerangementLiftSourceSum size dictionary.terms := by
  have called:=election_AV_source_fixed_ENTIRE_actual_INDEX_query_AFTER_ALL_FOUR_API_histories_RETURNS_complete_original_WORD_counts_or_exact_error
    (requests++[.rooted size]) ((size+1:Nat):Int)
  rw [ite_eq_right (by omega : ¬((size+1:Nat):Int)<1)] at called
  obtain ⟨dictionary,done,models⟩:=called
  refine ⟨dictionary,done,?_,?_⟩
  · simpa only [Int.toNat_natCast] using models.2.1
  · rw [election_AV_fixed_point_lift_ENTIRE_actual_shared_ROOTED_cache_ALL_histories_fixed_point_contribution,
      election_AV_fixed_point_lift_ENTIRE_original_UNMARKED_GRAPH_orbit_count_IS_actual_fixed_point_F_C_plus_DERANGEMENT_B_SOURCE]
    apply congrArg (fun value=>electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult size)+value)
    unfold electionAVDerangementLiftSourceSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    have unitFree:1∉unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition.val):=by
      intro member
      have present:=List.count_pos_iff.mpr member
      rw [unrestricted_profile_word_multiplicity] at present
      change 0<partition.val.val 1 at present
      omega
    have mass:(unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition.val)).sum=size+1:=by
      rw [unrestricted_profile_word_weight,cycle_partition_numeric_profile_weight]
    have getter:=models.2.2 (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition.val))
    rw [Int.toNat_natCast,mass,ite_eq_left rfl,
      election_B_level_ENTIRE_actual_literal_TOTAL_level_ONE_getter_ON_all_unit_free_WORDS_IS_full_original_WHOLE_source false (size+1) _ unitFree] at getter
    exact getter.symm

/-- The next memo really receives the cache returned by the preceding
actual ROOTED call. The three independent native memos are retained. -/
theorem election_AV_fixed_point_lift_ENTIRE_actual_ROOTED_then_DERANGEMENT_schedule_uses_SAME_returned_ROOTED_store
    (requests : List ElectionAVSourceFixedMixedRequest) (size : Nat) :
    (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower.rooted=
      (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).cache := by
  rw [electionAVSourceFixedMixedHistory,List.foldl_append]
  rfl

/-- EACH original full fixed-point cycle type is handled by the real
source-fixed tuple lru and the exact same rooted Fraction/int branch.
The private profile has exactly one fewer unit, not a chosen grammar. -/
theorem election_AV_fixed_point_lift_ENTIRE_EVERY_original_fixed_point_type_actual_SOURCE_FIXED_memo_native_INT_IS_SAME_ROOTED_source_getter
    (requests : List ElectionAVSourceFixedMixedRequest) (size : Nat) (partition : CyclePartition (size+1))
    (present : 0<partition.val 1) :
    let word:=unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition)
    (electionAVSourceFixedMemoQuery (electionAVSourceFixedMixedHistory requests) word).value=
      some (.ok (electionAVSourceFixedRootedNativeInt
        (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).value word)) := by
  dsimp only
  let word:=unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size+1) partition)
  have positive:∀ length,length∈word→0<length:=unrestricted_profile_word_positive _
  have ordered:word.Pairwise (·≤·):=ggf_profile_word_ordered _
  have unit:1∈word:=by
    apply List.count_pos_iff.mp
    rw [unrestricted_profile_word_multiplicity]
    exact present
  have nonempty:word≠[]:=by intro same;rw [same] at unit;cases unit
  have count:=election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_AFTER_ALL_FOUR_API_histories_original_WORD_counts_or_exact_private_empty_error requests word positive ordered
  rw [ite_eq_right nonempty] at count
  have native:=election_AV_source_fixed_ENTIRE_actual_ROOTED_branch_DENOMINATOR_assertion_numerator_and_native_INT_ARE_original_count
    (electionAVSourceFixedMixedHistory requests).lower.lower.rooted
    (election_AV_source_fixed_ENTIRE_ALL_actual_FOUR_API_mixed_histories_FROM_cold_DERIVE_complete_cache_semantics requests).1.1.1 word positive ordered unit
  have degree:word.sum-1=size:=by rw [unrestricted_profile_word_weight,cycle_partition_numeric_profile_weight];omega
  rw [degree] at native
  exact count.trans (congrArg (fun value:Int=>some (Except.ok value)) native.2.2.symm)

/-- The literal closed scalar COUNT returns the SAME original integer
as the manuscript's exact rooted-lift plus one derangement dictionary.
Both actual API histories are arbitrary; no cache-content/count premise. -/
theorem election_AV_fixed_point_lift_ENTIRE_actual_closed_scalar_COUNT_and_ROOTED_then_one_DERANGEMENT_dictionary_return_SAME_original_all_order_count
    (env : ElectionAVLiteralGlobalEnvironment) (requests : List ElectionAVSourceFixedMixedRequest)
    {Other : Type} (closedHistory : List ElectionAVPublicScalarJoinedRequest) (size : Nat) :
    ∃ dictionary,
      (electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower ((size+1:Nat):Int)).value=some (.ok dictionary) ∧
      electionAVDerangementTermsAssertion (size+1) dictionary=true ∧
      (electionAVPublicScalarCountQuery ((size+1:Nat):Int) (electionAVPublicScalarJoinedHistory (Other:=Other) closedHistory)).value=
        .ok (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing (size+1)) : Int) ∧
      ((electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing (size+1)) : Int):Rat)=
        electionAVFixedPointLiftSourceSum size
          (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).value+
        electionAVDerangementLiftSourceSum size dictionary.terms := by
  obtain ⟨dictionary,called,assertion,formula⟩:=election_AV_fixed_point_lift_ENTIRE_actual_ROOTED_then_single_DERANGEMENT_memo_query_returns_ALL_source_terms_and_original_UNMARKED_orbit_count requests size
  have closed:=election_AV_public_terms_ENTIRE_after_EVERY_mixed_actual_HISTORY_closed_SEQUENCE_and_COUNT_return_original_unmarked_GRAPH_orbits env (Other:=Other) closedHistory (size+1) (by omega)
  exact ⟨dictionary,called,assertion,closed.2.1,by simpa only [Rat.intCast_natCast] using formula⟩

end



section
open Classical

/-- The actual final T, not a supplied solution of its grammar, obeys
the full original fixed-point equation in EVERY linear observation. -/
theorem election_original_vall_cycle_index_ENTIRE_actual_final_T_fixed_point (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleTreeIteration bound (bound+1)) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleFinalCone bound)
        (electionRationalCycleFinalChild bound)) observe := by
  have same:=election_rational_cycle_ENTIRE_agree_of_observations bound _ _
    (election_original_physical_tree_ENTIRE_original_N_add_one_loop bound)
  have step:=election_rational_cycle_ENTIRE_literal_TREE_step_one_degree_gain bound bound _ _ same
  have congruence:=election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (Nat.le_succ bound) step) observe
  change electionRationalCycleObservation (electionRationalCycleTreeIteration bound (bound+1)) observe=
    electionRationalCycleObservation (electionRationalCycleTreeStep bound (electionRationalCycleTreeIteration bound (bound+1))) observe
  exact (election_original_physical_tree_ENTIRE_original_N_add_one_loop bound observe).trans
    ((election_original_physical_tree_ENTIRE_source_fixed_point bound observe).symm.trans congruence.symm)

theorem election_original_vall_cycle_index_ENTIRE_actual_final_M_fixed_point (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMarkedIteration bound (bound+1)) observe=
      electionRationalCycleObservation (electionRationalCycleMarkedStep bound
        (electionRationalCycleMarkedIteration bound (bound+1))) observe := by
  have same:=election_rational_cycle_ENTIRE_agree_of_observations bound _ _
    (election_original_M_ENTIRE_actual_N_add_one_loop bound)
  have step:=election_rational_cycle_ENTIRE_literal_M_step_one_degree_gain bound bound _ _ same
  have congruence:=election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (Nat.le_succ bound) step) observe
  exact (election_original_M_ENTIRE_actual_N_add_one_loop bound observe).trans
    ((election_original_M_ENTIRE_actual_source_fixed_point bound observe).symm.trans congruence.symm)

theorem election_original_vall_cycle_index_ENTIRE_actual_final_C_fixed_point (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleFinalSese bound) observe=
      electionRationalCycleObservation (electionRationalCycleSeseStep bound (electionRationalCycleFinalSese bound)) observe := by
  have same:=election_rational_cycle_ENTIRE_agree_of_observations bound _ _
    (election_original_C_ENTIRE_actual_N_add_one_loop bound)
  have step:=election_rational_cycle_ENTIRE_C_step_one_degree_gain bound bound _ _ same
  have congruence:=election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (Nat.le_succ bound) step) observe
  exact (election_original_C_ENTIRE_actual_N_add_one_loop bound observe).trans
    ((election_original_C_ENTIRE_actual_source_fixed_point bound observe).symm.trans congruence.symm)

/-- ALL original displayed equations, with their signed virtual-ring
operations, on the SAME actual producers at an arbitrary cutoff.
Every observation is quantified; compatibility of all cutoffs follows
from their independently counted original coefficients below. -/
def ElectionOriginalVallCycleIndexActualEquations (bound : Nat) : Prop :=
  let T:=electionRationalCycleTreeIteration bound (bound+1)
  let F:=electionRationalCycleFinalForest bound
  let G:=electionRationalCycleFinalCone bound
  let B:=electionRationalCycleFinalChild bound
  let M:=electionRationalCycleMarkedIteration bound (bound+1)
  let Phi:=electionRationalCycleFinalPhi bound
  let C:=electionRationalCycleFinalSese bound
  let D:=electionRationalCycleAllValidRootedResult bound
  ∀ observe : List Nat→Rat,
    electionRationalCycleObservation F observe=electionRationalCycleObservation (electionRationalCycleMset bound T) observe ∧
    electionRationalCycleObservation G observe=electionRationalCycleObservation (electionRationalCycleMul bound electionRationalCycleX
      (electionRationalCycleAdd bound [electionRationalCycleScale bound F 2,electionRationalCycleScale bound electionRationalCycleOne (-1)])) observe ∧
    electionRationalCycleObservation B observe=electionRationalCycleObservation (electionRationalCycleAdd bound
      [electionRationalCycleScale bound F 2,electionRationalCycleScale bound electionRationalCycleOne (-1),electionRationalCycleScale bound T (-1)]) observe ∧
    electionRationalCycleObservation T observe=electionRationalCycleObservation (electionRationalCycleMul bound G B) observe ∧
    electionRationalCycleObservation M observe=electionRationalCycleObservation (electionRationalCycleAdd bound [G,
      electionRationalCycleScale bound (electionRationalCycleMul bound (electionRationalCycleMul bound
        (electionRationalCycleMul bound electionRationalCycleX M) B) F) 2]) observe ∧
    electionRationalCycleObservation Phi observe=electionRationalCycleObservation (electionRationalCycleAdd bound
      [F,electionRationalCycleMul bound (electionRationalCycleMul bound M B) F]) observe ∧
    electionRationalCycleObservation C observe=electionRationalCycleObservation (electionRationalCycleMul bound electionRationalCycleX
      (electionRationalCycleCompose bound Phi C)) observe ∧
    electionRationalCycleObservation D observe=electionRationalCycleObservation (electionRationalCycleCompose bound F C) observe

theorem election_original_vall_cycle_index_ENTIRE_simultaneous_EIGHT_original_source_equations_ALL_cutoffs (bound : Nat) :
    ElectionOriginalVallCycleIndexActualEquations bound := by
  intro observe
  exact ⟨rfl,rfl,rfl,election_original_vall_cycle_index_ENTIRE_actual_final_T_fixed_point bound observe,
    election_original_vall_cycle_index_ENTIRE_actual_final_M_fixed_point bound observe,rfl,
    election_original_vall_cycle_index_ENTIRE_actual_final_C_fixed_point bound observe,rfl⟩

/-- The original distinguished root is physically present and fixed;
only its actual private labels occur in the full power-sum inventory. -/
theorem election_original_vall_cycle_index_ENTIRE_normalized_D_ALL_original_physical_rooted_GRAPH_counts
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (bound : Nat) :
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionRootedAllValidFixedNumber vertices permutation : Int) (numericCycleCentralizerFactor profile) else 0 := by
  rw [election_original_rooted_ENTIRE_actual_source_result_count,
    election_rooted_all_valid_ENTIRE_numeric_profile_model vertices permutation profile same]
  rfl

/-- BOTH physical rooted-graph relabeling maps on the ENTIRE original
stock. The protected root is excluded from the private power sums and
is literally fixed by the extended physical label isomorphism. -/
noncomputable def electionOriginalVallDerivedGraphConjugacyLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (last : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v)) :
    LabelIso (AllValidStrongInvariantAtom (protectedOptionLabels first)) (AllValidStrongInvariantAtom (protectedOptionLabels last)) :=
  allValidStrongInvariantTransportLabels (optionListing source) (optionListing target) (protectedOptionLabels labels)
    (protectedOptionLabels first) (protectedOptionLabels last) (by
      intro vertex
      cases vertex with
      | none=>rfl
      | some v=>exact congrArg some (commutes v))

noncomputable def electionOriginalVallCycleIndexActualOperands (bound : Nat) : List ElectionRationalCycleTable :=
  [electionRationalCycleTreeIteration bound (bound+1),electionRationalCycleFinalForest bound,electionRationalCycleFinalCone bound,
    electionRationalCycleFinalChild bound,electionRationalCycleMarkedIteration bound (bound+1),electionRationalCycleFinalMarkedProduct bound,
    electionRationalCycleFinalPhi bound,electionRationalCycleFinalSese bound,electionRationalCycleAllValidRootedResult bound]

/-- Every one of the NINE actual operands has its independently derived
original full graph/virtual coefficient, including exact overflow zero.
No operand model, finite prefix, or desired grammar is a premise. -/
theorem election_original_vall_cycle_index_ENTIRE_ALL_NINE_actual_SOURCE_operands_ARE_original_complete_cycle_index_coefficients
    (bound : Nat) (profile : NumericCycleProfile) :
    (electionOriginalVallCycleIndexActualOperands bound).map (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile))=
      (let within:=numericCycleProfileWeight profile≤bound
       [if within then electionOriginalFullTreeCycleCoefficient profile else 0,
        if within then electionOriginalFlatCycleCoefficient profile else 0,
        if within then electionOriginalPointedConeCycleCoefficient profile else 0,
        if within then 2*electionOriginalFlatCycleCoefficient profile-(if numericCycleProfileWeight profile=0 then 1 else 0)-electionOriginalFullTreeCycleCoefficient profile else 0,
        if within then electionOriginalMarkedConeCycleCoefficient profile else 0,
        if within then electionOriginalChainMarkedCycleCoefficient profile else 0,
        if within then electionOriginalReturnPhiCycleCoefficient profile else 0,
        if within then electionOriginalSeseBlockCycleCoefficient profile else 0,
        if within then electionOriginalRootedCycleCoefficient profile else 0]) := by
  have first:=election_original_physical_T_F_G_B_ENTIRE_original_loop_final_counts bound profile
  have last:=election_original_M_P_Phi_C_ENTIRE_actual_source_count_prefix bound profile
  simp only [electionOriginalVallCycleIndexActualOperands,List.map_cons,List.map_nil]
  rw [first.1,first.2.1,first.2.2.1,first.2.2.2,last.1,last.2.1,last.2.2.1,last.2.2.2,
    election_original_rooted_ENTIRE_actual_source_result_count]

/-- The complete compatible family, at EVERY arbitrary containing
cutoff, represents the completed cycle indices coefficientwise. -/
theorem election_original_vall_cycle_index_ENTIRE_ALL_NINE_operands_compatible_at_EVERY_containing_cutoff
    (first last : Nat) (profile : NumericCycleProfile) (left : numericCycleProfileWeight profile≤first)
    (right : numericCycleProfileWeight profile≤last) :
    (electionOriginalVallCycleIndexActualOperands first).map (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile))=
      (electionOriginalVallCycleIndexActualOperands last).map (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile)) := by
  rw [election_original_vall_cycle_index_ENTIRE_ALL_NINE_actual_SOURCE_operands_ARE_original_complete_cycle_index_coefficients,
    election_original_vall_cycle_index_ENTIRE_ALL_NINE_actual_SOURCE_operands_ARE_original_complete_cycle_index_coefficients]
  simp only [ite_eq_left left,ite_eq_left right]

theorem election_original_vall_cycle_index_ENTIRE_derived_graph_conjugacy_FIXES_actual_root_and_original_count
    {V W : Type} (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (last : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v)) :
    (protectedOptionLabels labels).forward none=none ∧
      electionRootedAllValidFixedNumber source first=electionRootedAllValidFixedNumber target last :=
  ⟨rfl,election_rooted_all_valid_ENTIRE_original_relabel source target labels first last commutes⟩

/-- There is no fixed-point cycle type at order ZERO. The complete
positive-order contribution formula therefore loses no boundary case. -/
theorem election_original_vall_cycle_index_ENTIRE_order_ZERO_fixed_point_contribution_IS_ZERO :
    ((subtypeListing (oeisArithmeticCyclePartitionListing 0) (fun partition=>0<partition.val 1)).elements.map
      (fun partition=>electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile 0 partition.val))).sum=0 := by
  let listing:=subtypeListing (oeisArithmeticCyclePartitionListing 0) (fun partition=>0<partition.val 1)
  have empty:∀ partition : {partition : CyclePartition 0 // 0<partition.val 1},False:=by
    intro partition
    have zero:partition.val.val 1=0:=(cyclePartitionNumericProfile 0 partition.val).outside 1 (by change 0<1;omega)
    have present:=partition.property
    omega
  have nil:listing.elements=[]:=by
    cases found:listing.elements with
    | nil=>rfl
    | cons partition rest=>exact False.elim (empty partition)
  change (listing.elements.map _).sum=0
  rw [nil];rfl

/-- WHOLE original fixed-point cycle-index proposition: simultaneous
equations on actual converged producers at EVERY cutoff; compatible
completed coefficients; normalized ORIGINAL physical derived graphs
and both root-fixing conjugacy maps; zero and every positive order's
full fixed-point contribution; actual ROOTED/one-derangement source
optimization with its native dictionary and support assertion. Native
source-fixed integer and closed COUNT joins are separately exported.
Every premise is an original physical permutation/label compatibility,
never a target grammar, source output, cache content or desired count. -/
theorem election_original_vall_cycle_index_ENTIRE_ORIGINAL_proposition_equations_physical_normalization_contribution_and_actual_source
    : (∀ bound,ElectionOriginalVallCycleIndexActualEquations bound) ∧
      (∀ bound profile,(electionOriginalVallCycleIndexActualOperands bound).map
        (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile))=
        (let within:=numericCycleProfileWeight profile≤bound
         [if within then electionOriginalFullTreeCycleCoefficient profile else 0,
          if within then electionOriginalFlatCycleCoefficient profile else 0,
          if within then electionOriginalPointedConeCycleCoefficient profile else 0,
          if within then 2*electionOriginalFlatCycleCoefficient profile-(if numericCycleProfileWeight profile=0 then 1 else 0)-electionOriginalFullTreeCycleCoefficient profile else 0,
          if within then electionOriginalMarkedConeCycleCoefficient profile else 0,
          if within then electionOriginalChainMarkedCycleCoefficient profile else 0,
          if within then electionOriginalReturnPhiCycleCoefficient profile else 0,
          if within then electionOriginalSeseBlockCycleCoefficient profile else 0,
          if within then electionOriginalRootedCycleCoefficient profile else 0])) ∧
      (∀ first last profile,numericCycleProfileWeight profile≤first→numericCycleProfileWeight profile≤last→
        (electionOriginalVallCycleIndexActualOperands first).map (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile))=
          (electionOriginalVallCycleIndexActualOperands last).map (fun table=>electionRationalCycleGet table (unrestrictedCycleProfileWord profile))) ∧
      (∀ (V : Type) (vertices : FiniteListing V) (permutation : LabelIso V V) profile,
        PermutationOrbitInventory vertices permutation=profile.multiplicity→∀ bound,
        electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)=
          if numericCycleProfileWeight profile≤bound then
            mkRat (electionRootedAllValidFixedNumber vertices permutation : Int) (numericCycleCentralizerFactor profile) else 0) ∧
      (∀ (V W : Type) (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
        (first : LabelIso V V) (last : LabelIso W W),
        (∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))→
        (Nonempty (LabelIso (AllValidStrongInvariantAtom (protectedOptionLabels first)) (AllValidStrongInvariantAtom (protectedOptionLabels last))) ∧
          (protectedOptionLabels labels).forward none=none ∧
          electionRootedAllValidFixedNumber source first=electionRootedAllValidFixedNumber target last)) ∧
      (((subtypeListing (oeisArithmeticCyclePartitionListing 0) (fun partition=>0<partition.val 1)).elements.map
        (fun partition=>electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile 0 partition.val))).sum=0) ∧
      (∀ size,((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition=>0<partition.val 1)).elements.map
        (fun partition=>electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile (size+1) partition.val))).sum=
        electionAVFixedPointLiftSourceSum size (electionRationalCycleAllValidRootedResult size)) ∧
      (∀ requests size,∃ dictionary,
        (electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower ((size+1:Nat):Int)).value=some (.ok dictionary) ∧
        electionAVDerangementTermsAssertion (size+1) dictionary=true ∧
        (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing (size+1)) : Rat)=
          electionAVFixedPointLiftSourceSum size
            (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).value+
          electionAVDerangementLiftSourceSum size dictionary.terms) := by
  refine ⟨election_original_vall_cycle_index_ENTIRE_simultaneous_EIGHT_original_source_equations_ALL_cutoffs,
    election_original_vall_cycle_index_ENTIRE_ALL_NINE_actual_SOURCE_operands_ARE_original_complete_cycle_index_coefficients,
    election_original_vall_cycle_index_ENTIRE_ALL_NINE_operands_compatible_at_EVERY_containing_cutoff,?_,?_,
    election_original_vall_cycle_index_ENTIRE_order_ZERO_fixed_point_contribution_IS_ZERO,?_,
    election_AV_fixed_point_lift_ENTIRE_actual_ROOTED_then_single_DERANGEMENT_memo_query_returns_ALL_source_terms_and_original_UNMARKED_orbit_count⟩
  · intro V vertices permutation profile same bound
    exact election_original_vall_cycle_index_ENTIRE_normalized_D_ALL_original_physical_rooted_GRAPH_counts vertices permutation profile same bound
  · intro V W source target labels first last commutes
    exact ⟨⟨electionOriginalVallDerivedGraphConjugacyLabels source target labels first last commutes⟩,
      election_original_vall_cycle_index_ENTIRE_derived_graph_conjugacy_FIXES_actual_root_and_original_count source target labels first last commutes⟩
  · intro size
    exact election_AV_fixed_point_lift_ENTIRE_original_fixed_point_contribution_IS_actual_F_C_SOURCE_with_exact_unit_divisor size size (Nat.le_refl _)

end



section
open Classical

/-- The uncompressed block backend uses ALL generated MSO states. Its
pointed column is obtained by removing one actual fixed vertex from the
SAME signed RMT producer at one higher order, with its full multiplicity. -/
noncomputable def electionVallFullStateBlockBodySource (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  if pointed then electionRMTRingFixedPrivateHoleSource bound (electionRMTNativeBlockIndexProducer (bound+1))
  else electionRMTNativeBlockIndexProducer bound

/-- Pointing the complete uncompressed RMT producer counts exactly the
original fixed-none block stock. The private centralizer removes precisely
the added unit factor; this is not a derivative hypothesis. -/
theorem election_vall_full_state_ENTIRE_pointed_RMT_BODY_IS_original_fixed_NONE_BLOCK_dictionary
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionVallFullStateBlockBodySource true bound) (electionBOriginalBodyBlockCountDictionary true bound) := by
  let high:=electionRMTNativeBlockIndexProducer (bound+1)
  have derivative:=election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound high
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys (bound+1))
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    derivative.1 (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    derivative.2.1 (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    derivative.2.2.1 (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
    derivative.2.2.2 (election_rational_cycle_ENTIRE_clean_bounded bound _)
  intro profile within
  change electionRationalCycleGet (electionRMTRingFixedPrivateHoleSource bound high) _=_
  rw [election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient bound high
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique (bound+1))
    (election_rmt_sparse_ENTIRE_native_BLOCK_producer_ordered (bound+1)) _ (ggf_profile_word_ordered profile)
    (by rw [unrestricted_profile_word_weight];exact within)]
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  let privateProfile:=actualPermutationNumericProfile vertices permutation
  let extended:=actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)
  have inventory:privateProfile.multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  have wordSame:unrestrictedCycleProfileWord privateProfile=unrestrictedCycleProfileWord profile:=
    ggf_profile_word_inventory_equal _ _ inventory
  have fits:numericCycleProfileWeight extended≤bound+1:=by
    rw [actual_permutation_numeric_profile_weight]
    change (optionListing vertices).elements.length≤bound+1
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE,numeric_cycle_profile_vertex_weight]
    omega
  unfold electionRMTRingSourceFixedPrivateHoleCoefficient
  have unitWord:sortedMassList (1::unrestrictedCycleProfileWord profile)=unrestrictedCycleProfileWord extended:=by
    rw [←wordSame]
    exact (election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension vertices permutation).symm
  rw [unitWord,unrestricted_profile_word_multiplicity profile 1,←congrFun inventory 1]
  change ((privateProfile.multiplicity 1+1:Nat):Rat)*electionRationalCycleGet high (unrestrictedCycleProfileWord extended)=_
  rw [election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_profile_getter,ite_eq_left fits]
  change ((privateProfile.multiplicity 1+1:Nat):Rat)*mkRat (electionRMTNumericOriginalBlockCount extended:Int)
    (numericCycleCentralizerFactor extended)=_
  rw [←election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices permutation]
  change mkRat (electionRMTNumericOriginalBlockCount extended:Int) (numericCycleCentralizerFactor privateProfile)=
    electionRationalCycleGet (electionRMTNativeIndexComponent bound
      (electionRMOriginalFixedPrivateHoleNumericCount electionRMTNumericOriginalBlockCount)) (unrestrictedCycleProfileWord profile)
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _
    (election_RM_fixed_HOLE_ENTIRE_original_numeric_counter_inventory_invariant electionRMTNumericOriginalBlockCount
      election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant),ite_eq_left within]
  rw [numeric_centralizer_factor_profile_invariant _ _ inventory]
  rfl

/-- Both original body columns are supplied by the same full-state
RMT algorithm, including its actual fixed-vertex derivative. -/
theorem election_vall_full_state_ENTIRE_BOTH_RMT_BODY_columns_ARE_original_BLOCK_dictionaries
    (pointed : Bool) (bound : Nat) : ElectionAVNetworkWordSame
      (electionVallFullStateBlockBodySource pointed bound) (electionBOriginalBodyBlockCountDictionary pointed bound) := by
  cases pointed
  · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_WHOLE_original_SPECIFICATION_observation bound
  · exact election_vall_full_state_ENTIRE_pointed_RMT_BODY_IS_original_fixed_NONE_BLOCK_dictionary bound

/-- Whole block substitution retains every original physical rooted
child. No eleven-state table or accepted-factor premise occurs. -/
noncomputable def electionVallFullStateWholeBlockSource (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionVallFullStateBlockBodySource pointed bound)
    (electionBlockTreeActualRootedArticulationSource bound)

/-- The full-state body and actual supplied whole source count the SAME
original ordinary/pointed block-and-child graphs at every order and word. -/
theorem election_vall_full_state_ENTIRE_BOTH_WHOLE_RMT_columns_JOIN_actual_original_BLOCK_SOURCE
    (pointed : Bool) (bound : Nat) : ElectionAVNetworkWordSame
      (electionVallFullStateWholeBlockSource pointed bound) (electionBOriginalWholeTotalSource pointed bound) := by
  intro observe
  have original:=election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_columns_ARE_independent_original_WHOLE_GRAPH_sources_ALL_N_WORDS pointed bound observe
  refine Eq.trans ?_ original.symm
  rw [electionVallFullStateWholeBlockSource,electionBOriginalWholeBlockCountSpecificationSource,
    election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
  exact election_vall_full_state_ENTIRE_BOTH_RMT_BODY_columns_ARE_original_BLOCK_dictionaries pointed bound _

/-- ALL original private-root graphs arise from SET of the genuinely
pointed full-state block source, with actual Adams/EXP source operations. -/
theorem election_vall_full_state_ENTIRE_RMT_fixed_vertex_derivative_then_COMPOSE_then_SET_IS_original_ROOTED_source
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionRationalCycleMset bound (electionVallFullStateWholeBlockSource true bound))
      (electionRationalCycleAllValidRootedResult bound) := by
  have same:=election_rational_cycle_ENTIRE_agree_MSET bound bound _ _
    (election_rational_cycle_ENTIRE_agree_of_observations bound _ _
      (election_vall_full_state_ENTIRE_BOTH_WHOLE_RMT_columns_JOIN_actual_original_BLOCK_SOURCE true bound))
  intro observe
  exact (election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound)
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound) same observe).trans
      (election_AV_rooted_SET_ENTIRE_actual_LITERAL_MSET_of_SAME_WHOLE_Bprime_SOURCE_IS_actual_F_C_SOURCE_EVERY_observation bound observe)

/-- The full-state graph construction uses the original block-tree
dissymmetry expression with the SAME pointed and unpointed RMT backend. -/
noncomputable def electionVallFullStateUnmarkedSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionBlockTreeActualRootedArticulationSource bound,
    electionVallFullStateWholeBlockSource false bound,
    electionRationalCycleScale bound (electionRationalCycleMul bound
      (electionBlockTreeActualRootedArticulationSource bound) (electionVallFullStateWholeBlockSource true bound)) (-1)]

/-- Entire independent full-state RMT/pointing/substitution/dissymmetry
construction equals the literal public plain source, for EVERY observation. -/
theorem election_vall_full_state_ENTIRE_uncompressed_RMT_derivative_COMPOSE_DISSYMMETRY_IS_actual_public_SOURCE
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionVallFullStateUnmarkedSource bound) (electionAVPublicUnmarkedActualSource bound) := by
  have blocks:∀ pointed,ElectionRationalCycleAgreeThrough bound
      (electionVallFullStateWholeBlockSource pointed bound) (electionBOriginalWholeTotalSource pointed bound):=by
    intro pointed
    exact election_rational_cycle_ENTIRE_agree_of_observations bound _ _
      (election_vall_full_state_ENTIRE_BOTH_WHOLE_RMT_columns_JOIN_actual_original_BLOCK_SOURCE pointed bound)
  have rooted:=election_rational_cycle_ENTIRE_agree_refl bound (electionBlockTreeActualRootedArticulationSource bound)
  have product:=election_rational_cycle_ENTIRE_agree_mul bound bound _ _ _ _ rooted (blocks true)
  have scaled:=election_rational_cycle_ENTIRE_agree_scale bound bound _ _ product (-1)
  have added:=election_rational_cycle_ENTIRE_agree_add bound bound _ _ (.cons rooted (.cons (blocks false) (.cons scaled .nil)))
  exact election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) added

/-- Both the uncompressed and supplied constructors have the complete
original unmarked physical graph coefficient, including derangement types. -/
theorem election_vall_full_state_ENTIRE_uncompressed_SOURCE_get_COUNTS_ALL_original_nonempty_PHYSICAL_graphs
    (bound : Nat) (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile)
    (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionVallFullStateUnmarkedSource bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile) := by
  have same:=election_vall_full_state_ENTIRE_uncompressed_RMT_derivative_COMPOSE_DISSYMMETRY_IS_actual_public_SOURCE bound
    (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
  have fullUnique:electionRationalCycleUnique (electionVallFullStateUnmarkedSource bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  have actualUnique:electionRationalCycleUnique (electionAVPublicUnmarkedActualSource bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ fullUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique] at same
  exact same.trans (election_AV_unmarked_source_ENTIRE_ALL_positive_profiles_literal_plain_get_IS_normalized_original_graph_count bound profile positive within)

/-- All-order unlabelled orbit counts of the original strong all-valid
graphs, with neither eleven-state congruence nor a graph-count oracle premise. -/
theorem election_vall_full_state_ENTIRE_uncompressed_SOURCE_scalar_DEGREE_IS_original_GRAPH_orbit_count
    {V : Type} (vertices : FiniteListing V) (root : V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionVallFullStateUnmarkedSource bound) vertices.elements.length=
      (electionAVOriginalUnmarkedStrongGraphOrbitCount vertices:Rat) :=
  (election_vall_full_state_ENTIRE_uncompressed_RMT_derivative_COMPOSE_DISSYMMETRY_IS_actual_public_SOURCE bound
    (fun word=>if word.sum=vertices.elements.length then 1 else 0)).trans
      (election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits vertices root bound within)


/-- The independently counted private-root source is compatible at ALL
containing orders, as a statement about every supported observation. -/
theorem election_vall_full_state_ENTIRE_original_ROOTED_sources_agree_at_every_containing_cutoff
    (small large : Nat) (within : small≤large) : ElectionRationalCycleAgreeThrough small
      (electionRationalCycleAllValidRootedResult large) (electionRationalCycleAllValidRootedResult small) := by
  let high:=electionRationalCycleAllValidRootedResult large
  let low:=electionRationalCycleAllValidRootedResult small
  have highUnique:electionRationalCycleUnique high:=election_rational_cycle_ENTIRE_compose_unique large _ _
  have positive:ElectionRationalCyclePositiveKeys high:=election_rational_cycle_ENTIRE_compose_positive_keys large _ _
    (election_rational_cycle_ENTIRE_final_F_positive_keys large)
    (election_rational_cycle_ENTIRE_C_iteration_positive_keys large (large+1))
  have lowPositive:ElectionRationalCyclePositiveKeys low:=election_rational_cycle_ENTIRE_compose_positive_keys small _ _
    (election_rational_cycle_ENTIRE_final_F_positive_keys small)
    (election_rational_cycle_ENTIRE_C_iteration_positive_keys small (small+1))
  have restricted:ElectionAVNetworkWordSame (electionRationalCycleClean small high) low:=by
    apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation small _ _
      (election_rational_cycle_ENTIRE_clean_unique small high highUnique) (election_rational_cycle_ENTIRE_compose_unique small _ _)
      (election_rational_cycle_ENTIRE_clean_ordered small high (election_rational_cycle_ENTIRE_compose_ordered large _ _))
      (election_rational_cycle_ENTIRE_compose_ordered small _ _)
      (election_rational_cycle_ENTIRE_clean_positive_keys small high positive) lowPositive
      (election_rational_cycle_ENTIRE_clean_bounded small high) (election_rational_cycle_ENTIRE_compose_bounded small _ _)
    intro profile fits
    rw [election_rational_cycle_ENTIRE_clean_get small high highUnique,unrestricted_profile_word_weight,ite_eq_left fits]
    change electionRationalCycleGet (electionRationalCycleAllValidRootedResult large) _=
      electionRationalCycleGet (electionRationalCycleAllValidRootedResult small) _
    rw [election_original_rooted_ENTIRE_actual_source_result_count,election_original_rooted_ENTIRE_actual_source_result_count,
      ite_eq_left fits,ite_eq_left (Nat.le_trans fits within)]
  intro observe support
  have guarded:(fun key:List Nat=>if key.sum≤small then observe key else 0)=observe:=by
    funext key
    by_cases fits:key.sum≤small
    · exact ite_eq_left fits
    · rw [ite_eq_right fits,support key (by omega)]
  have observed:=restricted observe
  rw [election_rational_cycle_ENTIRE_clean_observation,guarded] at observed
  exact observed

/-- The unconditional full-state block-tree step. Both the derivative
and all network/RMT transitions precede the SET operation. -/
noncomputable def electionVallFullStateRootedStep (bound : Nat) (rooted : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX (electionRationalCycleMset bound
    (electionRationalCycleCompose bound (electionVallFullStateBlockBodySource true bound) rooted))

/-- The complete original pointed graph index satisfies the exact
C-bullet = X SET(B-prime(C-bullet)) equation at EVERY cutoff. -/
theorem election_vall_full_state_ENTIRE_original_C_BULLET_fixes_uncompressed_BLOCK_TREE_STEP (bound : Nat) :
    ElectionAVNetworkWordSame (electionVallFullStateRootedStep bound (electionBlockTreeActualRootedArticulationSource bound))
      (electionBlockTreeActualRootedArticulationSource bound) := by
  have setSame:=election_rational_cycle_ENTIRE_agree_of_observations bound _ _
    (election_vall_full_state_ENTIRE_RMT_fixed_vertex_derivative_then_COMPOSE_then_SET_IS_original_ROOTED_source bound)
  have multiply:=election_rational_cycle_ENTIRE_agree_mul bound bound _ _ _ _
    (election_rational_cycle_ENTIRE_agree_refl bound electionRationalCycleX) setSame
  have first:=election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) multiply
  have privatePrefix:=election_vall_full_state_ENTIRE_original_ROOTED_sources_agree_at_every_containing_cutoff
    (bound-1) bound (by omega)
  have shifted:=election_rational_cycle_ENTIRE_agree_X_one_degree_gain bound (bound-1) _ _ privatePrefix
  have last:=election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (by omega : bound≤bound-1+1) shifted)
  intro observe
  exact (first observe).trans (last observe)

/-- Arbitrary complete inner dictionaries gain ONE degree of agreement
under the full-state block-tree step. No graph/fixed-point premise occurs. -/
theorem election_vall_full_state_ENTIRE_uncompressed_BLOCK_TREE_STEP_gains_ONE_degree
    (bound degree : Nat) (first last : ElectionRationalCycleTable)
    (same : ElectionRationalCycleAgreeThrough degree first last) :
    ElectionRationalCycleAgreeThrough (degree+1) (electionVallFullStateRootedStep bound first) (electionVallFullStateRootedStep bound last) := by
  have alphabet:=election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound
    (electionRMTNativeBlockIndexProducer (bound+1)) (election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys (bound+1))
  exact election_rational_cycle_ENTIRE_agree_X_one_degree_gain bound degree _ _
    (election_rational_cycle_ENTIRE_agree_MSET bound degree _ _
      (election_rational_cycle_ENTIRE_agree_compose_inner bound degree _ _ _ alphabet.2.2.1 same))

/-- Finite iteration starts at the EMPTY pointed stock. Neither the
original source nor any eleven-state/count oracle occurs in this producer. -/
noncomputable def electionVallFullStateRootedIteration (bound : Nat) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionVallFullStateRootedStep bound (electionVallFullStateRootedIteration bound steps)

/-- ALL orders of the literal full-state iteration converge, degree by
degree, to the complete independently counted original pointed graphs. -/
theorem election_vall_full_state_ENTIRE_actual_uncompressed_ITERATION_has_complete_original_prefix
    (bound steps : Nat) : ElectionRationalCycleAgreeThrough steps (electionVallFullStateRootedIteration bound steps)
      (electionBlockTreeActualRootedArticulationSource bound) := by
  induction steps with
  | zero=>
    intro observe support
    change 0=electionRationalCycleObservation (electionBlockTreeActualRootedArticulationSource bound) observe
    symm
    unfold electionRationalCycleObservation
    apply election_sparse_rational_ENTIRE_sum_zero
    intro entry member
    rw [support entry.fst (by
      have positive:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound entry member
      omega),Rat.mul_zero]
  | succ steps ih=>
    have gained:=election_vall_full_state_ENTIRE_uncompressed_BLOCK_TREE_STEP_gains_ONE_degree bound steps _ _ ih
    exact election_rational_cycle_ENTIRE_agree_trans gained
      (election_rational_cycle_ENTIRE_agree_of_observations (steps+1) _ _
        (election_vall_full_state_ENTIRE_original_C_BULLET_fixes_uncompressed_BLOCK_TREE_STEP bound))

/-- The independently executable finite-state construction reaches EVERY
coefficient through N after N+1 iterations, for arbitrary global N. -/
theorem election_vall_full_state_ENTIRE_actual_uncompressed_N_PLUS_ONE_ITERATIONS_produce_ALL_original_C_BULLET_coefficients
    (bound : Nat) : ElectionAVNetworkWordSame (electionVallFullStateRootedIteration bound (bound+1))
      (electionBlockTreeActualRootedArticulationSource bound) := by
  exact election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (by omega : bound≤bound+1)
      (election_vall_full_state_ENTIRE_actual_uncompressed_ITERATION_has_complete_original_prefix bound (bound+1)))


/-- Entire uncompressed finite-state algorithm: generate the pointed
series by finite iteration, substitute it into the two full-state RMT
columns and apply block-tree dissymmetry. No original graph count getter,
accepted-network oracle, eleven-state table or prescribed solution occurs. -/
noncomputable def electionVallFullStateCycleIndexProducer (bound : Nat) : ElectionRationalCycleTable :=
  let rooted:=electionVallFullStateRootedIteration bound (bound+1)
  let blocks:=electionRationalCycleCompose bound (electionVallFullStateBlockBodySource false bound) rooted
  let pointed:=electionRationalCycleCompose bound (electionVallFullStateBlockBodySource true bound) rooted
  electionRationalCycleAdd bound [rooted,blocks,
    electionRationalCycleScale bound (electionRationalCycleMul bound rooted pointed) (-1)]

/-- The complete independent finite-state producer equals the actual
public source at every word, through the actual recursive rooted output. -/
theorem election_vall_full_state_ENTIRE_constructed_N_PLUS_ONE_ROOTED_then_RMT_DISSYMMETRY_producer_IS_actual_public_SOURCE
    (bound : Nat) : ElectionAVNetworkWordSame (electionVallFullStateCycleIndexProducer bound)
      (electionAVPublicUnmarkedActualSource bound) := by
  have rooted:=election_rational_cycle_ENTIRE_agree_of_observations bound _ _
    (election_vall_full_state_ENTIRE_actual_uncompressed_N_PLUS_ONE_ITERATIONS_produce_ALL_original_C_BULLET_coefficients bound)
  have blocks:∀ pointed,ElectionRationalCycleAgreeThrough bound
      (electionRationalCycleCompose bound (electionVallFullStateBlockBodySource pointed bound)
        (electionVallFullStateRootedIteration bound (bound+1))) (electionVallFullStateWholeBlockSource pointed bound):=by
    intro pointed
    have alphabet:ElectionRationalCyclePositiveKeys (electionVallFullStateBlockBodySource pointed bound):=by
      cases pointed
      · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound
      · exact (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_FULL_source_alphabet bound
          (electionRMTNativeBlockIndexProducer (bound+1)) (election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys (bound+1))).2.2.1
    exact election_rational_cycle_ENTIRE_agree_compose_inner bound bound _ _ _ alphabet rooted
  have product:=election_rational_cycle_ENTIRE_agree_mul bound bound _ _ _ _ rooted (blocks true)
  have scaled:=election_rational_cycle_ENTIRE_agree_scale bound bound _ _ product (-1)
  have added:=election_rational_cycle_ENTIRE_agree_add bound bound _ _ (.cons rooted (.cons (blocks false) (.cons scaled .nil)))
  intro observe
  exact (election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) added observe).trans
      (election_vall_full_state_ENTIRE_uncompressed_RMT_derivative_COMPOSE_DISSYMMETRY_IS_actual_public_SOURCE bound observe)

/-- EVERY nonempty original physical graph coefficient comes from the
constructed uncompressed algorithm, including arbitrary derangements. -/
theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs
    (bound : Nat) (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile)
    (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionVallFullStateCycleIndexProducer bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile) := by
  have same:=election_vall_full_state_ENTIRE_constructed_N_PLUS_ONE_ROOTED_then_RMT_DISSYMMETRY_producer_IS_actual_public_SOURCE bound
    (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
  have producedUnique:electionRationalCycleUnique (electionVallFullStateCycleIndexProducer bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  have actualUnique:electionRationalCycleUnique (electionAVPublicUnmarkedActualSource bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ producedUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique] at same
  exact same.trans (election_AV_unmarked_source_ENTIRE_ALL_positive_profiles_literal_plain_get_IS_normalized_original_graph_count bound profile positive within)

/-- Scalar specialization is the genuine graph-isomorphism orbit count
on EVERY original nonempty carrier at EVERY containing order. -/
theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_scalar_DEGREE_IS_original_GRAPH_ISOMORPHISM_orbit_count
    {V : Type} (vertices : FiniteListing V) (root : V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) vertices.elements.length=
      (electionAVOriginalUnmarkedStrongGraphOrbitCount vertices:Rat) :=
  (election_vall_full_state_ENTIRE_constructed_N_PLUS_ONE_ROOTED_then_RMT_DISSYMMETRY_producer_IS_actual_public_SOURCE bound
    (fun word=>if word.sum=vertices.elements.length then 1 else 0)).trans
      (election_AV_unmarked_source_ENTIRE_actual_plain_scalar_DEGREE_counts_true_original_NONEMPTY_unmarked_GRAPH_orbits vertices root bound within)

/-- Actual Fraction integer extraction is exact for the uncompressed
producer. This joins the full construction to the native output operation. -/
theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_actual_Fraction_INT_IS_original_GRAPH_orbit_count
    (bound : Nat) (positive : 0<bound) :
    electionAVPublicScalarFractionInt (electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) bound)=
      (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing bound):Int) := by
  let vertex:Fin bound:=⟨0,positive⟩
  have counted:=election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_scalar_DEGREE_IS_original_GRAPH_ISOMORPHISM_orbit_count
    (finListing bound) vertex bound (by simp [finListing])
  have length:(finListing bound).elements.length=bound:=List.length_ofFn
  rw [length] at counted
  rw [counted,electionAVPublicScalarFractionInt,←Rat.intCast_natCast,Rat.num_intCast,Rat.den_intCast]
  exact Int.tdiv_one _

/-- After EVERY actual mixed public/helper/clear history, the real COUNT
returns the integer extracted from the independent full-state construction.
The source histories derive cache models; no model, grammar, successful
lookup, desired coefficient, or eleven-state transition is a premise. -/
theorem election_vall_full_state_ENTIRE_actual_public_COUNT_after_ALL_mixed_histories_RETURNS_independent_uncompressed_CYCLE_INDEX
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type}
    (requests : List ElectionAVPublicScalarJoinedRequest) (bound : Nat) (positive : 0<bound) :
    (electionAVPublicScalarCountQuery (bound:Int) (electionAVPublicScalarJoinedHistory (Other:=Other) requests)).value=
      .ok (electionAVPublicScalarFractionInt (electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) bound)) := by
  have actual:=election_AV_public_terms_ENTIRE_after_EVERY_mixed_actual_HISTORY_closed_SEQUENCE_and_COUNT_return_original_unmarked_GRAPH_orbits
    env (Other:=Other) requests bound positive
  rw [election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_actual_Fraction_INT_IS_original_GRAPH_orbit_count bound positive]
  exact actual.2.1


/-- The connected nonempty index has zero constant; the separate
original empty graph remains ONE and the actual cold-zero API error remains. -/
theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_zero_degree_IS_ZERO (bound : Nat) :
    electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) 0=0 :=
  (election_vall_full_state_ENTIRE_constructed_N_PLUS_ONE_ROOTED_then_RMT_DISSYMMETRY_producer_IS_actual_public_SOURCE bound
    (fun word=>if word.sum=0 then 1 else 0)).trans
      (election_AV_public_terms_ENTIRE_actual_literal_plain_SOURCE_zero_cell_IS_ZERO bound)

/-- Entire original unconditional finite-state construction: effective
full MSO state data (including nonclosable states), exact original graph
acceptance, full commutative parallel monoid/exchange, the actual independent
N+1 block-tree producer, all original fixed coefficients and the real public
native/cache join. There is NO eleven-state or accepted-factor hypothesis. -/
theorem election_vall_full_state_ENTIRE_ORIGINAL_unconditional_finite_state_species_construction_and_actual_SOURCE
    : Nonempty (ElectionMSOEffectiveFinite ElectionSPFiniteNetworkState) ∧
      (∀ state,state∈electionSPNativeGeneratedStates↔ElectionSPGeneratedState state) ∧
      (∀ expression,electionSPExecutableNetworkState expression=
          electionOriginalBlockFiniteCode (electionSPNetworkGraph expression) (Sum.inl 0) (Sum.inl 1) ∧
        (electionOriginalExecutableStateAccept (electionSPExecutableNetworkState expression)=true↔
          ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression))) ∧
      (∀ first second,electionSPFiniteParallel first second=electionSPFiniteParallel second first) ∧
      (∀ first second third,electionSPFiniteParallel (electionSPFiniteParallel first second) third=
        electionSPFiniteParallel first (electionSPFiniteParallel second third)) ∧
      (∀ state,electionSPFiniteParallel state electionSPFiniteUnit=state ∧
        electionSPFiniteExchange (electionSPFiniteExchange state)=state) ∧
      (∀ first second,electionSPFiniteExchange (electionSPFiniteParallel first second)=
          electionSPFiniteParallel (electionSPFiniteExchange first) (electionSPFiniteExchange second) ∧
        electionSPFiniteExchange (electionSPFiniteSeries first second)=
          electionSPFiniteSeries (electionSPFiniteExchange second) (electionSPFiniteExchange first)) ∧
      (∀ bound,ElectionAVNetworkWordSame (electionVallFullStateRootedIteration bound (bound+1))
        (electionBlockTreeActualRootedArticulationSource bound)) ∧
      (∀ bound profile,0<numericCycleProfileWeight profile→numericCycleProfileWeight profile≤bound→
        electionRationalCycleGet (electionVallFullStateCycleIndexProducer bound) (unrestrictedCycleProfileWord profile)=
          mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile)) ∧
      (∀ (env : ElectionAVLiteralGlobalEnvironment) (requests : List ElectionAVPublicScalarJoinedRequest) (bound : Nat),0<bound→
        (electionAVPublicScalarCountQuery (bound:Int) (electionAVPublicScalarJoinedHistory (Other:=Unit) requests)).value=
          .ok (electionAVPublicScalarFractionInt (electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) bound))) := by
  refine ⟨⟨electionSPEffectiveGeneratedStates⟩,election_sp_states_ENTIRE_native_saturation_complete,?_,
    election_sp_states_ENTIRE_finite_parallel_comm,election_sp_states_ENTIRE_finite_parallel_assoc,?_,?_,
    election_vall_full_state_ENTIRE_actual_uncompressed_N_PLUS_ONE_ITERATIONS_produce_ALL_original_C_BULLET_coefficients,
    election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs,
    fun env requests bound positive=>election_vall_full_state_ENTIRE_actual_public_COUNT_after_ALL_mixed_histories_RETURNS_independent_uncompressed_CYCLE_INDEX
      env requests bound positive⟩
  · intro expression
    exact ⟨election_sp_states_ENTIRE_every_expression_actual_graph expression,election_sp_states_ENTIRE_every_expression_original_acceptance expression⟩
  · intro state
    exact ⟨election_sp_states_ENTIRE_finite_parallel_unit_right state,election_sp_states_ENTIRE_finite_exchange_involution state⟩
  · intro first second
    exact ⟨election_sp_states_ENTIRE_finite_parallel_exchange first second,election_sp_states_ENTIRE_finite_series_exchange first second⟩

end



section
open Classical

/-- The actual TWO-state ring matrix execution, retaining the supplied
period/power/phi schedule, both genuine fixed-hole placements and cutoff.
The operands are the original bare C/RAP/E graph ports. -/
noncomputable def electionElevenExecutedBareRing (bound : Nat) : ElectionAVSourceCycleDual :=
  electionRMTRingGenuinePrivateHoleRawTraceRun bound bound ([],[])

/-- The SAME executed ring, in both columns, has the complete original
high-order fixed-hole semantics. There is no successful-call premise. -/
theorem election_eleven_RMT_ENTIRE_executed_BARE_RING_has_original_ORDINARY_and_fixed_HOLE_semantics
    (bound : Nat) (positive : 0<bound) :
    electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingGenuinePrivateHoleRawBodyStore bound)=some (electionElevenExecutedBareRing bound) ∧
    ElectionRMTRingFixedPrivateHoleDualModels bound (electionElevenExecutedBareRing bound)
      (electionRMTRootedMarkedRBaseSpecificationDictionary (bound+1)) := by
  obtain ⟨low,high,lowDone,highDone,model⟩:=
    election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_has_FULL_original_high_CALLER_fixed_HOLE_semantics bound positive
  obtain ⟨original,originalDone,_,originalSame⟩:=
    election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS
      (bound+1) (bound+1) (Nat.zero_lt_succ _) (Nat.le_refl _)
  have sameHigh:high=original:=Option.some.inj (highDone.symm.trans originalDone)
  rw [←sameHigh] at originalSame
  have originalModel:=election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality
    bound low _ _ model originalSame
  have actual:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound positive
  have sameLow:electionElevenExecutedBareRing bound=low:=Option.some.inj (actual.symm.trans lowDone)
  exact ⟨actual,sameLow.symm ▸originalModel⟩

/-- EVERY word of BOTH ordinary/pointed original R block stocks is
computed by the real trace; the count dictionary is only its specification. -/
theorem election_eleven_RMT_ENTIRE_executed_BARE_RING_BOTH_columns_ARE_complete_original_R_GRAPH_sources
    (bound : Nat) (positive : 0<bound) : ElectionAVNetworkWordDualSame
      (electionElevenExecutedBareRing bound)
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  have actual:=(election_eleven_RMT_ENTIRE_executed_BARE_RING_has_original_ORDINARY_and_fixed_HOLE_semantics bound positive).2
  have counted:=election_R_fixed_HOLE_ENTIRE_independent_original_BODY_dictionary_pair_HAS_original_shifted_semantics bound
  exact ⟨fun observe=>(actual.1 observe).trans (counted.1 observe).symm,
    fun observe=>(actual.2 observe).trans (counted.2 observe).symm⟩

/-- The original bare L/R/M/RM packet with the actual executed ring.
All unordered-pole normalization, exchanged-pole M data, twelve incidence
pairs and signs are the SAME literal source operations as before. -/
noncomputable def electionElevenExecutedBareRMTTerms (bound : Nat) : ElectionAVBlockTermValues ElectionAVSourceCycleDual :=
  let ops:=electionAVNetworkCycleDualOps bound
  let link:=electionLOriginalLiteralBareLinkBodyDual bound
  let ring:=electionElevenExecutedBareRing bound
  let multiedge:=electionMOriginalLiteralBareMultiedgeBodyDual bound
  let incidence:=electionRMOriginalBareBRMBodyDual bound
  ⟨link,ring,multiedge,incidence,ops.add link [ring,multiedge,ops.scale incidence (-1)]⟩

/-- Replacing the executed ring in the SAME signed block packet preserves
EVERY observation of BOTH columns, with the other actual operands held. -/
theorem election_eleven_RMT_ENTIRE_signed_BLOCK_packet_preserves_BOTH_ring_WORD_columns
    (bound : Nat) (link first last multiedge incidence : ElectionAVSourceCycleDual)
    (same : ElectionAVNetworkWordDualSame first last) : ElectionAVNetworkWordDualSame
      (electionAVSourceCycleDualAdd bound link [first,multiedge,electionAVSourceCycleDualScale bound incidence (-1)])
      (electionAVSourceCycleDualAdd bound link [last,multiedge,electionAVSourceCycleDualScale bound incidence (-1)]) := by
  constructor
  · intro observe
    change electionRationalCycleObservation (electionRationalCycleAdd bound
      [link.fst,first.fst,multiedge.fst,electionRationalCycleScale bound incidence.fst (-1)]) observe=_
    change _=electionRationalCycleObservation (electionRationalCycleAdd bound
      [link.fst,last.fst,multiedge.fst,electionRationalCycleScale bound incidence.fst (-1)]) observe
    rw [election_rational_cycle_ENTIRE_add_observation,election_rational_cycle_ENTIRE_add_observation]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [same.1]
  · intro observe
    change electionRationalCycleObservation (electionRationalCycleAdd bound
      [link.snd,first.snd,multiedge.snd,electionRationalCycleScale bound incidence.snd (-1)]) observe=_
    change _=electionRationalCycleObservation (electionRationalCycleAdd bound
      [link.snd,last.snd,multiedge.snd,electionRationalCycleScale bound incidence.snd (-1)]) observe
    rw [election_rational_cycle_ENTIRE_add_observation,election_rational_cycle_ENTIRE_add_observation]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [same.2]

/-- The WHOLE signed bare block expression counts exactly the SAME
original graphs with all R/M/RM coordinates, in BOTH columns. -/
theorem election_eleven_RMT_ENTIRE_actual_executed_L_plus_R_plus_M_minus_RM_BOTH_columns_ARE_original_BARE_BLOCK_source
    (bound : Nat) (positive : 0<bound) : ElectionAVNetworkWordDualSame
      (electionElevenExecutedBareRMTTerms bound).total (electionBOriginalLiteralBareTotalBodyDual bound) :=
  election_eleven_RMT_ENTIRE_signed_BLOCK_packet_preserves_BOTH_ring_WORD_columns bound
    (electionLOriginalLiteralBareLinkBodyDual bound) (electionElevenExecutedBareRing bound)
    (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound)
    (electionMOriginalLiteralBareMultiedgeBodyDual bound) (electionRMOriginalBareBRMBodyDual bound)
    (election_eleven_RMT_ENTIRE_executed_BARE_RING_BOTH_columns_ARE_complete_original_R_GRAPH_sources bound positive)

/-- Full-state and explicit L/R/M/RM sources agree at every word of
BOTH columns. The pointed column is the genuine derivative of the SAME
ordinary complete block producer, not an independently postulated port. -/
theorem election_eleven_RMT_ENTIRE_actual_executed_BOTH_BARE_BLOCK_columns_JOIN_uncompressed_full_STATE_RMT_and_actual_fixed_UNIT_derivative
    (bound : Nat) (positive : 0<bound) (pointed : Bool) : ElectionAVNetworkWordSame
      (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total)
      (electionVallFullStateBlockBodySource pointed bound) := by
  have actual:=election_eleven_RMT_ENTIRE_actual_executed_L_plus_R_plus_M_minus_RM_BOTH_columns_ARE_original_BARE_BLOCK_source bound positive
  have original:=election_B_source_ENTIRE_actual_literal_TOTAL_BOTH_columns_ARE_independent_original_BLOCK_BODY_dictionaries_ALL_N_WORDS pointed bound
  have finite:=election_vall_full_state_ENTIRE_BOTH_RMT_BODY_columns_ARE_original_BLOCK_dictionaries pointed bound
  intro observe
  have first:electionRationalCycleObservation
      (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total) observe=
      electionRationalCycleObservation (electionAVSourceDualColumn pointed (electionBOriginalLiteralBareTotalBodyDual bound)) observe:=by
    cases pointed
    · exact actual.1 observe
    · exact actual.2 observe
  exact first.trans ((original observe).trans (finite observe).symm)

/-- Every actual original physical block, including fixed-none bodies,
is counted by this entire executed signed source, at every profile/order. -/
theorem election_eleven_RMT_ENTIRE_actual_executed_BOTH_BARE_BLOCK_getters_ARE_complete_original_PHYSICAL_GRAPH_counts
    (bound : Nat) (positive : 0<bound) (pointed : Bool) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total)
      (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat ((if pointed then electionRMOriginalFixedPrivateHoleNumericCount electionRMTNumericOriginalBlockCount profile
          else electionRMTNumericOriginalBlockCount profile):Int) (numericCycleCentralizerFactor profile) else 0 := by
  have same:=election_eleven_RMT_ENTIRE_actual_executed_L_plus_R_plus_M_minus_RM_BOTH_columns_ARE_original_BARE_BLOCK_source bound positive
  have first:ElectionAVNetworkWordSame
      (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total)
      (electionAVSourceDualColumn pointed (electionBOriginalLiteralBareTotalBodyDual bound)):=by
    cases pointed
    · exact same.1
    · exact same.2
  have newUnique:electionRationalCycleUnique (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total):=by
    cases pointed <;> exact election_rational_cycle_ENTIRE_add_unique bound _
  have oldUnique:=election_B_source_ENTIRE_actual_literal_TOTAL_BOTH_columns_unique pointed bound
  have getter:=first (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ newUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ oldUnique] at getter
  exact getter.trans (election_B_source_ENTIRE_actual_literal_TOTAL_BOTH_columns_ALL_profile_getters_ARE_full_original_BLOCK_BODY_counts_EVERY_N pointed bound profile)

end



section
open Classical

/-- A factor whose physical degree is at least k shifts agreement by k.
This is the source Cauchy rule, with every original tuple retained. -/
theorem election_cycle_cancel_ENTIRE_CAUCHY_fixed_factor_gains_its_minimum_degree
    (bound degree minimum : Nat) (first last factor : ElectionRationalCycleTable)
    (same : ElectionRationalCycleAgreeThrough degree first last)
    (lower : ElectionRationalCycleMinimumDegree minimum factor) :
    ElectionRationalCycleAgreeThrough (degree+minimum) (electionRationalCycleMul bound first factor)
      (electionRationalCycleMul bound last factor) := by
  intro observe support
  rw [election_rational_cycle_ENTIRE_mul_observation,election_rational_cycle_ENTIRE_mul_observation]
  apply same
  intro key above
  unfold electionRationalCycleObservation
  apply election_sparse_rational_ENTIRE_sum_zero
  intro entry member
  dsimp only
  have size:=lower entry member
  by_cases fits:key.sum+entry.fst.sum≤bound
  · rw [ite_eq_left fits,support _ (by rw [sorted_mass_list_total,List.sum_append];omega),Rat.mul_zero]
  · rw [ite_eq_right fits,Rat.mul_zero]

theorem election_cycle_cancel_ENTIRE_CAUCHY_fixed_LEFT_factor_gains_its_minimum_degree
    (bound degree minimum : Nat) (factor first last : ElectionRationalCycleTable)
    (same : ElectionRationalCycleAgreeThrough degree first last)
    (lower : ElectionRationalCycleMinimumDegree minimum factor) :
    ElectionRationalCycleAgreeThrough (degree+minimum) (electionRationalCycleMul bound factor first)
      (electionRationalCycleMul bound factor last) := by
  intro observe support
  rw [election_rational_cycle_ENTIRE_mul_comm_observation bound factor first,
    election_rational_cycle_ENTIRE_mul_comm_observation bound factor last]
  exact election_cycle_cancel_ENTIRE_CAUCHY_fixed_factor_gains_its_minimum_degree bound degree minimum first last factor same lower observe support

/-- Adams multiplies the complete agreement degree by its positive period. -/
theorem election_cycle_cancel_ENTIRE_ADAMS_multiplies_agreement_degree
    (bound degree period : Nat) (positive : 0<period) (first last : ElectionRationalCycleTable)
    (same : ElectionRationalCycleAgreeThrough degree first last) :
    ElectionRationalCycleAgreeThrough (degree*period) (electionRationalCycleAdams bound first period)
      (electionRationalCycleAdams bound last period) := by
  intro observe support
  rw [election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
  apply same
  intro key above
  by_cases fits:key.sum*period≤bound
  · rw [ite_eq_left fits]
    apply support
    rw [election_power_sum_adams_ENTIRE_key_weight]
    exact Nat.mul_lt_mul_of_pos_right above positive
  · exact ite_eq_right fits

/-- A positive inner index whose linear part is X preserves the entire
leading homogeneous monomial of EVERY original positive source word. -/
theorem election_cycle_cancel_ENTIRE_positive_UNIT_leading_inner_preserves_EVERY_prefix_leading_degree
    (bound : Nat) (inner : ElectionRationalCycleTable)
    (minimum : ElectionRationalCycleMinimumDegree 1 inner)
    (linear : ElectionRationalCycleAgreeThrough 1 inner electionRationalCycleX) :
    ∀ word : List Nat,(∀ period,period∈word→0<period)→
      ElectionRationalCycleAgreeThrough word.sum (electionRationalCyclePrefixProduct bound inner word)
        (electionRationalCyclePrefixProduct bound electionRationalCycleX word) := by
  have xMinimum:ElectionRationalCycleMinimumDegree 1 electionRationalCycleX:=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    decide
  intro word
  induction word using election_block_kernel_product_ENTIRE_finite_word_snoc_induction with
  | empty=>intro _;exact election_rational_cycle_ENTIRE_agree_refl 0 _
  | append stem period ih=>
    intro positive
    have stemPositive:∀ d,d∈stem→0<d:=fun d member=>positive d (List.mem_append_left _ member)
    have periodPositive:0<period:=positive period (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      election_rational_cycle_ENTIRE_source_prefix_product_last,election_rational_cycle_ENTIRE_source_prefix_product_last]
    have before:=election_cycle_cancel_ENTIRE_CAUCHY_fixed_factor_gains_its_minimum_degree bound stem.sum period _ _ _
      (ih stemPositive) (election_rational_cycle_ENTIRE_Adams_period_minimum_degree bound inner minimum period)
    have after:=election_cycle_cancel_ENTIRE_CAUCHY_fixed_LEFT_factor_gains_its_minimum_degree bound period stem.sum _ _ _
      (by simpa only [Nat.one_mul] using election_cycle_cancel_ENTIRE_ADAMS_multiplies_agreement_degree bound 1 period periodPositive inner electionRationalCycleX linear)
      (election_rational_cycle_ENTIRE_prefix_product_minimum_degree bound electionRationalCycleX xMinimum stem)
    exact election_rational_cycle_ENTIRE_agree_trans before (by simpa only [Nat.add_comm] using after)


/-- A composition with a unit-leading positive inner series can be
cancelled one whole degree at a time. The lower-degree observation is
kept explicit, so no infinite-series or support oracle is assumed. -/
theorem election_cycle_cancel_ENTIRE_unit_leading_COMPOSE_cancels_next_complete_degree
    (bound degree : Nat) (within : degree≤bound) (inner first last : ElectionRationalCycleTable)
    (minimum : ElectionRationalCycleMinimumDegree 1 inner)
    (linear : ElectionRationalCycleAgreeThrough 1 inner electionRationalCycleX)
    (firstPositive : ElectionRationalCyclePositiveKeys first) (lastPositive : ElectionRationalCyclePositiveKeys last)
    (firstOrdered : ElectionRationalCycleOrdered first) (lastOrdered : ElectionRationalCycleOrdered last)
    (lower : ∀ observe,(∀ key,degree≤key.sum→observe key=0)→
      electionRationalCycleObservation first observe=electionRationalCycleObservation last observe)
    (composed : ElectionAVNetworkWordSame (electionRationalCycleCompose bound first inner) (electionRationalCycleCompose bound last inner)) :
    ElectionRationalCycleAgreeThrough degree first last := by
  intro observe support
  let value:=fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound inner word) observe
  let remainder:=fun word=>if word.sum<degree then value word-observe word else 0
  have below:∀ key,degree≤key.sum→remainder key=0:=fun key above=>ite_eq_right (by omega)
  have cell (word : List Nat) (positive : ∀ period,period∈word→0<period) (ordered : word.Pairwise (·≤·)) :
      value word=observe word+remainder word:=by
    by_cases smaller:word.sum<degree
    · change value word=observe word+(if word.sum<degree then value word-observe word else 0)
      rw [ite_eq_left smaller,Rat.add_comm,Rat.sub_add_cancel]
    · have enough:degree≤word.sum:=by omega
      have leading:=election_cycle_cancel_ENTIRE_positive_UNIT_leading_inner_preserves_EVERY_prefix_leading_degree
        bound inner minimum linear word positive observe (fun key above=>support key (by omega))
      rw [election_block_substitution_ENTIRE_actual_X_PREFIX_is_WHOLE_base_monomial] at leading
      have sorted:sortedMassList word=word:=by
        apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) ordered
        funext length
        exact (sorted_mass_list_permutation word).count_eq length
      change value word=observe word+(if word.sum<degree then value word-observe word else 0)
      rw [ite_eq_right smaller,Rat.add_zero]
      by_cases fits:word.sum≤bound
      · rw [ite_eq_left fits,sorted] at leading
        exact leading
      · rw [ite_eq_right fits] at leading
        exact leading.trans (support word (by omega)).symm
  have decompose (table : ElectionRationalCycleTable) (positive : ElectionRationalCyclePositiveKeys table)
      (ordered : ElectionRationalCycleOrdered table) :
      electionRationalCycleObservation (electionRationalCycleCompose bound table inner) observe=
        electionRationalCycleObservation table observe+electionRationalCycleObservation table remainder:=by
    rw [election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_observation_add]
    unfold electionRationalCycleObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    exact congrArg (entry.snd*·) (cell entry.fst (positive entry member) (ordered entry member))
  have joined:=composed observe
  rw [decompose first firstPositive firstOrdered,decompose last lastPositive lastOrdered,lower remainder below] at joined
  have cancelled:=congrArg (fun value:Rat=>value-electionRationalCycleObservation last remainder) joined
  rw [Rat.add_sub_cancel,Rat.add_sub_cancel] at cancelled
  exact cancelled

/-- ALL coefficients through the requested cutoff can be recovered
before substitution by cancelling the same unit-leading positive inner.
This justifies recovering the original BARE network equations from their
whole-graph articulation equations; scalar degree agreement is insufficient. -/
theorem election_cycle_cancel_ENTIRE_unit_leading_COMPOSE_IS_INJECTIVE_on_complete_canonical_cycle_indices
    (bound : Nat) (inner first last : ElectionRationalCycleTable)
    (minimum : ElectionRationalCycleMinimumDegree 1 inner)
    (linear : ElectionRationalCycleAgreeThrough 1 inner electionRationalCycleX)
    (firstPositive : ElectionRationalCyclePositiveKeys first) (lastPositive : ElectionRationalCyclePositiveKeys last)
    (firstOrdered : ElectionRationalCycleOrdered first) (lastOrdered : ElectionRationalCycleOrdered last)
    (firstBounded : ElectionRationalCycleBounded bound first) (lastBounded : ElectionRationalCycleBounded bound last)
    (composed : ElectionAVNetworkWordSame (electionRationalCycleCompose bound first inner) (electionRationalCycleCompose bound last inner)) :
    ElectionAVNetworkWordSame first last := by
  have claim:∀ degree,degree≤bound→ElectionRationalCycleAgreeThrough degree first last:=by
    intro degree
    induction degree with
    | zero=>
      intro within
      apply election_cycle_cancel_ENTIRE_unit_leading_COMPOSE_cancels_next_complete_degree bound 0 within inner first last
        minimum linear firstPositive lastPositive firstOrdered lastOrdered _ composed
      intro observe support
      have zero:observe=(fun _:List Nat=>0):=funext (fun key=>support key (Nat.zero_le _))
      rw [zero,election_rational_cycle_ENTIRE_observation_zero,election_rational_cycle_ENTIRE_observation_zero]
    | succ degree ih=>
      intro within
      apply election_cycle_cancel_ENTIRE_unit_leading_COMPOSE_cancels_next_complete_degree bound (degree+1) within inner first last
        minimum linear firstPositive lastPositive firstOrdered lastOrdered _ composed
      intro observe support
      exact ih (by omega) observe (fun key above=>support key (by omega))
  exact election_rational_cycle_ENTIRE_agree_bounded_observation bound first last firstBounded lastBounded (claim bound (Nat.le_refl _))


/-- The actual original articulation input has unit linear term at
EVERY positive global order; the private-zero singleton count is retained. -/
theorem election_cycle_cancel_ENTIRE_actual_original_ARTICULATION_source_HAS_linear_term_X
    (bound : Nat) (positive : 0<bound) : ElectionRationalCycleAgreeThrough 1
      (electionBlockTreeActualRootedArticulationSource bound) electionRationalCycleX := by
  let emptySource:=electionRationalCycleAllValidRootedResult 0
  have unique:electionRationalCycleUnique emptySource:=election_rational_cycle_ENTIRE_compose_unique 0 _ _
  have positiveKeys:ElectionRationalCyclePositiveKeys emptySource:=election_rational_cycle_ENTIRE_compose_positive_keys 0 _ _
    (election_rational_cycle_ENTIRE_final_F_positive_keys 0) (election_rational_cycle_ENTIRE_C_iteration_positive_keys 0 1)
  have only:∀ entry,entry∈emptySource→entry.fst=[]:=by
    intro entry member
    have boundZero:=election_rational_cycle_ENTIRE_compose_bounded 0 _ _ entry member
    exact election_cycle_word_ENTIRE_positive_zero_mass_empty entry.fst (positiveKeys entry member) (by omega)
  have constant:electionRationalCycleGet emptySource []=1:=by
    change electionRationalCycleGet (electionRationalCycleAllValidRootedResult 0) (unrestrictedCycleProfileWord emptyNumericCycleProfile)=1
    have zero:numericCycleProfileWeight emptyNumericCycleProfile=0:=rfl
    rw [election_original_rooted_ENTIRE_actual_source_result_count,zero,ite_eq_left (Nat.le_refl 0),
      election_AV_rooted_SET_ENTIRE_original_F_C_ZERO_weight_coefficient_IS_ONE emptyNumericCycleProfile rfl]
  have empty:ElectionAVNetworkWordSame emptySource electionRationalCycleOne:=by
    intro observe
    have reduce:electionRationalCycleObservation emptySource observe=
        electionRationalCycleObservation emptySource (fun word=>observe []*(if word=[] then 1 else 0)):=by
      unfold electionRationalCycleObservation
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry member
      rw [only entry member]
      simp only [ite_true,Rat.mul_one]
    rw [reduce,election_rational_cycle_ENTIRE_observation_scalar,election_rational_cycle_ENTIRE_observation_actual_get _ unique,constant,Rat.mul_one]
    change observe []=1*observe []+0
    rw [Rat.one_mul,Rat.add_zero]
  have privatePrefix:=election_vall_full_state_ENTIRE_original_ROOTED_sources_agree_at_every_containing_cutoff
    0 (bound-1) (Nat.zero_le _)
  have singleton:=election_rational_cycle_ENTIRE_agree_of_observations 0 _ _ empty
  have originalPrefix:=election_rational_cycle_ENTIRE_agree_trans privatePrefix singleton
  have gained:=election_rational_cycle_ENTIRE_agree_X_one_degree_gain bound 0 _ _ originalPrefix
  have xBounded:ElectionRationalCycleBounded bound electionRationalCycleX:=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    change 1≤bound
    omega
  have xOrdered:ElectionRationalCycleOrdered electionRationalCycleX:=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    exact List.pairwise_singleton _ 1
  intro observe support
  exact (gained observe support).trans
    (election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound electionRationalCycleX xBounded xOrdered observe)

/-- ENTIRE original bare-index cancellation at the SAME actual rooted
substitution. It retains every cycle-profile word; no numerical prefix or
unproved inverse of the rooted graph construction is used. -/
theorem election_cycle_cancel_ENTIRE_actual_original_ARTICULATION_SUBSTITUTION_can_be_CANCELLED_on_ALL_BARE_cycle_index_coefficients
    (bound : Nat) (positive : 0<bound) (first last : ElectionRationalCycleTable)
    (firstPositive : ElectionRationalCyclePositiveKeys first) (lastPositive : ElectionRationalCyclePositiveKeys last)
    (firstOrdered : ElectionRationalCycleOrdered first) (lastOrdered : ElectionRationalCycleOrdered last)
    (firstBounded : ElectionRationalCycleBounded bound first) (lastBounded : ElectionRationalCycleBounded bound last)
    (composed : ElectionAVNetworkWordSame
      (electionRationalCycleCompose bound first (electionBlockTreeActualRootedArticulationSource bound))
      (electionRationalCycleCompose bound last (electionBlockTreeActualRootedArticulationSource bound))) :
    ElectionAVNetworkWordSame first last :=
  election_cycle_cancel_ENTIRE_unit_leading_COMPOSE_IS_INJECTIVE_on_complete_canonical_cycle_indices bound _ first last
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
    (election_cycle_cancel_ENTIRE_actual_original_ARTICULATION_source_HAS_linear_term_X bound positive)
    firstPositive lastPositive firstOrdered lastOrdered firstBounded lastBounded composed


/-- All eleven original BARE S inputs use their full-state graph counter.
The rooted graph population has not been substituted into this definition. -/
noncomputable def electionElevenBareOriginalSeries (bound : Nat) (residual : ElectionOriginalElevenResidual) : ElectionRationalCycleTable :=
  electionNetworkOriginalRootedBodySpecificationDictionary (.series residual) bound

/-- The manuscript's complete bare P/A/D/twenty-series operator, with
X as its vertex variable and the genuine original bare S inputs. -/
noncomputable def electionElevenBareOriginalSnapshot (bound : Nat) : ElectionAVNetworkSnapshotResult ElectionRationalCycleTable :=
  let series:=electionElevenBareOriginalSeries bound
  electionAVNetworkSnapshotDerived (electionRMTRingBodySourceTableOps bound) electionRationalCycleX
    (electionRationalCycleMset bound (series .c)) (electionRationalCycleMset bound (series .d)) series

def ElectionElevenBareArticulationModels (bound : Nat) (bare : ElectionRationalCycleTable) (whole : ElectionAVSourceCycleDual) : Prop :=
  ElectionAVNetworkWordSame (electionRationalCycleCompose bound bare (electionBlockTreeActualRootedArticulationSource bound)) whole.fst

/-- Articulation substitution preserves the SAME literal bare arithmetic
and whole ordinary column. Every product/cutoff/drop/accumulation remains. -/
theorem election_eleven_bare_ENTIRE_actual_ARTICULATION_COMPOSE_models_ALL_literal_dual_operations
    (bound : Nat) : ElectionAVNetworkDualOpsModels (electionRMTRingBodySourceTableOps bound)
      (electionAVNetworkCycleDualOps bound) (ElectionElevenBareArticulationModels bound) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have positive:ElectionRationalCycleMinimumDegree 1 inner:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro observe
    rfl
  · intro observe
    exact election_rational_cycle_ENTIRE_compose_one_observation bound inner observe
  · intro a b xs ys model related observe
    have sums:∀ (left : List ElectionRationalCycleTable) (right : List ElectionAVSourceCycleDual),
        ElectionAVNetworkRelatedLists (ElectionElevenBareArticulationModels bound) left right→
        (left.map (fun table=>electionRationalCycleObservation (electionRationalCycleCompose bound table inner) observe)).sum=
          (right.map (fun table=>electionRationalCycleObservation table.fst (fun word=>if word.sum≤bound then observe word else 0))).sum:=by
      intro left right known
      induction known with
      | nil=>rfl
      | cons here rest ih=>
        simp only [List.map_cons,List.sum_cons]
        have guarded:=here (fun word=>if word.sum≤bound then observe word else 0)
        rw [election_rational_cycle_ENTIRE_bounded_observation bound _ (election_rational_cycle_ENTIRE_compose_bounded bound _ _)] at guarded
        rw [guarded,ih]
    change electionRationalCycleObservation (electionRationalCycleCompose bound (electionRationalCycleAdd bound (a::xs)) inner) observe=
      electionRationalCycleObservation (electionRationalCycleAdd bound (b.fst::ys.map Prod.fst)) observe
    rw [election_rational_cycle_ENTIRE_compose_add_observation bound (a::xs) inner positive,
      election_rational_cycle_ENTIRE_add_observation]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    have guarded:=model (fun word=>if word.sum≤bound then observe word else 0)
    rw [election_rational_cycle_ENTIRE_bounded_observation bound _ (election_rational_cycle_ENTIRE_compose_bounded bound _ _)] at guarded
    rw [guarded,sums xs ys related]
  · intro a b model scalar observe
    change electionRationalCycleObservation (electionRationalCycleCompose bound (electionRationalCycleScale bound a scalar) inner) observe=
      electionRationalCycleObservation (electionRationalCycleScale bound b.fst scalar) observe
    rw [election_rational_cycle_ENTIRE_compose_scale_observation bound a inner positive scalar,
      election_rational_cycle_ENTIRE_scale_observation]
    have guarded:=model (fun word=>if word.sum≤bound then observe word else 0)
    rw [election_rational_cycle_ENTIRE_bounded_observation bound _ (election_rational_cycle_ENTIRE_compose_bounded bound _ _)] at guarded
    exact congrArg (scalar*·) guarded
  · intro a b c d left right observe
    change electionRationalCycleObservation (electionRationalCycleCompose bound (electionRationalCycleMul bound a b) inner) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound c.fst d.fst) observe
    rw [election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound a b inner positive]
    exact (election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _ _ left observe).trans
      (election_rational_cycle_ENTIRE_mul_right_observation_congr bound _ _ _ right observe)

/-- All four literal families P,A,D,new commute with the SAME complete
original articulation substitution, BEFORE identifying the S fixed point. -/
theorem election_eleven_bare_ENTIRE_ALL_P_A_D_SERIES_families_substitute_to_same_original_WHOLE_snapshot
    (bound : Nat) : ElectionAVNetworkSnapshotModels (ElectionElevenBareArticulationModels bound)
      (electionElevenBareOriginalSnapshot bound) (electionAVNetworkGenuineDerived bound) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have positive:ElectionRationalCycleMinimumDegree 1 inner:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound
  have series:∀ q,ElectionElevenBareArticulationModels bound (electionElevenBareOriginalSeries bound q) (electionAVSourceGenuineSeriesDualPort bound q):=by
    intro q observe
    rfl
  have c:ElectionElevenBareArticulationModels bound
      (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .c)) (electionAVSourceGenuineMCPort bound):=by
    intro observe
    exact election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound _ inner positive observe
  have d:ElectionElevenBareArticulationModels bound
      (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d)) (electionAVSourceGenuineMDPort bound):=by
    intro observe
    exact election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound _ inner positive observe
  have atom:ElectionElevenBareArticulationModels bound electionRationalCycleX (inner,electionRationalCycleOne):=by
    intro observe
    exact election_rational_cycle_ENTIRE_compose_X_bounded_ordered_observation bound inner
      (election_rational_cycle_ENTIRE_clean_bounded bound _)
      (election_rational_cycle_ENTIRE_mul_ordered bound _ _)
      observe
  exact election_AV_network_snapshot_ENTIRE_derived_P_A_D_new_preserves_ALL_four_families
    (election_eleven_bare_ENTIRE_actual_ARTICULATION_COMPOSE_models_ALL_literal_dual_operations bound)
    electionRationalCycleX _ _ (inner,electionRationalCycleOne) _ _
    (electionElevenBareOriginalSeries bound) (electionAVSourceGenuineSeriesDualPort bound) atom c d series


/-- Canonical full word alphabets propagate through the literal bare
P/A/D/series operator independently of any desired fixed-point equation. -/
theorem election_eleven_bare_ENTIRE_original_snapshot_ALL_four_families_have_complete_cycle_index_alphabet
    (bound : Nat) (positive : 0<bound) :
    ElectionAVNetworkSnapshotModels (fun first (_:ElectionRationalCycleTable)=>ElectionAVNetworkCycleTableCanonical bound first)
      (electionElevenBareOriginalSnapshot bound) (electionElevenBareOriginalSnapshot bound) := by
  have ops:ElectionAVNetworkDualOpsModels (electionRMTRingBodySourceTableOps bound) (electionRMTRingBodySourceTableOps bound)
      (fun first (_:ElectionRationalCycleTable)=>ElectionAVNetworkCycleTableCanonical bound first):=by
    refine ⟨election_AV_network_genuine_ENTIRE_empty_source_canonical bound,
      election_CDE_promotion_ENTIRE_BOTH_literal_UNIT_unique_ordered_positive_bounded false bound,?_,?_,?_⟩
    · intro a b xs ys canonical related
      have rest:=election_AV_network_genuine_ENTIRE_related_unary_source_properties related
      apply election_AV_network_genuine_ENTIRE_source_ADD_canonical bound
      intro table member
      rcases List.mem_cons.mp member with rfl|member
      · exact canonical
      · exact rest table member
    · intro a b canonical scalar
      exact election_AV_network_genuine_ENTIRE_source_SCALE_canonical bound a canonical scalar
    · intro a b c d left right
      exact election_AV_network_genuine_ENTIRE_source_MUL_canonical bound a b left right
  have series:∀ q,ElectionAVNetworkCycleTableCanonical bound (electionElevenBareOriginalSeries bound q):=by
    intro q
    exact ⟨election_rmt_sparse_ENTIRE_native_component_unique bound _,election_rmt_sparse_ENTIRE_native_component_ordered bound _,
      election_rmt_sparse_ENTIRE_native_component_positive_keys bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  have atom:ElectionAVNetworkCycleTableCanonical bound electionRationalCycleX:=by
    refine ⟨by simp [electionRationalCycleX,electionRationalCycleUnique],?_,election_rational_cycle_ENTIRE_X_positive_keys,?_⟩
    · intro entry member
      have same:=List.mem_singleton.mp member
      subst entry
      exact List.pairwise_singleton _ 1
    · intro entry member
      have same:=List.mem_singleton.mp member
      subst entry
      change 1≤bound
      omega
  have c:=election_AV_network_genuine_ENTIRE_source_MSET_canonical bound _ (series .c)
  have d:=election_AV_network_genuine_ENTIRE_source_MSET_canonical bound _ (series .d)
  exact election_AV_network_snapshot_ENTIRE_derived_P_A_D_new_preserves_ALL_four_families ops
    electionRationalCycleX _ _ electionRationalCycleX _ _
    (electionElevenBareOriginalSeries bound) (electionElevenBareOriginalSeries bound) atom c d series

/-- ENTIRE original BARE series equation at all eleven residuals and
EVERY complete cycle-profile word. Whole-graph articulation is CANCELLED,
using its proved unit linear term, rather than assumed to be X. Both
independent physical head inverses and actual twenty transitions enter
through the previously proved whole-graph equation. -/
theorem election_eleven_bare_ENTIRE_ALL_ELEVEN_original_S_indices_SATISFY_literal_TWENTY_SERIES_equation_BEFORE_articulation
    (bound : Nat) (positive : 0<bound) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionElevenBareOriginalSeries bound residual)
      ((electionElevenBareOriginalSnapshot bound).next residual) := by
  have first:ElectionAVNetworkCycleTableCanonical bound (electionElevenBareOriginalSeries bound residual):=
    ⟨election_rmt_sparse_ENTIRE_native_component_unique bound _,election_rmt_sparse_ENTIRE_native_component_ordered bound _,
      election_rmt_sparse_ENTIRE_native_component_positive_keys bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  have last:=(election_eleven_bare_ENTIRE_original_snapshot_ALL_four_families_have_complete_cycle_index_alphabet bound positive).2.2.2 residual
  apply election_cycle_cancel_ENTIRE_actual_original_ARTICULATION_SUBSTITUTION_can_be_CANCELLED_on_ALL_BARE_cycle_index_coefficients
    bound positive _ _ first.2.2.1 last.2.2.1 first.2.1 last.2.1 first.2.2.2 last.2.2.2
  have naturality:=(election_eleven_bare_ENTIRE_ALL_P_A_D_SERIES_families_substitute_to_same_original_WHOLE_snapshot bound).2.2.2 residual
  intro observe
  have counted:=election_AV_network_genuine_ENTIRE_original_graph_S_dS_DERIVE_snapshot_fixed_equation_COMPLETE_observation bound residual false observe
  exact counted.trans (naturality observe).symm


/-- All five NONEMPTY parallel-rooted classes in the BARE eleven-state
operator are the SAME independently proved original physical BODY ports.
Thus the displayed P equations retain their original graph meanings. -/
theorem election_eleven_bare_ENTIRE_ALL_FIVE_parallel_equations_JOIN_genuine_original_BARE_PHYSICAL_BODY_ports
    (bound : Nat) :
    (electionElevenBareOriginalSnapshot bound).primitive .rap=electionOriginalPAScalarSourceIndex bound ∧
    (electionElevenBareOriginalSnapshot bound).primitive .rbp=electionOriginalPBBareSourceIndex false bound ∧
    (electionElevenBareOriginalSnapshot bound).primitive .c=electionOriginalTruePCScalarSourceIndex bound ∧
    (electionElevenBareOriginalSnapshot bound).primitive .d=electionOriginalTruePDScalarSourceIndex bound ∧
    (electionElevenBareOriginalSnapshot bound).primitive .e=electionOriginalTruePEScalarSourceIndex bound := by
  have md:electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d)=electionOriginalMDScalarSourceIndex bound:=by
    rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · change electionRationalCycleMul bound (electionOriginalA0ScalarSourceIndex bound)
      (electionRationalCycleAdd bound [electionRationalCycleScale bound (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d)) 2,
        electionRationalCycleScale bound electionRationalCycleOne (-1)])=_
    rw [md]
    rfl
  · rfl
  · rfl
  · change electionRationalCycleAdd bound [
      electionRationalCycleScale bound (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d)) 2,
      electionRationalCycleScale bound electionRationalCycleOne (-2),
      electionRationalCycleScale bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) (-1)]=_
    rw [md]
    rfl
  · change electionRationalCycleAdd bound [
      electionRationalCycleScale bound (electionRationalCycleMul bound (electionOriginalMCScalarSourceIndex bound)
        (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d))) 4,
      electionRationalCycleScale bound (electionOriginalMCScalarSourceIndex bound) (-2),
      electionRationalCycleScale bound (electionRationalCycleMset bound (electionElevenBareOriginalSeries bound .d)) (-2)]=_
    rw [md]
    rfl

/-- The other six original parallel classes are empty in the SAME bare
operator, including every original one-way S-only refinement. -/
theorem election_eleven_bare_ENTIRE_ALL_SIX_other_parallel_classes_ARE_EMPTY_in_same_original_operator
    (bound : Nat) :
    (electionElevenBareOriginalSnapshot bound).primitive .ras0=[] ∧
    (electionElevenBareOriginalSnapshot bound).primitive .ras1=[] ∧
    (electionElevenBareOriginalSnapshot bound).primitive .ra1=[] ∧
    (electionElevenBareOriginalSnapshot bound).primitive .rbs0=[] ∧
    (electionElevenBareOriginalSnapshot bound).primitive .rbs1=[] ∧
    (electionElevenBareOriginalSnapshot bound).primitive .rb1=[] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end



section
open Classical

/-- SAME manuscript P/A/D/twenty-series operator, now at an arbitrary
live bare dictionary. Its MSET inputs retain all Adams/EXP operations. -/
def electionElevenBareSnapshot (bound : Nat) (series : ElectionOriginalElevenResidual→ElectionRationalCycleTable) :
    ElectionAVNetworkSnapshotResult ElectionRationalCycleTable :=
  electionAVNetworkSnapshotDerived (electionRMTRingBodySourceTableOps bound) electionRationalCycleX
    (electionRationalCycleMset bound (series .c)) (electionRationalCycleMset bound (series .d)) series

/-- Full coefficient agreement, rather than scalar degree agreement,
is preserved by every literal bare arithmetic operation. -/
theorem election_eleven_recursion_ENTIRE_scalar_dual_operations_preserve_EVERY_cycle_WORD_prefix
    (bound degree : Nat) : ElectionAVNetworkDualOpsModels (electionRMTRingBodySourceTableOps bound)
      (electionRMTRingBodySourceTableOps bound) (ElectionRationalCycleAgreeThrough degree) := by
  refine ⟨election_rational_cycle_ENTIRE_agree_refl degree [],
    election_rational_cycle_ENTIRE_agree_refl degree electionRationalCycleOne,?_,?_,?_⟩
  · intro a b xs ys head related
    have rest:ElectionRationalCycleListsAgreeThrough degree xs ys:=by
      induction related with
      | nil=>exact .nil
      | cons here tail ih=>exact .cons here ih
    exact election_rational_cycle_ENTIRE_agree_add bound degree _ _ (.cons head rest)
  · intro a b same scalar
    exact election_rational_cycle_ENTIRE_agree_scale bound degree a b same scalar
  · intro a b c d left right
    exact election_rational_cycle_ENTIRE_agree_mul bound degree a c b d left right

/-- Every partial literal series dictionary loop gains ONE degree
from its actual X factor. All twenty insertion/update decisions remain. -/
theorem election_eleven_recursion_ENTIRE_literal_SERIES_loop_gains_ONE_cycle_WORD_degree
    (bound degree : Nat) (A D B E : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (heads : ∀ q,ElectionRationalCycleAgreeThrough degree (A q) (B q))
    (tails : ∀ q,ElectionRationalCycleAgreeThrough degree (D q) (E q))
    (pairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual))
    (first last : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (stored : ∀ q,ElectionRationalCycleAgreeThrough (degree+1) (first q) (last q)) :
    ∀ q,ElectionRationalCycleAgreeThrough (degree+1)
      (electionAVNetworkSnapshotSeriesLoop (electionRMTRingBodySourceTableOps bound) electionRationalCycleX A D pairs first q)
      (electionAVNetworkSnapshotSeriesLoop (electionRMTRingBodySourceTableOps bound) electionRationalCycleX B E pairs last q) := by
  induction pairs generalizing first last with
  | nil=>exact stored
  | cons pair rest ih=>
    cases target:electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd with
    | none=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      exact ih first last stored
    | some parent=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      apply ih
      intro q
      by_cases same:electionOriginalElevenResidualLiteralKey q=electionOriginalElevenResidualLiteralKey parent
      · simp only [ite_eq_left same]
        have product:=election_rational_cycle_ENTIRE_agree_mul bound degree _ _ _ _ (heads pair.fst) (tails pair.snd)
        have term:=election_rational_cycle_ENTIRE_agree_X_one_degree_gain bound degree _ _ product
        exact election_rational_cycle_ENTIRE_agree_add bound (degree+1) _ _ (.cons (stored q) (.cons term .nil))
      · simpa only [ite_eq_right same] using stored q

-- Keep the complete twenty-entry loop opaque during operator-field matching.
attribute [local irreducible] electionAVNetworkSnapshotSeriesLoop

/-- ALL eleven live bare rows gain ONE complete word-degree under the
actual P/A/D/MSET/twenty-series update, on arbitrary finite dictionaries.
No graph, count, positivity, grammar or fixed-point premise occurs. -/
theorem election_eleven_recursion_ENTIRE_actual_BARE_operator_gains_ONE_complete_cycle_WORD_degree
    (bound degree : Nat) (first last : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (same : ∀ q,ElectionRationalCycleAgreeThrough degree (first q) (last q)) :
    ∀ q,ElectionRationalCycleAgreeThrough (degree+1)
      ((electionElevenBareSnapshot bound first).next q) ((electionElevenBareSnapshot bound last).next q) := by
  have models:=election_AV_network_snapshot_ENTIRE_derived_P_A_D_new_preserves_ALL_four_families
    (election_eleven_recursion_ENTIRE_scalar_dual_operations_preserve_EVERY_cycle_WORD_prefix bound degree)
    electionRationalCycleX _ _ electionRationalCycleX _ _ first last
    (election_rational_cycle_ENTIRE_agree_refl degree electionRationalCycleX)
    (election_rational_cycle_ENTIRE_agree_MSET bound degree _ _ (same .c))
    (election_rational_cycle_ENTIRE_agree_MSET bound degree _ _ (same .d)) same
  exact election_eleven_recursion_ENTIRE_literal_SERIES_loop_gains_ONE_cycle_WORD_degree bound degree
    _ _ _ _ models.2.1 models.2.2.1 electionHeadLiteralSeriesSourceOrderedPairs _ _
    (fun _=>election_rational_cycle_ENTIRE_agree_refl (degree+1) [])

/-- Every partial source series loop retains its exact cutoff and has
no constant term, independently of all live P/A/D values. -/
theorem election_eleven_recursion_ENTIRE_literal_SERIES_loop_preserves_cutoff_and_MINIMUM_ONE
    (bound : Nat) (A D : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (pairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual))
    (stored : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (bounded : ∀ q,ElectionRationalCycleBounded bound (stored q))
    (minimum : ∀ q,ElectionRationalCycleMinimumDegree 1 (stored q)) :
    ∀ q,ElectionRationalCycleBounded bound
        (electionAVNetworkSnapshotSeriesLoop (electionRMTRingBodySourceTableOps bound) electionRationalCycleX A D pairs stored q) ∧
      ElectionRationalCycleMinimumDegree 1
        (electionAVNetworkSnapshotSeriesLoop (electionRMTRingBodySourceTableOps bound) electionRationalCycleX A D pairs stored q) := by
  have xMinimum:ElectionRationalCycleMinimumDegree 1 electionRationalCycleX:=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    decide
  induction pairs generalizing stored with
  | nil=>
    simp only [electionAVNetworkSnapshotSeriesLoop]
    intro q
    exact ⟨bounded q,minimum q⟩
  | cons pair rest ih=>
    cases target:electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd with
    | none=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      exact ih stored bounded minimum
    | some parent=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      apply ih
      · intro q
        by_cases same:electionOriginalElevenResidualLiteralKey q=electionOriginalElevenResidualLiteralKey parent
        · simp only [ite_eq_left same]
          exact election_rational_cycle_ENTIRE_clean_bounded bound _
        · simpa only [ite_eq_right same] using bounded q
      · intro q
        by_cases same:electionOriginalElevenResidualLiteralKey q=electionOriginalElevenResidualLiteralKey parent
        · simp only [ite_eq_left same]
          apply election_rational_cycle_ENTIRE_add_minimum_degree bound 1
          intro table member
          rcases List.mem_cons.mp member with rfl|member
          · exact minimum q
          · have value:=List.mem_singleton.mp member
            subst table
            exact election_rational_cycle_ENTIRE_mul_minimum_degree bound 1 0 _ _ xMinimum (fun _ _=>Nat.zero_le _)
        · simpa only [ite_eq_right same] using minimum q

/-- The complete bare operator always returns bounded rows with zero
constant, including at the actual original empty private population. -/
theorem election_eleven_recursion_ENTIRE_actual_BARE_operator_outputs_cutoff_and_MINIMUM_ONE
    (bound : Nat) (current : ElectionOriginalElevenResidual→ElectionRationalCycleTable) :
    ∀ q,ElectionRationalCycleBounded bound ((electionElevenBareSnapshot bound current).next q) ∧
      ElectionRationalCycleMinimumDegree 1 ((electionElevenBareSnapshot bound current).next q) :=
  election_eleven_recursion_ENTIRE_literal_SERIES_loop_preserves_cutoff_and_MINIMUM_ONE bound _ _
    electionHeadLiteralSeriesSourceOrderedPairs (fun _=>[]) (fun _ _ member=>by cases member) (fun _ _ member=>by cases member)


/-- The original graph-counted bare indices fix this SAME live operator. -/
theorem election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator
    (bound : Nat) (positive : 0<bound) (q : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionElevenBareOriginalSeries bound q)
      ((electionElevenBareSnapshot bound (electionElevenBareOriginalSeries bound)).next q) :=
  election_eleven_bare_ENTIRE_ALL_ELEVEN_original_S_indices_SATISFY_literal_TWENTY_SERIES_equation_BEFORE_articulation bound positive q

/-- Every actual fixed point has zero constant, from the literal X
factor and ALL insertion decisions; no constant/count premise is assumed. -/
theorem election_eleven_recursion_ENTIRE_EVERY_fixed_point_has_ZERO_constant_observation
    (bound : Nat) (current : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (fixed : ∀ q,ElectionAVNetworkWordSame (current q) ((electionElevenBareSnapshot bound current).next q))
    (q : ElectionOriginalElevenResidual) (observe : List Nat→Rat) (support : ∀ key,0<key.sum→observe key=0) :
    electionRationalCycleObservation (current q) observe=0 := by
  rw [fixed q]
  unfold electionRationalCycleObservation
  apply election_sparse_rational_ENTIRE_sum_zero
  intro entry member
  have minimum:=(election_eleven_recursion_ENTIRE_actual_BARE_operator_outputs_cutoff_and_MINIMUM_ONE bound current q).2 entry member
  rw [support entry.fst (by omega),Rat.mul_zero]

/-- Actual coefficientwise construction from eleven EMPTY S dictionaries;
all P/A/D/MSET/twenty-series work is performed at each iteration. -/
def electionElevenBareIteration (bound : Nat) : Nat→ElectionOriginalElevenResidual→ElectionRationalCycleTable
  | 0=>fun _=>[]
  | steps+1=>(electionElevenBareSnapshot bound (electionElevenBareIteration bound steps)).next

/-- The complete actual bare iteration computes ALL original coefficients
through its iteration number, uniformly at arbitrary requested order. -/
theorem election_eleven_recursion_ENTIRE_EMPTY_initial_BARE_iterations_gain_ALL_original_cycle_WORD_coefficients
    (bound : Nat) (positive : 0<bound) (steps : Nat) :
    ∀ q,ElectionRationalCycleAgreeThrough steps (electionElevenBareIteration bound steps q)
      (electionElevenBareOriginalSeries bound q) := by
  induction steps with
  | zero=>
    intro q observe support
    change 0=electionRationalCycleObservation (electionElevenBareOriginalSeries bound q) observe
    exact (election_eleven_recursion_ENTIRE_EVERY_fixed_point_has_ZERO_constant_observation bound
      (electionElevenBareOriginalSeries bound)
      (election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator bound positive) q observe support).symm
  | succ steps ih=>
    have next:=election_eleven_recursion_ENTIRE_actual_BARE_operator_gains_ONE_complete_cycle_WORD_degree bound steps
      (electionElevenBareIteration bound steps) (electionElevenBareOriginalSeries bound) ih
    intro q
    exact election_rational_cycle_ENTIRE_agree_trans (next q)
      (election_rational_cycle_ENTIRE_agree_of_observations (steps+1) _ _
        (fun observe=>(election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator bound positive q observe).symm))

/-- N+3 complete bare iterations determine EVERY original S coefficient
through arbitrary N, with no expected graph coefficient or grammar input. -/
theorem election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_iterations_PRODUCE_ALL_original_S_cycle_indices
    (bound : Nat) (positive : 0<bound) (q : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionElevenBareIteration bound (bound+3) q) (electionElevenBareOriginalSeries bound q) := by
  have bounded:ElectionRationalCycleBounded bound (electionElevenBareIteration bound (bound+3) q):=
    (election_eleven_recursion_ENTIRE_actual_BARE_operator_outputs_cutoff_and_MINIMUM_ONE bound (electionElevenBareIteration bound (bound+2)) q).1
  exact election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _ bounded
    (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_agree_mono (by omega : bound≤bound+3)
      (election_eleven_recursion_ENTIRE_EMPTY_initial_BARE_iterations_gain_ALL_original_cycle_WORD_coefficients bound positive (bound+3) q))

/-- The original explicit bare equations have a UNIQUE full cycle-index
solution at every requested order, on arbitrary finite rational dictionaries.
The zero constant, support/order normalization and desired graph counts are
NOT premises: the literal fixed-point equation forces the same coefficients. -/
theorem election_eleven_recursion_ENTIRE_original_BARE_equations_HAVE_UNIQUE_complete_cycle_index_solution
    (bound : Nat) (positive : 0<bound) (candidate : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (fixed : ∀ q,ElectionAVNetworkWordSame (candidate q) ((electionElevenBareSnapshot bound candidate).next q)) :
    ∀ q,ElectionAVNetworkWordSame (candidate q) (electionElevenBareOriginalSeries bound q) := by
  have original:=election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator bound positive
  have agreement:∀ degree,∀ q,ElectionRationalCycleAgreeThrough degree (candidate q) (electionElevenBareOriginalSeries bound q):=by
    intro degree
    induction degree with
    | zero=>
      intro q observe support
      rw [election_eleven_recursion_ENTIRE_EVERY_fixed_point_has_ZERO_constant_observation bound candidate fixed q observe support,
        election_eleven_recursion_ENTIRE_EVERY_fixed_point_has_ZERO_constant_observation bound (electionElevenBareOriginalSeries bound) original q observe support]
    | succ degree ih=>
      have next:=election_eleven_recursion_ENTIRE_actual_BARE_operator_gains_ONE_complete_cycle_WORD_degree bound degree candidate
        (electionElevenBareOriginalSeries bound) ih
      intro q observe support
      exact (fixed q observe).trans ((next q observe support).trans (original q observe).symm)
  intro q observe
  have bounded:=(election_eleven_recursion_ENTIRE_actual_BARE_operator_outputs_cutoff_and_MINIMUM_ONE bound candidate q).1
  have nextPrefix:=election_rational_cycle_ENTIRE_agree_trans
    (election_rational_cycle_ENTIRE_agree_of_observations bound _ _ (fun obs=>(fixed q obs).symm)) (agreement bound q)
  exact (fixed q observe).trans (election_rational_cycle_ENTIRE_agree_bounded_observation bound _ _ bounded
    (election_rational_cycle_ENTIRE_clean_bounded bound _) nextPrefix observe)


/-- Every literal insertion leaves a unique actual dictionary, even
for arbitrary live coefficient values and all non-target states. -/
theorem election_eleven_recursion_ENTIRE_literal_SERIES_loop_preserves_unique_DICTIONARY_getters
    (bound : Nat) (A D : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (pairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual))
    (stored : ElectionOriginalElevenResidual→ElectionRationalCycleTable)
    (unique : ∀ q,electionRationalCycleUnique (stored q)) :
    ∀ q,electionRationalCycleUnique
      (electionAVNetworkSnapshotSeriesLoop (electionRMTRingBodySourceTableOps bound) electionRationalCycleX A D pairs stored q) := by
  induction pairs generalizing stored with
  | nil=>simpa only [electionAVNetworkSnapshotSeriesLoop] using unique
  | cons pair rest ih=>
    cases target:electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd with
    | none=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      exact ih stored unique
    | some parent=>
      simp only [electionAVNetworkSnapshotSeriesLoop,target]
      apply ih
      intro q
      by_cases same:electionOriginalElevenResidualLiteralKey q=electionOriginalElevenResidualLiteralKey parent
      · simp only [ite_eq_left same]
        exact election_rational_cycle_ENTIRE_add_unique bound _
      · simpa only [ite_eq_right same] using unique q

/-- ALL states of the computed original bare producer have true unique
getters after N+3 iterations, not merely equal summed observations. -/
theorem election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_dictionaries_HAVE_unique_GETTERS
    (bound : Nat) (q : ElectionOriginalElevenResidual) :
    electionRationalCycleUnique (electionElevenBareIteration bound (bound+3) q) :=
  election_eleven_recursion_ENTIRE_literal_SERIES_loop_preserves_unique_DICTIONARY_getters bound _ _
    electionHeadLiteralSeriesSourceOrderedPairs (fun _=>[]) (fun _=>List.nodup_nil) q

/-- EVERY original bare S profile, including full original centralizers,
empty private stocks and overflow zeros, is recovered by the actual
computed N+3 dictionary getter at arbitrary N and all eleven residuals. -/
theorem election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_GETTERS_COUNT_ALL_original_S_GRAPH_profiles
    (bound : Nat) (positive : 0<bound) (q : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionElevenBareIteration bound (bound+3) q) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionOriginalNumericSResidualSourceEvaluator q profile:Int) (numericCycleCentralizerFactor profile) else 0 := by
  have same:=election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_iterations_PRODUCE_ALL_original_S_cycle_indices bound positive q
    (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
  have originalUnique:electionRationalCycleUnique (electionElevenBareOriginalSeries bound q):=
    election_rmt_sparse_ENTIRE_native_component_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
      (election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_dictionaries_HAVE_unique_GETTERS bound q),
    election_rational_cycle_ENTIRE_observation_actual_get _ originalUnique] at same
  exact same.trans (election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant q) profile)

/-- The newly computed BARE producer is substituted, then Adams-scaled
and restricted at p1=0 in exactly the order of the real symbolic caller. -/
def electionElevenComputedBareNativeSeriesSource (bound level : Nat) (q : ElectionOriginalElevenResidual) : ElectionRationalCycleTable :=
  electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
    (electionRationalCycleCompose bound (electionElevenBareIteration bound (bound+3) q)
      (electionBlockTreeActualRootedArticulationSource bound)) level)

/-- The SAME actual symbolic caller source is the newly computed
original bare series at every complete cycle WORD and reached level. -/
theorem election_eleven_recursion_ENTIRE_computed_BARE_then_ARTICULATION_ADAMS_pONE_SOURCE_IS_original_actual_NETWORK_series_port
    (bound : Nat) (positive : 0<bound) (level : Nat) (q : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionElevenComputedBareNativeSeriesSource bound level q)
      (electionAVNetworkOriginalProjectedAdamsSeries bound level q).fst := by
  have bare:=election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_iterations_PRODUCE_ALL_original_S_cycle_indices bound positive q
  have whole:=election_rational_cycle_ENTIRE_compose_outer_observation_congr bound _ _
    (electionBlockTreeActualRootedArticulationSource bound) bare
  intro observe
  change electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
    (electionRationalCycleCompose bound (electionElevenBareIteration bound (bound+3) q) (electionBlockTreeActualRootedArticulationSource bound)) level)) observe=
    electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
      (electionRationalCycleCompose bound (electionElevenBareOriginalSeries bound q) (electionBlockTreeActualRootedArticulationSource bound)) level)) observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
  exact whole _

/-- ENTIRE native symbolic NETWORK run, actual signed-X construction,
all reached level reads and EVERY coefficient/WORD of every S dictionary
are joined to the independently computed original BARE N+3 producer.
No table, count, cache, successful-read or grammar premise occurs. -/
theorem election_eleven_recursion_ENTIRE_actual_raw_symbolic_NETWORK_EVERY_S_read_models_same_computed_original_BARE_cycle_indices
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ stock native,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVLiteralMixedNetworkLevels env (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      ElectionAVNetworkLevelStoreDomain bound 0 native ∧
      (∀ level,0<level→level≤bound→∃ actual,native level=some actual ∧
        ∀ q,ElectionAVMixedArrayModels bound (actual.series q).fst (electionElevenComputedBareNativeSeriesSource bound level q)) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,nSafe,sSafe,nStable,sStable,graph,ports⟩:=
    election_AV_GLOBALS_MIXED_ENTIRE_actual_original_signed_X_TO_WHOLE_raw_NETWORK_original_GRAPH_sources_STABILIZATION_ALL_WORDS_and_NO_missing_higher_reads env bound positive
  refine ⟨stock,native,constructed,nDone,nDomain,?_⟩
  intro level levelPositive within
  obtain ⟨actual,present,counted⟩:=ports level levelPositive within
  refine ⟨actual,present,?_⟩
  intro q
  have nativeSeries:ElectionAVMixedArrayModels bound (actual.series q).fst (electionAVNetworkOriginalProjectedAdamsSeries bound level q).fst:=
    (counted q false).1
  exact election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ nativeSeries
    (fun observe=>(election_eleven_recursion_ENTIRE_computed_BARE_then_ARTICULATION_ADAMS_pONE_SOURCE_IS_original_actual_NETWORK_series_port
      bound positive level q observe).symm)

/-- Pole exchange interchanges the genuine C/D tags, independently of
private labels, so no original C or D graph is fixed by that action. -/
theorem election_eleven_exchange_ENTIRE_original_C_D_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))∈[10,12]) :
    ¬transportedRelation (electionSPPhysicalPoleActionLabels true labels) network=network := by
  intro fixed
  have code:=election_sp_profile_action_ENTIRE_ALL_graph_native_pole_action true labels network
  rw [fixed] at code
  change electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)=
    electionOriginalExecutablePoleSwap (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)) at code
  rw [election_mso_native_poles_ENTIRE_original_swap_code] at code
  have same:=congrArg (fun state=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) code
  have swap:=(election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with first|second
  · have other:=same.trans (swap.mpr first)
    omega
  · have other:=swap.mp (same.symm.trans second)
    omega

/-- Exact manuscript clause: NO accepted original series network is
fixed by pole exchange, for ANY physical private permutation. The five
tags and impossibility of E are derived from its original graph domain;
there is no residual-table, grammar or bounded-test premise. -/
theorem election_eleven_exchange_ENTIRE_ALL_original_ACCEPTED_SERIES_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (branch : ElectionSPActualNonemptyParallelBranch network)
    (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))≠0) :
    ¬transportedRelation (electionSPPhysicalPoleActionLabels true labels) network=network := by
  obtain ⟨joint,separated⟩:=election_sp_branch_ENTIRE_actual_branch_has_separator vertices network branch
  have connected:=election_series_cut_ENTIRE_domain_raw_connected network branch.1 joint
  have tags:=election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1) (connected _ _) accepted
  have notE:=election_series_E_ENTIRE_ALL_actual_original_S_BRANCHES_native_TAG_NE_E vertices network branch
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tags
  rcases tags with a|b|c|d|e
  · exact election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
      vertices labels network (by simp only [List.mem_cons];exact Or.inl a)
  · exact election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
      vertices labels network (by simp only [List.mem_cons];exact Or.inr (Or.inl b))
  · exact election_eleven_exchange_ENTIRE_original_C_D_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
      vertices labels network (by simp only [List.mem_cons];exact Or.inl c)
  · exact election_eleven_exchange_ENTIRE_original_C_D_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
      vertices labels network (by simp only [List.mem_cons];exact Or.inr (Or.inl d))
  · exact False.elim (notE e)

/-- All-order joining interface for the manuscript's explicit system:
the genuine bare S equations, their coefficientwise unique solution and
actual N+3 getters, executed RMT block counts in BOTH columns, the exact
block-tree rooted equation, original connected counts and native public
cache correspondence. The structural/tag/table and individual M/R/RM
clauses remain the separately registered graph theorems; this interface
does not infer a congruence from finite network tests. -/
theorem election_eleven_ENTIRE_original_BARE_equations_UNIQUE_indices_RMT_BLOCK_TREE_and_actual_SOURCE
    (bound : Nat) (positive : 0<bound) :
    (∀ q,ElectionAVNetworkWordSame (electionElevenBareOriginalSeries bound q)
      ((electionElevenBareSnapshot bound (electionElevenBareOriginalSeries bound)).next q)) ∧
    (∀ candidate : ElectionOriginalElevenResidual→ElectionRationalCycleTable,
      (∀ q,ElectionAVNetworkWordSame (candidate q) ((electionElevenBareSnapshot bound candidate).next q))→
      ∀ q,ElectionAVNetworkWordSame (candidate q) (electionElevenBareOriginalSeries bound q)) ∧
    (∀ q profile,electionRationalCycleGet (electionElevenBareIteration bound (bound+3) q)
      (unrestrictedCycleProfileWord profile)=
        if numericCycleProfileWeight profile≤bound then
          mkRat (electionOriginalNumericSResidualSourceEvaluator q profile:Int) (numericCycleCentralizerFactor profile) else 0) ∧
    (∀ pointed profile,electionRationalCycleGet
      (electionAVSourceDualColumn pointed (electionElevenExecutedBareRMTTerms bound).total)
      (unrestrictedCycleProfileWord profile)=
        if numericCycleProfileWeight profile≤bound then
          mkRat ((if pointed then electionRMOriginalFixedPrivateHoleNumericCount electionRMTNumericOriginalBlockCount profile
            else electionRMTNumericOriginalBlockCount profile):Int) (numericCycleCentralizerFactor profile) else 0) ∧
    ElectionAVNetworkWordSame
      (electionVallFullStateRootedStep bound (electionBlockTreeActualRootedArticulationSource bound))
      (electionBlockTreeActualRootedArticulationSource bound) ∧
    (∀ profile,0<numericCycleProfileWeight profile→numericCycleProfileWeight profile≤bound→
      electionRationalCycleGet (electionVallFullStateCycleIndexProducer bound) (unrestrictedCycleProfileWord profile)=
        mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile)) ∧
    (∀ (env : ElectionAVLiteralGlobalEnvironment) (requests : List ElectionAVPublicScalarJoinedRequest),
      (electionAVPublicScalarCountQuery (bound:Int) (electionAVPublicScalarJoinedHistory (Other:=Unit) requests)).value=
        .ok (electionAVPublicScalarFractionInt (electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) bound))) := by
  exact ⟨election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator bound positive,
    election_eleven_recursion_ENTIRE_original_BARE_equations_HAVE_UNIQUE_complete_cycle_index_solution bound positive,
    election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_GETTERS_COUNT_ALL_original_S_GRAPH_profiles bound positive,
    election_eleven_RMT_ENTIRE_actual_executed_BOTH_BARE_BLOCK_getters_ARE_complete_original_PHYSICAL_GRAPH_counts bound positive,
    election_vall_full_state_ENTIRE_original_C_BULLET_fixes_uncompressed_BLOCK_TREE_STEP bound,
    election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs bound,
    fun env requests=>election_vall_full_state_ENTIRE_actual_public_COUNT_after_ALL_mixed_histories_RETURNS_independent_uncompressed_CYCLE_INDEX
      env requests bound positive⟩

end



section
open Classical

/-- Killing the first power sum preserves all four complete dictionary
conditions. No expected coefficients or special source table are assumed. -/
theorem election_derangement_full_ENTIRE_pONE_ZERO_preserves_complete_dictionary_alphabet
    (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (ordered : ElectionRationalCycleOrdered table)
    (positive : ElectionRationalCyclePositiveKeys table) (bounded : ElectionRationalCycleBounded bound table) :
    electionRationalCycleUnique (electionRMTLiteralFirstInputZero table) ∧
      ElectionRationalCycleOrdered (electionRMTLiteralFirstInputZero table) ∧
      ElectionRationalCyclePositiveKeys (electionRMTLiteralFirstInputZero table) ∧
      ElectionRationalCycleBounded bound (electionRMTLiteralFirstInputZero table) := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique)),?_,?_,?_⟩
  · intro entry member
    exact ordered entry (List.mem_filter.mp member).1
  · intro entry member
    exact positive entry (List.mem_filter.mp member).1
  · intro entry member
    exact bounded entry (List.mem_filter.mp member).1

/-- Literal multiplication retains the unit cycle of EVERY left source
key, through the independent factors, collisions and cleanup. -/
theorem election_derangement_full_ENTIRE_actual_MUL_retains_EVERY_required_unit_cycle
    (bound : Nat) (first second : ElectionRationalCycleTable)
    (units : ∀ entry,entry∈first→1∈entry.fst) :
    ∀ entry,entry∈electionRationalCycleMul bound first second→1∈entry.fst := by
  intro entry member
  obtain ⟨left,leftMember,right,rightMember,same,rest⟩:=election_rational_cycle_ENTIRE_mul_physical_keys
    bound first second entry.fst (List.mem_map.mpr ⟨entry,member,rfl⟩)
  rw [same]
  exact (sorted_mass_list_permutation _).mem_iff.mpr (List.mem_append_left _ (units left leftMember))

/-- Every actual p1 R articulation key retains its physical root unit.
This is a property of the real MUL execution, not an assumed alphabet. -/
theorem election_derangement_full_ENTIRE_original_ARTICULATION_every_stored_key_HAS_unit
    (bound : Nat) : ∀ entry,entry∈electionBlockTreeActualRootedArticulationSource bound→1∈entry.fst := by
  apply election_derangement_full_ENTIRE_actual_MUL_retains_EVERY_required_unit_cycle
  intro entry member
  have same:=List.mem_singleton.mp member
  subst entry
  exact List.mem_singleton_self 1

/-- A whole source dictionary retaining a physical root has zero
observation after p1=0, including arbitrary signed coefficients. -/
theorem election_derangement_full_ENTIRE_pONE_ZERO_KILLS_actual_root_retaining_source
    (table : ElectionRationalCycleTable) (units : ∀ entry,entry∈table→1∈entry.fst) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTLiteralFirstInputZero table) observe=0 := by
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
  unfold electionRationalCycleObservation
  apply election_sparse_rational_ENTIRE_sum_zero
  intro entry member
  dsimp only
  rw [ite_eq_left (units entry member),Rat.mul_zero]

/-- Exact whole block-tree specialization: p1=0 kills BOTH the rooted
term and the incidence product. The surviving ordinary B is the SAME
original block-and-articulation source, at every complete cycle word. -/
theorem election_derangement_full_ENTIRE_pONE_ZERO_KILLS_BOTH_rooted_DISSYMMETRY_terms
    (bound : Nat) : ElectionAVNetworkWordSame
      (electionRMTLiteralFirstInputZero (electionAVPublicUnmarkedActualSource bound))
      (electionRMTLiteralFirstInputZero (electionBOriginalWholeTotalSource false bound)) := by
  have rootedUnits:=election_derangement_full_ENTIRE_original_ARTICULATION_every_stored_key_HAS_unit bound
  have productUnits:=election_derangement_full_ENTIRE_actual_MUL_retains_EVERY_required_unit_cycle bound
    (electionBlockTreeActualRootedArticulationSource bound) (electionBOriginalWholeTotalSource true bound) rootedUnits
  intro observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
  unfold electionAVPublicUnmarkedActualSource
  rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ (by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact election_rational_cycle_ENTIRE_clean_bounded bound _
    · exact election_rational_cycle_ENTIRE_compose_bounded bound _ _
    · exact election_rational_cycle_ENTIRE_clean_bounded bound _)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  have rootZero:=election_derangement_full_ENTIRE_pONE_ZERO_KILLS_actual_root_retaining_source _ rootedUnits observe
  have productZero:=election_derangement_full_ENTIRE_pONE_ZERO_KILLS_actual_root_retaining_source _ productUnits observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at rootZero productZero
  have productBounded:ElectionRationalCycleBounded bound
      (electionRationalCycleMul bound (electionBlockTreeActualRootedArticulationSource bound)
        (electionBOriginalWholeTotalSource true bound)):=election_rational_cycle_ENTIRE_clean_bounded bound _
  rw [rootZero,election_rational_cycle_ENTIRE_scale_bounded_observation bound _ productBounded,
    productZero,Rat.mul_zero,Rat.zero_add,Rat.add_zero]

/-- Killing B's first OUTER input before the real articulation COMPOSE
is exactly killing p1 in its full substituted output. Complete output
alphabets and every original profile are retained; Adams>=2 is untouched. -/
theorem election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_IS_pONE_ZERO_of_SAME_full_STATE_BLOCK
    (bound : Nat) : ElectionAVNetworkWordSame (electionRMTNativeDerangementIndex bound)
      (electionRMTLiteralFirstInputZero (electionVallFullStateWholeBlockSource false bound)) := by
  have outerPositive:ElectionRationalCyclePositiveKeys (electionVallFullStateBlockBodySource false bound):=
    election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys bound
  have innerPositive:=election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound
  have wholePositive:ElectionRationalCyclePositiveKeys (electionVallFullStateWholeBlockSource false bound):=
    election_rational_cycle_ENTIRE_compose_positive_keys bound _ _ outerPositive innerPositive
  have target:=election_derangement_full_ENTIRE_pONE_ZERO_preserves_complete_dictionary_alphabet bound
    (electionVallFullStateWholeBlockSource false bound) (election_rational_cycle_ENTIRE_compose_unique bound _ _)
    (election_rational_cycle_ENTIRE_compose_ordered bound _ _) wholePositive
    (election_rational_cycle_ENTIRE_compose_bounded bound _ _)
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) target.1
    (election_rational_cycle_ENTIRE_compose_ordered bound _ _) target.2.1
    (fun entry member key present=>by
      have large:=(election_rmt_output_ENTIRE_actual_B_ZERO_X2_WHOLE_output_ALPHABET bound entry member).2.1 key present
      omega) target.2.2.1
    (election_rational_cycle_ENTIRE_compose_bounded bound _ _) target.2.2.2
  intro profile within
  rw [election_RM_level_ENTIRE_literal_FIRST_input_ZERO_getter_ALL_keys]
  by_cases unit:1∈unrestrictedCycleProfileWord profile
  · rw [ite_eq_left unit]
    exact election_rmt_output_ENTIRE_actual_B_ZERO_X2_ALL_bad_SOURCE_keys_ZERO bound _
      (Or.inr (Or.inl ⟨1,unit,by decide⟩))
  · rw [ite_eq_right unit]
    have absent:profile.multiplicity 1=0:=by
      have noUnit:List.count 1 (unrestrictedCycleProfileWord profile)=0:=List.count_eq_zero.mpr unit
      rw [unrestricted_profile_word_multiplicity] at noUnit
      exact noUnit
    exact election_rmt_sparse_ENTIRE_literal_B_ZERO_X2_WHOLE_original_DERANGEMENT_getter bound profile absent

/-- ENTIRE original one-pass cycle-index identity, with the independently
constructed uncompressed full-state index. It holds at EVERY order and
for ALL linear power-sum observations, including every absent/zero key.
No eleven-state, graph-mask, palette, count or cache premise is supplied. -/
theorem election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_EQUALS_original_constructed_CYCLE_INDEX_at_pONE_ZERO
    (bound : Nat) : ElectionAVNetworkWordSame (electionRMTNativeDerangementIndex bound)
      (electionRMTLiteralFirstInputZero (electionVallFullStateCycleIndexProducer bound)) := by
  have whole:=election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_IS_pONE_ZERO_of_SAME_full_STATE_BLOCK bound
  have blocks:=election_vall_full_state_ENTIRE_BOTH_WHOLE_RMT_columns_JOIN_actual_original_BLOCK_SOURCE false bound
  have plain:=election_derangement_full_ENTIRE_pONE_ZERO_KILLS_BOTH_rooted_DISSYMMETRY_terms bound
  have constructed:=election_vall_full_state_ENTIRE_constructed_N_PLUS_ONE_ROOTED_then_RMT_DISSYMMETRY_producer_IS_actual_public_SOURCE bound
  intro observe
  have first:=whole observe
  have middle:=plain observe
  simp only [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at first middle ⊢
  exact first.trans ((blocks (fun word=>if 1∈word then 0 else observe word)).trans
    (middle.symm.trans (constructed (fun word=>if 1∈word then 0 else observe word)).symm))


/-- The one-pass sparse index is the SAME actual ordinary level-ONE
BLOCK source, including every raw word, zero/default and cutoff. -/
theorem election_derangement_full_ENTIRE_one_PASS_index_IS_actual_NATIVE_level_ONE_source
    (bound : Nat) : ElectionAVNetworkWordSame (electionRMTNativeDerangementIndex bound)
      (electionBOriginalTotalLevelSource false bound 1) := by
  have whole:=election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_IS_pONE_ZERO_of_SAME_full_STATE_BLOCK bound
  have blocks:=election_vall_full_state_ENTIRE_BOTH_WHOLE_RMT_columns_JOIN_actual_original_BLOCK_SOURCE false bound
  have bounded:ElectionRationalCycleBounded bound (electionBOriginalWholeTotalSource false bound):=
    election_rational_cycle_ENTIRE_compose_bounded bound _ _
  intro observe
  change electionRationalCycleObservation (electionRMTNativeDerangementIndex bound) observe=
    electionRationalCycleObservation (electionRMTLiteralFirstInputZero
      (electionRationalCycleAdams bound (electionBOriginalWholeTotalSource false bound) 1)) observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rational_cycle_ENTIRE_Adams_unit_bounded_observation bound _ bounded]
  have first:=whole observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at first
  exact first.trans (blocks _)

/-- Every raw getter of the computed one-pass index is the actual native
level-ONE getter. No sortedness, profile or expected support is premised. -/
theorem election_derangement_full_ENTIRE_one_PASS_EVERY_raw_WORD_getter_IS_actual_NATIVE_level_ONE
    (bound : Nat) (word : List Nat) :
    electionRationalCycleGet (electionRMTNativeDerangementIndex bound) word=
      electionRationalCycleGet (electionBOriginalTotalLevelSource false bound 1) word := by
  have same:=election_derangement_full_ENTIRE_one_PASS_index_IS_actual_NATIVE_level_ONE_source bound
    (fun key=>if key=word then 1 else 0)
  have onepassUnique:electionRationalCycleUnique (electionRMTNativeDerangementIndex bound):=
    election_rational_cycle_ENTIRE_compose_unique bound _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ onepassUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _
      (election_B_level_ENTIRE_actual_literal_TOTAL_BOTH_columns_unique_bounded false bound 1 (by decide)).1] at same
  exact same

/-- Every positive fixed-point-free original profile is recovered at
EVERY containing cutoff by the SAME one-pass sparse evaluation, with its
full original centralizer. No physical count is an evaluator input. -/
theorem election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order
    (bound : Nat) (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile)
    (within : numericCycleProfileWeight profile≤bound) (absent : profile.multiplicity 1=0) :
    electionRationalCycleGet (electionRMTNativeDerangementIndex bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile) := by
  have noUnit:1∉unrestrictedCycleProfileWord profile:=by
    apply List.count_eq_zero.mp
    rw [unrestricted_profile_word_multiplicity,absent]
  have unique:electionRationalCycleUnique (electionVallFullStateCycleIndexProducer bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  have filteredUnique:electionRationalCycleUnique
      (electionRMTLiteralFirstInputZero (electionVallFullStateCycleIndexProducer bound)):=
    List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique))
  have same:=election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_EQUALS_original_constructed_CYCLE_INDEX_at_pONE_ZERO bound
    (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)
  have onepassUnique:electionRationalCycleUnique (electionRMTNativeDerangementIndex bound):=
    election_rational_cycle_ENTIRE_compose_unique bound _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ onepassUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ filteredUnique,
    election_RM_level_ENTIRE_literal_FIRST_input_ZERO_getter_ALL_keys,ite_eq_right noUnit] at same
  exact same.trans (election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs
    bound profile positive within)

/-- The complete fixed-point-free coefficient is independent of all
larger truncation orders, rather than merely stable on a tested prefix. -/
theorem election_derangement_full_ENTIRE_one_PASS_ALL_original_profile_getters_containing_cutoff_independent
    (first last : Nat) (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile)
    (left : numericCycleProfileWeight profile≤first) (right : numericCycleProfileWeight profile≤last)
    (absent : profile.multiplicity 1=0) :
    electionRationalCycleGet (electionRMTNativeDerangementIndex first) (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRMTNativeDerangementIndex last) (unrestrictedCycleProfileWord profile) := by
  rw [election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order
    first profile positive left absent,
    election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order
      last profile positive right absent]

/-- ENTIRE actual sparse memo return after arbitrary FOUR-API cold
histories. A SINGLE returned dictionary supplies ALL degree-N words of
this SAME one-pass producer; no cache, success, alphabet, or count model
is an input. Its model is DERIVED from actual hit/miss execution. -/
theorem election_derangement_full_ENTIRE_actual_single_MEMO_dictionary_AFTER_ALL_histories_IS_EVERY_degree_N_one_PASS_coefficient
    (requests : List ElectionAVSourceFixedMixedRequest) (bound : Nat) (positive : 0<bound) :
    ∃ value,(electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory requests).lower.lower (bound:Int)).value=some (.ok value) ∧
      ElectionAVDerangementMemoValueModels (bound:Int) value ∧
      electionAVDerangementTermsAssertion bound value=true ∧
      ∀ word,electionRationalCycleGet value.terms word=
        if word.sum=bound then electionRationalCycleGet (electionRMTNativeDerangementIndex bound) word else 0 := by
  have called:=election_AV_source_fixed_ENTIRE_actual_INDEX_query_AFTER_ALL_FOUR_API_histories_RETURNS_complete_original_WORD_counts_or_exact_error
    requests (bound:Int)
  rw [ite_eq_right (by omega : ¬(bound:Int)<1)] at called
  obtain ⟨value,done,models⟩:=called
  refine ⟨value,done,models,by simpa only [Int.toNat_natCast] using models.2.1,?_⟩
  intro word
  have counted:=models.2.2 word
  rw [Int.toNat_natCast,←election_derangement_full_ENTIRE_one_PASS_EVERY_raw_WORD_getter_IS_actual_NATIVE_level_ONE bound word] at counted
  exact counted

/-- The SAME memo dictionary, after arbitrary real histories, returns
exact original physical graph counts through Fraction and native INT,
with denominator ONE. It simultaneously retains every one-pass word. -/
theorem election_derangement_full_ENTIRE_actual_single_MEMO_one_PASS_ALL_WORDS_and_EXACT_original_PHYSICAL_INT
    (requests : List ElectionAVSourceFixedMixedRequest) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (positive : 0<vertices.elements.length) (derangement : ∀ v,labels.forward v≠v) :
    ∃ value,(electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory requests).lower.lower
        (vertices.elements.length:Int)).value=some (.ok value) ∧
      electionAVDerangementTermsAssertion vertices.elements.length value=true ∧
      (∀ word,electionRationalCycleGet value.terms word=
        if word.sum=vertices.elements.length then
          electionRationalCycleGet (electionRMTNativeDerangementIndex vertices.elements.length) word else 0) ∧
      electionAVDerangementSourceFraction value (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
        (actualAllValidStrongFixedNumber vertices labels:Rat) ∧
      (electionAVDerangementSourceFraction value (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))).den=1 ∧
      electionAVDerangementSourceNativeInt value (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
        (actualAllValidStrongFixedNumber vertices labels:Int) := by
  obtain ⟨value,done,models,assertion,words⟩:=
    election_derangement_full_ENTIRE_actual_single_MEMO_dictionary_AFTER_ALL_histories_IS_EVERY_degree_N_one_PASS_coefficient
      requests vertices.elements.length positive
  have exactCount:=election_AV_public_ENTIRE_counted_DERANGEMENT_dictionary_actual_FRACTION_IS_full_original_PHYSICAL_GRAPH_count
    vertices labels positive derangement value models
  have native:=election_AV_public_ENTIRE_counted_DERANGEMENT_dictionary_actual_denominator_nonnegative_numerator_and_native_INT_return
    vertices labels positive derangement value models
  exact ⟨value,done,assertion,words,exactCount,native.1,native.2.2.2⟩

/-- Entire original one-pass statement and its actual ROOTED-then-memo
schedule. The uncompressed B, all surviving p_d psi_d(R) inputs, all
complete fixed-point-free coefficients and ONE actual sparse dictionary
are joined, without a mask scan, palette system or assumed grammar. -/
theorem election_derangement_full_ENTIRE_ORIGINAL_one_PASS_cycle_index_ALL_orders_and_actual_ROOTED_MEMO_SOURCE
    : (∀ bound,ElectionAVNetworkWordSame (electionRMTNativeDerangementIndex bound)
        (electionRMTLiteralFirstInputZero (electionVallFullStateCycleIndexProducer bound))) ∧
      (∀ bound period,0<period→ElectionAVNetworkWordSame
        (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period)
        (electionRMTNativeArticulationAdamsInput bound period)) ∧
      (∀ bound profile,0<numericCycleProfileWeight profile→numericCycleProfileWeight profile≤bound→profile.multiplicity 1=0→
        electionRationalCycleGet (electionRMTNativeDerangementIndex bound) (unrestrictedCycleProfileWord profile)=
          mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile)) ∧
      (∀ (requests : List ElectionAVSourceFixedMixedRequest) size,
        (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower.rooted=
          (electionRootedCycleCacheQuery (electionAVSourceFixedMixedHistory requests).lower.lower.rooted size).cache ∧
        ∃ value,(electionAVDerangementMemoQuery (electionAVSourceFixedMixedHistory (requests++[.rooted size])).lower.lower
            ((size+1:Nat):Int)).value=some (.ok value) ∧
          ElectionAVDerangementMemoValueModels ((size+1:Nat):Int) value ∧
          electionAVDerangementTermsAssertion (size+1) value=true ∧
          ∀ word,electionRationalCycleGet value.terms word=
            if word.sum=size+1 then electionRationalCycleGet (electionRMTNativeDerangementIndex (size+1)) word else 0) := by
  refine ⟨election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_EQUALS_original_constructed_CYCLE_INDEX_at_pONE_ZERO,
    election_rmt_sparse_ENTIRE_actual_ARTICULATION_ADAMS_IS_literal_p_d_psi_d_R,
    election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order,?_⟩
  intro requests size
  exact ⟨election_AV_fixed_point_lift_ENTIRE_actual_ROOTED_then_DERANGEMENT_schedule_uses_SAME_returned_ROOTED_store requests size,
    election_derangement_full_ENTIRE_actual_single_MEMO_dictionary_AFTER_ALL_histories_IS_EVERY_degree_N_one_PASS_coefficient
      (requests++[.rooted size]) (size+1) (by omega)⟩

end



section
open Classical

/-- Literal original unique-entry-edge domain: for EVERY deleted vertex
and EVERY genuine remaining SCC there is exactly ONE original incoming
ordered EDGE. Both its source and its target are unique. -/
def ElectionOriginalUniqueEntryEdge {V : Type} (E : V→V→Prop) : Prop :=
  Strong E ∧ ∀ root t,t≠root→∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V,(¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd)→other=edge

/-- Every nonempty deleted SCC of an original strong graph actually
receives an edge, including edges from the deleted vertex itself. -/
theorem election_UEE_ENTIRE_original_STRONG_graph_deleted_SCC_has_actual_INCOMING_EDGE
    {V : Type} {E : V→V→Prop} (strong : Strong E) (root t : V) (different : t≠root) :
    ∃ edge : V×V,¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd := by
  have outside:¬DeletedSCC E root t root:=fun member=>member.1 rfl
  obtain ⟨u,v,hu,hv,edge,path⟩:=first_entry (strong root t) outside
    (show DeletedSCC E root t t from ⟨different,sameSCC_refl _ _⟩)
  exact ⟨(u,v),hu,hv,edge⟩

/-- Exact original EDGE uniqueness implies equality of BOTH endpoints.
This retains strictly more data than the old common-target SEM criterion. -/
theorem election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E)
    (root t : V) (different : t≠root) (u v p q : V)
    (outsideU : ¬DeletedSCC E root t u) (insideV : DeletedSCC E root t v)
    (outsideP : ¬DeletedSCC E root t p) (insideQ : DeletedSCC E root t q)
    (first : E u v) (last : E p q) : u=p ∧ v=q := by
  obtain ⟨edge,member,unique⟩:=valid.2 root t different
  have same: (u,v)=(p,q):=(unique (u,v) ⟨outsideU,insideV,first⟩).trans
    (unique (p,q) ⟨outsideP,insideQ,last⟩).symm
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

/-- On original strong graphs, at-most-one incoming ordered edge is
already EXACTLY-one, because existence is derived from original paths. -/
theorem election_UEE_ENTIRE_original_condition_IFF_STRONG_and_BOTH_endpoint_uniqueness
    {V : Type} (E : V→V→Prop) : ElectionOriginalUniqueEntryEdge E ↔
      Strong E ∧ ∀ root t,t≠root→∀ u v p q,
        ¬DeletedSCC E root t u→DeletedSCC E root t v→
        ¬DeletedSCC E root t p→DeletedSCC E root t q→E u v→E p q→u=p ∧ v=q := by
  constructor
  · intro valid
    exact ⟨valid.1,election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid⟩
  · rintro ⟨strong,unique⟩
    refine ⟨strong,?_⟩
    intro root t different
    obtain ⟨edge,member⟩:=election_UEE_ENTIRE_original_STRONG_graph_deleted_SCC_has_actual_INCOMING_EDGE strong root t different
    refine ⟨edge,member,?_⟩
    intro other present
    have same:=unique root t different other.fst other.snd edge.fst edge.snd present.1 present.2.1
      member.1 member.2.1 present.2.2 member.2.2
    exact Prod.ext same.1 same.2

/-- Distinct actual exits of the deleted vertex cannot merge at ANY
remaining descendant. The proof follows whole original paths and SCC
entry edges, without a condensation-tree or cactus premise. -/
theorem election_UEE_ENTIRE_actual_deleted_ROOT_exits_CANNOT_MERGE
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E)
    (root a b t : V) (aDifferent : a≠root) (bDifferent : b≠root)
    (first : E root a) (last : E root b)
    (left : Reach (deleteVertex E root) a t) (right : Reach (deleteVertex E root) b t) : a=b := by
  revert right
  induction left with
  | refl=>
    intro right
    have insideA:DeletedSCC E root a a:=⟨aDifferent,sameSCC_refl _ _⟩
    have rootOutside:¬DeletedSCC E root a root:=fun member=>member.1 rfl
    by_cases insideB:DeletedSCC E root a b
    · exact (election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root a aDifferent
        root a root b rootOutside insideA rootOutside insideB first last).2
    · obtain ⟨u,v,outsideU,insideV,edge,path⟩:=first_entry right insideB insideA
      have same:=election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root a aDifferent
        root a u v rootOutside insideA outsideU insideV first edge.2.2
      exact False.elim (edge.1 same.1.symm)
  | @tail p q path edge ih=>
    intro right
    have insideQ:DeletedSCC E root q q:=⟨edge.2.1,sameSCC_refl _ _⟩
    by_cases insideP:DeletedSCC E root q p
    · exact ih (reach_trans right insideP.2.1)
    · have outsideB:¬DeletedSCC E root q b:=by
        intro insideB
        have rootOutside:¬DeletedSCC E root q root:=fun member=>member.1 rfl
        have same:=election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root q edge.2.1
          p q root b insideP insideQ rootOutside insideB edge.2.2 last
        exact edge.1 same.1
      obtain ⟨u,v,outsideU,insideV,enter,pathB⟩:=first_entry right outsideB insideQ
      have same:=election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root q edge.2.1
        p q u v insideP insideQ outsideU insideV edge.2.2 enter.2.2
      exact ih (same.1.symm ▸ pathB)

/-- Every surviving vertex is reached from an ACTUAL first exit of
root along an original simple path avoiding root thereafter. -/
theorem election_UEE_ENTIRE_original_STRONG_paths_HAVE_actual_first_ROOT_exit
    {V : Type} {E : V→V→Prop} (strong : Strong E) (root t : V) (different : t≠root) :
    ∃ a,a≠root ∧ E root a ∧ Reach (deleteVertex E root) a t := by
  obtain ⟨xs,path⟩:=reach_has_path (strong root t)
  cases path with
  | nil=>exact False.elim (different rfl)
  | @cons _ a t tail edge post fresh=>
    have aDifferent:a≠root:=fun same=>fresh (same ▸ path_start_mem post)
    exact ⟨a,aDifferent,edge,walk_to_reach (walk_avoiding_vertex (path_to_walk post) fresh)⟩

/-- Every weak component after root deletion has ONE actual first
exit. Thus an original weak path cannot connect different root exits. -/
theorem election_UEE_ENTIRE_actual_deleted_WEAK_PATH_preserves_original_first_ROOT_exit
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E)
    (root a u v : V) (aDifferent : a≠root) (first : E root a)
    (left : Reach (deleteVertex E root) a u) (uDifferent : u≠root)
    (weak : Reach (deleteVertex (UndirectedSupport E) root) u v) :
    Reach (deleteVertex E root) a v := by
  induction weak with
  | refl=>exact left
  | @tail p q path edge ih=>
    rcases edge.2.2.2 with forward|backward
    · exact .tail ih ⟨edge.1,edge.2.1,forward⟩
    · obtain ⟨b,bDifferent,last,toQ⟩:=election_UEE_ENTIRE_original_STRONG_paths_HAVE_actual_first_ROOT_exit valid.1 root q edge.2.1
      have same:=election_UEE_ENTIRE_actual_deleted_ROOT_exits_CANNOT_MERGE valid root a b p aDifferent bDifferent
        first last ih (.tail toQ ⟨edge.2.1,edge.1,backward⟩)
      exact same.symm ▸ toQ

/-- An ACTUAL deletion-connected original UEE graph has one outgoing
edge at the deleted vertex, including its source and target constraints. -/
theorem election_UEE_ENTIRE_original_connected_DELETION_FORCES_unique_ROOT_successor
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E) (loopless : Loopless E)
    (root a b : V) (first : E root a) (last : E root b)
    (connected : Reach (deleteVertex (UndirectedSupport E) root) a b) : a=b := by
  have aDifferent:a≠root:=fun same=>loopless root (same ▸ first)
  have bDifferent:b≠root:=fun same=>loopless root (same ▸ last)
  have reached:=election_UEE_ENTIRE_actual_deleted_WEAK_PATH_preserves_original_first_ROOT_exit valid root a a b aDifferent
    first Reach.refl aDifferent connected
  exact election_UEE_ENTIRE_actual_deleted_ROOT_exits_CANNOT_MERGE valid root a b b aDifferent bDifferent
    first last reached Reach.refl

/-- An original vertex-biconnected UEE graph has at most one successor
at EVERY vertex. This is derived on the original whole graph domain. -/
theorem election_UEE_ENTIRE_original_ROBUST_support_FORCES_ALL_successors_unique
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E) (loopless : Loopless E)
    (robust : RobustSupport E (fun _=>True)) : ∀ root a b,E root a→E root b→a=b := by
  intro root a b first last
  have aDifferent:a≠root:=fun same=>loopless root (same ▸ first)
  have bDifferent:b≠root:=fun same=>loopless root (same ▸ last)
  have connected:Reach (deleteVertex (UndirectedSupport E) root) a b:=by
    have weak:=(robust.2.2 root True.intro) ⟨a,True.intro,aDifferent⟩ ⟨b,True.intro,bDifferent⟩
    exact reach_map Subtype.val (fun x y edge=>⟨x.property.2,y.property.2,edge⟩) weak
  exact election_UEE_ENTIRE_original_connected_DELETION_FORCES_unique_ROOT_successor valid loopless root a b first last connected

/-- Every genuine deleted original path between block vertices is
confined to the SAME maximal support block. This preserves the actual
deleted vertex and all internal directed arcs. -/
theorem election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_REACH_IFF_original_deleted_REACH
    {V : Type} {E : V→V→Prop} {B : V→Prop} (block : SupportBlock E B)
    (root a b : {v : V//B v}) :
    Reach (deleteVertex (inducedRelation E B) root) a b ↔ Reach (deleteVertex E root.val) a.val b.val := by
  constructor
  · exact reach_map Subtype.val (fun u v edge=>
      ⟨fun same=>edge.1 (Subtype.ext same),fun same=>edge.2.1 (Subtype.ext same),edge.2.2⟩)
  · intro reached
    obtain ⟨xs,path⟩:=reach_has_path reached
    have original:=path_mono (fun _ _ edge=>edge.2.2) path
    have confined:=directed_block_path_confined block a.property b.property original
    have insidePath:=walk_inside_of_vertices (path_to_walk path) confined
    have lifted:=reach_subtype_lift a.property b.property (walk_to_reach insidePath)
    exact reach_mono (fun u v edge=>
      ⟨fun same=>edge.1 (congrArg Subtype.val same),fun same=>edge.2.1 (congrArg Subtype.val same),edge.2.2⟩) lifted

/-- Deleted SCC membership on an actual support block is EXACTLY
original membership restricted to that block, in BOTH directions. -/
theorem election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC
    {V : Type} {E : V→V→Prop} {B : V→Prop} (block : SupportBlock E B)
    (root t v : {v : V//B v}) :
    DeletedSCC (inducedRelation E B) root t v ↔ DeletedSCC E root.val t.val v.val := by
  constructor
  · intro member
    exact ⟨fun same=>member.1 (Subtype.ext same),
      (election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_REACH_IFF_original_deleted_REACH block root t v).mp member.2.1,
      (election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_REACH_IFF_original_deleted_REACH block root v t).mp member.2.2⟩
  · intro member
    exact ⟨fun same=>member.1 (congrArg Subtype.val same),
      (election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_REACH_IFF_original_deleted_REACH block root t v).mpr member.2.1,
      (election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_REACH_IFF_original_deleted_REACH block root v t).mpr member.2.2⟩

/-- The EXACT original UEE condition is inherited by EVERY actual
support block. No cactus, cycle, decomposition or local grammar is assumed. -/
theorem election_UEE_ENTIRE_original_condition_DERIVES_same_condition_on_EVERY_actual_SUPPORT_BLOCK
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E)
    {B : V→Prop} (block : SupportBlock E B) : ElectionOriginalUniqueEntryEdge (inducedRelation E B) := by
  apply (election_UEE_ENTIRE_original_condition_IFF_STRONG_and_BOTH_endpoint_uniqueness _).mpr
  refine ⟨support_block_directed_strong valid.1 block,?_⟩
  intro root t different u v p q outsideU insideV outsideP insideQ first last
  have differentOriginal:t.val≠root.val:=fun same=>different (Subtype.ext same)
  have outsideUOriginal:¬DeletedSCC E root.val t.val u.val:=fun member=>outsideU
    ((election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC block root t u).mpr member)
  have outsidePOriginal:¬DeletedSCC E root.val t.val p.val:=fun member=>outsideP
    ((election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC block root t p).mpr member)
  have same:=election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root.val t.val differentOriginal
    u.val v.val p.val q.val outsideUOriginal
    ((election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC block root t v).mp insideV)
    outsidePOriginal ((election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC block root t q).mp insideQ)
    first last
  exact ⟨Subtype.ext same.1,Subtype.ext same.2⟩

/-- EVERY actual original support block has unique successors, derived
from the exact deletion-SCC edge property and its true robust support. -/
theorem election_UEE_ENTIRE_original_EVERY_actual_SUPPORT_BLOCK_HAS_unique_successors
    {V : Type} {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E) (loopless : Loopless E)
    {B : V→Prop} (block : SupportBlock E B) :
    ∀ root a b : {v : V//B v},inducedRelation E B root a→inducedRelation E B root b→a=b := by
  have localValid:=election_UEE_ENTIRE_original_condition_DERIVES_same_condition_on_EVERY_actual_SUPPORT_BLOCK valid block
  have localLoopless:Loopless (inducedRelation E B):=fun v=>loopless v.val
  have robust:=support_block_robust valid.1 block
  intro root a b first last
  have aDifferent:a.val≠root.val:=fun same=>loopless root.val (by simpa only [same] using (show E root.val a.val from first))
  have bDifferent:b.val≠root.val:=fun same=>loopless root.val (by simpa only [same] using (show E root.val b.val from last))
  have weak:=(robust.2.2 root.val root.property)
    ⟨a.val,a.property,aDifferent⟩ ⟨b.val,b.property,bDifferent⟩
  have localWeak:Reach (deleteVertex (UndirectedSupport (inducedRelation E B)) root) a b:=by
    exact reach_map (fun v : {v : V//B v ∧ v≠root.val}=>(⟨v.val,v.property.1⟩ : {v : V//B v}))
      (fun u v edge=>by
        change UndirectedSupport E u.val v.val at edge
        refine ⟨?_,?_,?_,edge.2⟩
        · intro same
          exact u.property.2 (congrArg (fun w : {v : V//B v}=>w.val) same)
        · intro same
          exact v.property.2 (congrArg (fun w : {v : V//B v}=>w.val) same)
        · intro same
          exact edge.1 (congrArg (fun w : {v : V//B v}=>w.val) same)) weak
  exact election_UEE_ENTIRE_original_connected_DELETION_FORCES_unique_ROOT_successor localValid localLoopless
    root a b first last localWeak

/-- Strong loopless finite functional graphs are literal directed
cycles. The actual cyclic order recovers EVERY original arc, with all
physical labels and its chosen root retained. -/
theorem election_UEE_ENTIRE_original_STRONG_unique_successor_graph_HAS_literal_complete_CYCLIC_ORDER
    {V : Type} (vertices : FiniteListing V) (size : 2≤vertices.elements.length)
    {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E)
    (functional : ∀ a b c,E a b→E a c→b=c) (root : V) :
    ∃ order : RootedCycleOrder vertices root,∀ a b,E a b↔cycleOrderRelation vertices root order b a := by
  let graph : SelectedStrongGraph V (fun _=>True):=⟨(fun a b=>E b a),
    loopless,strong_reverse.mp strong,fun v _=>by
      obtain ⟨next,edge⟩:=finite_strong_outgoing vertices size strong v
      exact ⟨next,edge,fun same=>loopless v (same ▸ edge),fun other incoming=>Or.inl (functional v other next incoming edge)⟩⟩
  let headed : SelectedHeaderGraph V (fun _=>True):=⟨graph,⟨root,
    full_predecessor_every_header vertices graph.property.1 graph.property.2.1 (graphPredecessors graph) root⟩⟩
  let order:=selectedGraphCycleOrder vertices size root headed
  have recovered:=graph_cycle_order_graph vertices size root headed
  have same:=congrArg (fun graph : SelectedHeaderGraph V (fun _=>True)=>graph.val.val) recovered
  refine ⟨order,?_⟩
  intro a b
  have point:=congrFun (congrFun same b) a
  change cycleOrderRelation vertices root order b a=E a b at point
  exact ⟨fun edge=>point.symm ▸ edge,fun edge=>point ▸ edge⟩

/-- LOAD-BEARING original UEE-to-cactus bridge: EVERY ACTUAL maximal
proper support block is exactly ONE directed cycle, on its OWN original
physical vertex stock. Extraction retains EVERY arc and admits no extra
edge. No cycle/block grammar or desired count is a hypothesis. -/
theorem election_UEE_ENTIRE_original_GRAPH_EVERY_actual_proper_SUPPORT_BLOCK_IS_literal_directed_CYCLE
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop}
    (valid : ElectionOriginalUniqueEntryEdge E) (loopless : Loopless E)
    (block : ElectionActualProperSupportBlock E) (root : {v : V//block.val v}) :
    ∃ order : RootedCycleOrder (subtypeListing vertices block.val) root,
      ∀ a b : {v : V//block.val v},E a.val b.val↔
        cycleOrderRelation (subtypeListing vertices block.val) root order b a := by
  have size:2≤(subtypeListing vertices block.val).elements.length:=by
    apply (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count _).mp
    obtain ⟨a,b,inA,inB,different⟩:=block.property.2
    exact ⟨⟨a,inA⟩,⟨b,inB⟩,fun same=>different (congrArg Subtype.val same)⟩
  exact election_UEE_ENTIRE_original_STRONG_unique_successor_graph_HAS_literal_complete_CYCLIC_ORDER
    (subtypeListing vertices block.val) size (support_block_directed_strong valid.1 block.property.1)
    (fun v=>loopless v.val) (election_UEE_ENTIRE_original_EVERY_actual_SUPPORT_BLOCK_HAS_unique_successors valid loopless block.property.1) root

/-- Every actual simple cycle of a strong functional original graph
covers the ENTIRE original population, by literal outgoing-edge closure. -/
theorem election_UEE_ENTIRE_STRONG_functional_GRAPH_EVERY_simple_CYCLE_covers_ALL_vertices
    {V : Type} {E : V→V→Prop} (strong : Strong E)
    (functional : ∀ a b c,E a b→E a c→b=c) {a : V} {xs : List V} (cycle : SimpleCycle E a xs) :
    ∀ v,v∈xs := by
  have start:=walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  have closed:∀ v,Reach E a v→v∈xs:=by
    intro v path
    induction path with
    | refl=>exact start
    | @tail p q path edge ih=>
      obtain ⟨next,present,outgoing⟩:=closed_walk_outgoing_edge cycle.walk cycle.nonempty ih
      exact (functional p q next edge outgoing).symm ▸ present
  intro v
  exact closed v (strong a v)

/-- Deleting ANY original vertex from a strong functional graph
eliminates EVERY directed cycle; no finite-order test is involved. -/
theorem election_UEE_ENTIRE_STRONG_functional_GRAPH_EVERY_vertex_DELETION_is_ACYCLIC
    {V : Type} {E : V→V→Prop} (strong : Strong E)
    (functional : ∀ a b c,E a b→E a c→b=c) (root : V) : Acyclic (deleteVertex E root) := by
  apply acyclic_iff_no_simple_cycles.mpr
  intro a xs cycle
  have original:SimpleCycle E a xs:=⟨walk_mono (fun _ _ edge=>edge.2.2) cycle.walk,cycle.nonempty,cycle.nodup⟩
  have present:=election_UEE_ENTIRE_STRONG_functional_GRAPH_EVERY_simple_CYCLE_covers_ALL_vertices strong functional original root
  obtain ⟨next,member,edge⟩:=closed_walk_outgoing_edge cycle.walk cycle.nonempty present
  exact edge.1 rfl

/-- The finite original directed cycle also has unique predecessors;
all original private labels remain the SAME physical stock. -/
theorem election_UEE_ENTIRE_finite_STRONG_functional_GRAPH_ALL_predecessors_unique
    {V : Type} (vertices : FiniteListing V) (size : 2≤vertices.elements.length)
    {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E)
    (functional : ∀ a b c,E a b→E a c→b=c) : ∀ a b target,E a target→E b target→a=b := by
  intro a b target first last
  obtain ⟨order,arcs⟩:=election_UEE_ENTIRE_original_STRONG_unique_successor_graph_HAS_literal_complete_CYCLIC_ORDER
    vertices size strong loopless functional target
  exact word_relation_outgoing_unique (order.property.symm.nodup vertices.nodup)
    ((arcs a target).mp first) ((arcs b target).mp last)

/-- Two actual maximal support blocks sharing TWO different physical
vertices are the SAME block. This is derived from maximal inseparability. -/
theorem election_UEE_ENTIRE_TWO_actual_SUPPORT_BLOCKS_sharing_TWO_vertices_ARE_EQUAL
    {V : Type} {E : V→V→Prop} {B D : V→Prop} (first : SupportBlock E B) (last : SupportBlock E D)
    (h v : V) (hB : B h) (hD : D h) (vB : B v) (vD : D v) (different : v≠h) : B=D := by
  have included:∀w,D w→B w:=by
    intro w member
    apply first.2.2 w
    intro b inB x xw xb
    by_cases atH:x=h
    · have xv:x≠v:=fun same=>different (same.symm.trans atH)
      exact reach_trans (last.2.1 w v member vD x xw xv) (first.2.1 v b vB inB x xv xb)
    · exact reach_trans (last.2.1 w h member hD x xw atH) (first.2.1 h b hB inB x atH xb)
  exact (election_block_cut_ENTIRE_actual_block_inclusion_IS_equality first last included).symm

/-- Actual blocks sharing h cannot be joined away from h unless they
are identical. The proof retains the whole original undirected path. -/
theorem election_UEE_ENTIRE_actual_SUPPORT_BLOCKS_joined_away_from_shared_ROOT_ARE_EQUAL
    {V : Type} {E : V→V→Prop} {B D : V→Prop} (first : SupportBlock E B) (last : SupportBlock E D)
    (h v q : V) (hB : B h) (hD : D h) (vB : B v) (qD : D q) (vDifferent : v≠h) (qDifferent : q≠h)
    (weak : Reach (deleteVertex (UndirectedSupport E) h) v q) : B=D := by
  have inD:D v:=by
    apply last.2.2 v
    intro d inD x xv xd
    by_cases atH:x=h
    · subst x
      exact reach_trans weak (last.2.1 q d qD inD h (Ne.symm qDifferent) xd)
    · exact reach_trans (first.2.1 v h vB hB x xv atH) (last.2.1 h d hD inD x atH xd)
  exact election_UEE_ENTIRE_TWO_actual_SUPPORT_BLOCKS_sharing_TWO_vertices_ARE_EQUAL
    first last h v hB hD vB inD vDifferent

/-- EVERY original edge entering a deleted SCC lies on an actual simple
cycle through the deleted vertex, and hence in an ACTUAL proper support
block containing that vertex and BOTH edge endpoints. -/
theorem election_UEE_ENTIRE_original_INCOMING_EDGE_HAS_actual_proper_BLOCK_through_deleted_ROOT
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E)
    (root t u v : V) (outside : ¬DeletedSCC E root t u) (member : DeletedSCC E root t v) (edge : E u v) :
    ∃ block : ElectionActualProperSupportBlock E,block.val root ∧ block.val u ∧ block.val v := by
  obtain ⟨xs,path⟩:=reach_has_path (strong v u)
  let cycle:SimpleCycle E v (xs++[u]):=⟨walk_append (path_to_walk path) (.cons edge .nil),by simp,path_vertices_nodup path⟩
  have inV:v∈xs++[u]:=walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  have inU:u∈xs++[u]:=List.mem_append_right _ (List.mem_singleton_self u)
  have inRoot:root∈xs++[u]:=by
    apply Classical.byContradiction
    intro missing
    have deleted:=cycle_delete_vertex cycle missing
    have toU:Reach (deleteVertex E root) v u:=reach_mono (fun _ _ arc=>arc.2.2)
      (cycle_vertices_strong deleted v u inV inU)
    have toV:Reach (deleteVertex E root) u v:=reach_mono (fun _ _ arc=>arc.2.2)
      (cycle_vertices_strong deleted u v inU inV)
    exact outside ⟨fun same=>missing (same ▸ inU),reach_trans member.2.1 toU,reach_trans toV member.2.2⟩
  obtain ⟨B,block,covered⟩:=support_block_containing_cycle vertices.elements vertices.complete cycle
  exact ⟨⟨B,block,u,v,covered u inU,covered v inV,fun same=>loopless v (same ▸ edge)⟩,
    covered root inRoot,covered u inU,covered v inV⟩

/-- REVERSE whole-graph bridge: if every ACTUAL proper support block
is a directed cycle (functional and strong), every original deleted SCC
has exactly ONE incoming ordered edge. Both endpoints are recovered;
no canonical cactus grammar or source-count premise is assumed. -/
theorem election_UEE_ENTIRE_original_GRAPH_actual_CYCLE_BLOCKS_DERIVE_EXACT_original_UEE_condition
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E)
    (cycles : ∀ block : ElectionActualProperSupportBlock E,
      ∀ a b c : {v : V//block.val v},E a.val b.val→E a.val c.val→b=c) : ElectionOriginalUniqueEntryEdge E := by
  apply (election_UEE_ENTIRE_original_condition_IFF_STRONG_and_BOTH_endpoint_uniqueness E).mpr
  refine ⟨strong,?_⟩
  intro root t different u v p q outsideU insideV outsideP insideQ first last
  obtain ⟨B,rootB,uB,vB⟩:=election_UEE_ENTIRE_original_INCOMING_EDGE_HAS_actual_proper_BLOCK_through_deleted_ROOT
    vertices strong loopless root t u v outsideU insideV first
  obtain ⟨D,rootD,pD,qD⟩:=election_UEE_ENTIRE_original_INCOMING_EDGE_HAS_actual_proper_BLOCK_through_deleted_ROOT
    vertices strong loopless root t p q outsideP insideQ last
  have directed:Reach (deleteVertex E root) v q:=reach_trans insideV.2.2 insideQ.2.1
  have weak:Reach (deleteVertex (UndirectedSupport E) root) v q:=
    reach_mono (fun _ _ edge=>support_deleted_edge edge) (directed_reach_support directed)
  have sameBlock:=election_UEE_ENTIRE_actual_SUPPORT_BLOCKS_joined_away_from_shared_ROOT_ARE_EQUAL
    B.property.1 D.property.1 root v q rootB rootD vB qD insideV.1 insideQ.1 weak
  have pB:B.val p:=sameBlock ▸ pD
  have qB:B.val q:=sameBlock ▸ qD
  let localRoot:{w : V//B.val w}:=⟨root,rootB⟩
  let localV:{w : V//B.val w}:=⟨v,vB⟩
  let localQ:{w : V//B.val w}:=⟨q,qB⟩
  have localStrong:=support_block_directed_strong strong B.property.1
  have localAcyclic:=election_UEE_ENTIRE_STRONG_functional_GRAPH_EVERY_vertex_DELETION_is_ACYCLIC
    localStrong (cycles B) localRoot
  have originalSCC:DeletedSCC E root v q:=⟨insideQ.1,reach_trans insideV.2.2 insideQ.2.1,
    reach_trans insideQ.2.2 insideV.2.1⟩
  have localSCC:DeletedSCC (inducedRelation E B.val) localRoot localV localQ:=
    (election_UEE_ENTIRE_actual_SUPPORT_BLOCK_deleted_SCC_IFF_original_deleted_SCC B.property.1 localRoot localV localQ).mpr originalSCC
  have targets:v=q:=congrArg Subtype.val (acyclic_same_scc_eq localAcyclic localSCC.2)
  have size:2≤(subtypeListing vertices B.val).elements.length:=by
    apply (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count _).mp
    refine ⟨⟨u,uB⟩,⟨v,vB⟩,?_⟩
    intro same
    have eq:u=v:=congrArg Subtype.val same
    exact loopless v (by simpa only [eq] using first)
  have incoming:=election_UEE_ENTIRE_finite_STRONG_functional_GRAPH_ALL_predecessors_unique
    (subtypeListing vertices B.val) size localStrong (fun w=>loopless w.val) (cycles B)
  have lastV:E p v:=(congrArg (fun target=>E p target) targets).mpr last
  have sources:(⟨u,uB⟩ : {w : V//B.val w})=⟨p,pB⟩:=incoming ⟨u,uB⟩ ⟨p,pB⟩ localV first lastV
  exact ⟨congrArg Subtype.val sources,targets⟩

/-- ENTIRE original directed-cactus characterization, with BOTH
mathematical directions proved on the SAME original graph domain.
Every actual maximal proper support block has a literal cyclic order
recovering EVERY directed arc; no target decomposition is a premise. -/
theorem election_UEE_ENTIRE_ORIGINAL_unique_ENTRY_EDGE_IFF_ALL_actual_SUPPORT_BLOCKS_are_literal_directed_CYCLES
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E) :
    ElectionOriginalUniqueEntryEdge E ↔
      ∀ block : ElectionActualProperSupportBlock E,∀ root : {v : V//block.val v},
        ∃ order : RootedCycleOrder (subtypeListing vertices block.val) root,
          ∀ a b : {v : V//block.val v},E a.val b.val↔
            cycleOrderRelation (subtypeListing vertices block.val) root order b a := by
  constructor
  · intro valid block root
    exact election_UEE_ENTIRE_original_GRAPH_EVERY_actual_proper_SUPPORT_BLOCK_IS_literal_directed_CYCLE vertices valid loopless block root
  · intro cycles
    apply election_UEE_ENTIRE_original_GRAPH_actual_CYCLE_BLOCKS_DERIVE_EXACT_original_UEE_condition vertices strong loopless
    intro block a b c first last
    have size:2≤(subtypeListing vertices block.val).elements.length:=by
      apply (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count _).mp
      obtain ⟨u,v,inU,inV,different⟩:=block.property.2
      exact ⟨⟨u,inU⟩,⟨v,inV⟩,fun same=>different (congrArg Subtype.val same)⟩
    obtain ⟨order,arcs⟩:=cycles block a
    obtain ⟨predecessor,unique⟩:=cycle_order_relation_predecessor (subtypeListing vertices block.val) size a order a
    have firstIn:=unique.2.2 b ((arcs a b).mp first)
    have lastIn:=unique.2.2 c ((arcs a c).mp last)
    have bSame:b=predecessor:=firstIn.resolve_right (fun same=>loopless a.val
      (by simpa only [same] using (show E a.val b.val from first)))
    have cSame:c=predecessor:=lastIn.resolve_right (fun same=>loopless a.val
      (by simpa only [same] using (show E a.val c.val from last)))
    exact bSame.trans cSame.symm

/-- Every genuine finite directed cycle satisfies the EXACT original
unique-entry-edge condition, with existence and BOTH endpoint uniqueness
derived. This supplies soundness of the actual cycle constructors. -/
theorem election_UEE_ENTIRE_original_finite_directed_CYCLE_satisfies_EXACT_UEE_condition
    {V : Type} (vertices : FiniteListing V) (size : 2≤vertices.elements.length)
    {E : V→V→Prop} (strong : Strong E) (loopless : Loopless E)
    (functional : ∀ a b c,E a b→E a c→b=c) : ElectionOriginalUniqueEntryEdge E := by
  apply (election_UEE_ENTIRE_original_condition_IFF_STRONG_and_BOTH_endpoint_uniqueness E).mpr
  refine ⟨strong,?_⟩
  intro root t different u v p q outsideU insideV outsideP insideQ first last
  have acyclic:=election_UEE_ENTIRE_STRONG_functional_GRAPH_EVERY_vertex_DELETION_is_ACYCLIC strong functional root
  have same:v=q:=acyclic_same_scc_eq acyclic (sameSCC_trans (sameSCC_symm insideV.2) insideQ.2)
  have lastV:E p v:=(congrArg (fun target=>E p target) same).mpr last
  exact ⟨election_UEE_ENTIRE_finite_STRONG_functional_GRAPH_ALL_predecessors_unique vertices size strong loopless functional u p v first lastV,same⟩

/-- The original UEE family is a subset of the original everywhere-valid
strong family. Only the PROVED exact-edge condition supplies SEM. -/
theorem election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (valid : ElectionOriginalUniqueEntryEdge E) :
    ∀ root,T1T2Collapse E root := by
  have sem:SingleEntryAfterDeletion E:=by
    intro root t different u v p q outsideU insideV outsideP insideQ first last
    exact (election_UEE_ENTIRE_original_condition_FORCES_BOTH_incoming_edge_endpoints valid root t different
      u v p q outsideU insideV outsideP insideQ first last).2
  have hu:∀ root,HUreducible E root:=(all_root_hu_iff_sem vertices.elements vertices.complete valid.1).mpr sem
  intro root
  exact (finite_collapse_iff_hu vertices.elements vertices.complete (valid.1 root)).mpr (hu root)

/-- The original loopless singleton belongs to UEE. Its deleted graph
has NO remaining SCC, and receives no fabricated cycle/block choice. -/
theorem election_UEE_ENTIRE_original_loopless_SINGLETON_is_ACCEPTED :
    ElectionOriginalUniqueEntryEdge (fun (_ _ : Unit)=>False) := by
  refine ⟨?_,?_⟩
  · intro a b
    cases a
    cases b
    exact Reach.refl
  · intro root t different
    cases root
    cases t
    exact False.elim (different rfl)

end



section
open Classical

/-- A genuine support block in a strong graph embeds into an original
support clique under ANY injective physical arc map. No induced-path,
cactus or target-decomposition property is premised. -/
theorem election_UEE_ENTIRE_strong_injective_ARC_MAP_sends_actual_BLOCK_to_original_SUPPORT_CLIQUE
    {V W : Type} {E : V→V→Prop} {F : W→W→Prop} (strong : Strong E)
    (embed : V→W) (injective : ∀ a b,embed a=embed b→a=b)
    (arcs : ∀ a b,E a b→F (embed a) (embed b))
    {B : V→Prop} (block : SupportBlock E B) :
    SupportClique F (fun w=>∃ v,B v ∧ embed v=w) := by
  rintro _ _ ⟨a,inA,rfl⟩ ⟨b,inB,rfl⟩ x notA notB
  by_cases image:∃ r,embed r=x
  · obtain ⟨r,atRoot⟩:=image
    have rNotA:r≠a:=fun same=>notA (atRoot.symm.trans (congrArg embed same))
    have rNotB:r≠b:=fun same=>notB (atRoot.symm.trans (congrArg embed same))
    have path:=block.2.1 a b inA inB r rNotA rNotB
    exact reach_map embed (fun u v edge=>
      ⟨fun same=>edge.1 (injective u r (same.trans atRoot.symm)),
        fun same=>edge.2.1 (injective v r (same.trans atRoot.symm)),
        fun same=>edge.2.2.1 (injective u v same),edge.2.2.2.elim
          (fun forward=>Or.inl (arcs u v forward)) (fun backward=>Or.inr (arcs v u backward))⟩) path
  · have avoids:∀v,embed v≠x:=fun v same=>image ⟨v,same⟩
    have path:=directed_reach_support (strong a b)
    exact reach_map embed (fun u v edge=>⟨avoids u,avoids v,
      fun same=>edge.1 (injective u v same),edge.2.elim
        (fun forward=>Or.inl (arcs u v forward)) (fun backward=>Or.inr (arcs v u backward))⟩) path

/-- The EXACT original UEE condition is inherited by EVERY strong
injective original subgraph. Vertex labels and every supplied arc are
retained; no accepted-factor, cycle or grammar premise is assumed. -/
theorem election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
    {V W : Type} (vertices : FiniteListing V) (parentVertices : FiniteListing W)
    {E : V→V→Prop} {F : W→W→Prop} (parentValid : ElectionOriginalUniqueEntryEdge F) (parentLoopless : Loopless F)
    (strong : Strong E) (embed : V→W) (injective : ∀ a b,embed a=embed b→a=b)
    (arcs : ∀ a b,E a b→F (embed a) (embed b)) : ElectionOriginalUniqueEntryEdge E := by
  have loopless:Loopless E:=fun v edge=>parentLoopless (embed v) (arcs v v edge)
  apply election_UEE_ENTIRE_original_GRAPH_actual_CYCLE_BLOCKS_DERIVE_EXACT_original_UEE_condition vertices strong loopless
  intro block a b c first last
  have clique:=election_UEE_ENTIRE_strong_injective_ARC_MAP_sends_actual_BLOCK_to_original_SUPPORT_CLIQUE
    strong embed injective arcs block.property.1
  obtain ⟨x,y,inX,inY,different⟩:=block.property.2
  obtain ⟨D,parentBlock,included⟩:=support_block_containing_clique parentVertices.elements parentVertices.complete
    ⟨embed x,x,inX,rfl⟩ clique
  have aD:D (embed a.val):=included _ ⟨a.val,a.property,rfl⟩
  have bD:D (embed b.val):=included _ ⟨b.val,b.property,rfl⟩
  have cD:D (embed c.val):=included _ ⟨c.val,c.property,rfl⟩
  have same:(⟨embed b.val,bD⟩ : {v : W//D v})=⟨embed c.val,cD⟩:=
    election_UEE_ENTIRE_original_EVERY_actual_SUPPORT_BLOCK_HAS_unique_successors parentValid parentLoopless parentBlock
      ⟨embed a.val,aD⟩ ⟨embed b.val,bD⟩ ⟨embed c.val,cD⟩ (arcs a.val b.val first) (arcs a.val c.val last)
  exact Subtype.ext (injective b.val c.val (congrArg Subtype.val same))

/-- Exact UEE block locality on the ORIGINAL graph: local conditions
are tested on ACTUAL support blocks, with no block-tree certificate or
desired grammar supplied. Both mathematical directions are proved. -/
theorem election_UEE_ENTIRE_original_GRAPH_condition_IFF_same_condition_on_ALL_actual_BLOCKS
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (loopless : Loopless E) :
    ElectionOriginalUniqueEntryEdge E ↔ Strong E ∧
      ∀ block : ElectionActualProperSupportBlock E,ElectionOriginalUniqueEntryEdge (inducedRelation E block.val) := by
  constructor
  · intro valid
    exact ⟨valid.1,fun block=>election_UEE_ENTIRE_original_condition_DERIVES_same_condition_on_EVERY_actual_SUPPORT_BLOCK valid block.property.1⟩
  · rintro ⟨strong,allBlocks⟩
    apply election_UEE_ENTIRE_original_GRAPH_actual_CYCLE_BLOCKS_DERIVE_EXACT_original_UEE_condition vertices strong loopless
    intro block root a b first last
    have localValid:=allBlocks block
    have localLoopless:Loopless (inducedRelation E block.val):=fun v=>loopless v.val
    have robust:=support_block_robust strong block.property.1
    have aDifferent:a.val≠root.val:=fun same=>loopless root.val
      (by simpa only [same] using (show E root.val a.val from first))
    have bDifferent:b.val≠root.val:=fun same=>loopless root.val
      (by simpa only [same] using (show E root.val b.val from last))
    have weak:=(robust.2.2 root.val root.property)
      ⟨a.val,a.property,aDifferent⟩ ⟨b.val,b.property,bDifferent⟩
    have localWeak:Reach (deleteVertex (UndirectedSupport (inducedRelation E block.val)) root) a b:=by
      exact reach_map (fun v : {v : V//block.val v ∧ v≠root.val}=>(⟨v.val,v.property.1⟩ : {v : V//block.val v}))
        (fun u v edge=>by
          change UndirectedSupport E u.val v.val at edge
          refine ⟨?_,?_,?_,edge.2⟩
          · intro same
            exact u.property.2 (congrArg (fun w : {v : V//block.val v}=>w.val) same)
          · intro same
            exact v.property.2 (congrArg (fun w : {v : V//block.val v}=>w.val) same)
          · intro same
            exact edge.1 (congrArg (fun w : {v : V//block.val v}=>w.val) same)) weak
    exact election_UEE_ENTIRE_original_connected_DELETION_FORCES_unique_ROOT_successor localValid localLoopless
      root a b first last localWeak

/-- The existing independent root-partition constructor has EXACTLY
the original UEE domain iff EVERY supplied original branch is UEE.
This is a graph theorem, not an assumed SET grammar or count equality. -/
theorem election_UEE_ENTIRE_independent_root_PARTITION_graph_IS_original_UEE_IFF_ALL_branch_GRAPHS_are_UEE
    {U : Type} (vertices : FiniteListing U) (data : ElectionAVRootPartitionAssembly U) :
    ElectionOriginalUniqueEntryEdge (electionAVRootPartitionGraph data) ↔
      ∀ C : Quotient data.fst,ElectionOriginalUniqueEntryEdge (data.snd C).val := by
  let whole:=sumListing unitListing vertices
  have strong:=election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_STRONG data
  have loopless:=election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_LOOPLESS data
  constructor
  · intro valid C
    exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
      (subtypeListing whole (electionAVRootPartitionCell data.fst C)) whole valid loopless
      (data.snd C).property.2.1 Subtype.val (fun a b same=>Subtype.ext same)
      (fun a b edge=>⟨C,a.property,b.property,edge⟩)
  · intro allBranches
    apply (election_UEE_ENTIRE_original_GRAPH_condition_IFF_same_condition_on_ALL_actual_BLOCKS whole loopless).mpr
    refine ⟨strong,?_⟩
    intro block
    rcases election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_ALL_actual_blocks_localize data block.property.1 with
      single|⟨C,included⟩
    · obtain ⟨a,b,inA,inB,different⟩:=block.property.2
      exact False.elim (different ((single a inA).trans (single b inB).symm))
    · let embed : {v : Sum Unit U//block.val v}→{v : Sum Unit U//electionAVRootPartitionCell data.fst C v}:=
        fun v=>⟨v.val,included v.val v.property⟩
      exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
        (subtypeListing whole block.val) (subtypeListing whole (electionAVRootPartitionCell data.fst C))
        (allBranches C) (data.snd C).property.1 (support_block_directed_strong strong block.property.1)
        embed (fun a b same=>by
          apply Subtype.ext
          exact congrArg (fun w : {v : Sum Unit U//electionAVRootPartitionCell data.fst C v}=>w.val) same)
        (fun a b edge=>(election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction data C (embed a) (embed b)).mp edge)

/-- Direct ORIGINAL rooted UEE graph stock, without an extra validity
or decomposition premise. The real root is retained as the Unit summand. -/
abbrev ElectionUEEOriginalRootedGraph (U : Type) :=
  {E : Sum Unit U→Sum Unit U→Prop//Loopless E ∧ ElectionOriginalUniqueEntryEdge E}

/-- Direct original root-deleted-connected UEE branch, including its
actual nonempty private population. No selected block/source is stored. -/
abbrev ElectionUEEOriginalRootBranchGraph (V : Type) (root : V) :=
  {E : V→V→Prop//Loopless E ∧ ElectionOriginalUniqueEntryEdge E ∧
    ElectionAVRootDeletedSupportConnected E root ∧ ∃ v,v≠root}

/-- The old ambient everywhere-valid stock imposes no new hypothesis:
that field is DERIVED from the original UEE graph, in both directions. -/
noncomputable def electionUEEOriginalRootedAmbientLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEEOriginalRootedGraph U)
      {graph : ElectionAVOriginalRootedGraph U//ElectionOriginalUniqueEntryEdge graph.val} where
  forward graph:=⟨⟨graph.val,graph.property.1,graph.property.2.1,
    election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS (sumListing unitListing vertices) graph.property.2⟩,graph.property.2⟩
  backward graph:=⟨graph.val.val,graph.val.property.1,graph.property⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext (Subtype.ext rfl)

/-- The same redundancy removal for an original branch preserves its
root, ALL physical vertices, every arc and nonempty private condition. -/
noncomputable def electionUEEOriginalRootBranchAmbientLabels {V : Type} (vertices : FiniteListing V) (root : V) :
    LabelIso (ElectionUEEOriginalRootBranchGraph V root)
      {graph : ElectionAVOriginalRootBranchGraph V root//ElectionOriginalUniqueEntryEdge graph.val} where
  forward graph:=⟨⟨graph.val,graph.property.1,graph.property.2.1.1,
    election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS vertices graph.property.2.1,
    graph.property.2.2.1,graph.property.2.2.2⟩,graph.property.2.1⟩
  backward graph:=⟨graph.val.val,graph.val.property.1,graph.property,graph.val.property.2.2.2.1,graph.val.property.2.2.2.2⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext (Subtype.ext rfl)

/-- Independent SET allocation: an actual partition of original private
vertices and an independently supplied UEE branch graph on EVERY cell.
This type is not defined by a decoder or a graph-extraction inverse. -/
abbrev ElectionUEEOriginalRootPartitionAssembly (U : Type) :=
  Sigma (fun partition : Setoid U=>(C : Quotient partition)→ElectionUEEOriginalRootBranchGraph
    {v : Sum Unit U//electionAVRootPartitionCell partition C v} (electionAVRootPartitionCellRoot partition C))

/-- Exact restriction of the protected whole original graph/partition
inverse pair, using the graph-derived original UEE domain theorem. -/
noncomputable def electionUEEOriginalRootPartitionRestrictedLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {graph : ElectionAVOriginalRootedGraph U//ElectionOriginalUniqueEntryEdge graph.val}
      {data : ElectionAVRootPartitionAssembly U//∀C,ElectionOriginalUniqueEntryEdge (data.snd C).val} :=
  restrictedLabelIso (electionAVOriginalRootPartitionGraphLabels vertices) _ _ (by
    intro graph
    have counted:=election_UEE_ENTIRE_independent_root_PARTITION_graph_IS_original_UEE_IFF_ALL_branch_GRAPHS_are_UEE
      vertices (electionAVOriginalRootPartitionExtract vertices graph)
    have recovered:=congrArg Subtype.val
      (election_AV_rooted_SET_ENTIRE_original_compile_extract_GRAPH_inverse vertices graph)
    change ElectionOriginalUniqueEntryEdge (electionAVRootPartitionCompile vertices
      (electionAVOriginalRootPartitionExtract vertices graph)).val↔_ at counted
    rw [recovered] at counted
    exact counted)

/-- Refined ambient partitions are the independently supplied DIRECT
original UEE branch graphs, in BOTH directions and on the same cells. -/
noncomputable def electionUEEOriginalRootPartitionDirectLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {data : ElectionAVRootPartitionAssembly U//∀C,ElectionOriginalUniqueEntryEdge (data.snd C).val}
      (ElectionUEEOriginalRootPartitionAssembly U) where
  forward data:=⟨data.val.fst,fun C=>(electionUEEOriginalRootBranchAmbientLabels
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell data.val.fst C))
    (electionAVRootPartitionCellRoot data.val.fst C)).backward ⟨data.val.snd C,data.property C⟩⟩
  backward data:=⟨⟨data.fst,fun C=>((electionUEEOriginalRootBranchAmbientLabels
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell data.fst C))
    (electionAVRootPartitionCellRoot data.fst C)).forward (data.snd C)).val⟩,
    fun C=>((electionUEEOriginalRootBranchAmbientLabels
      (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell data.fst C))
      (electionAVRootPartitionCellRoot data.fst C)).forward (data.snd C)).property⟩
  left_inverse data:=by
    apply Subtype.ext
    cases data with
    | mk data good=>
      cases data with
      | mk partition branches=>
        apply Sigma.ext rfl
        apply heq_of_eq
        funext C
        exact congrArg Subtype.val ((electionUEEOriginalRootBranchAmbientLabels
          (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
          (electionAVRootPartitionCellRoot partition C)).right_inverse ⟨branches C,good C⟩)
  right_inverse data:=by
    cases data with
    | mk partition branches=>
      apply Sigma.ext rfl
      apply heq_of_eq
      funext C
      exact (electionUEEOriginalRootBranchAmbientLabels
        (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
        (electionAVRootPartitionCellRoot partition C)).left_inverse (branches C)

/-- LOAD-BEARING complete rooted SET inverse pair: ALL original UEE
rooted graphs correspond to independent partitions and ALL original UEE
branch graphs, with the physical root and vertex stock unchanged. -/
noncomputable def electionUEEOriginalRootedSetGraphLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEEOriginalRootedGraph U) (ElectionUEEOriginalRootPartitionAssembly U) :=
  LabelIso.trans (electionUEEOriginalRootedAmbientLabels vertices)
    (LabelIso.trans (electionUEEOriginalRootPartitionRestrictedLabels vertices)
      (electionUEEOriginalRootPartitionDirectLabels vertices))

/-- Extraction uses the ACTUAL root-deleted support component partition,
not a freely chosen source partition or a grammar decomposition. -/
theorem election_UEE_ENTIRE_rooted_SET_extraction_partition_IS_original_deleted_SUPPORT_COMPONENTS
    {U : Type} (vertices : FiniteListing U) (graph : ElectionUEEOriginalRootedGraph U) :
    ((electionUEEOriginalRootedSetGraphLabels vertices).forward graph).fst=
      electionAVOriginalRootDeletedPartition graph.val := rfl

/-- EVERY extracted branch has exactly the original induced arcs on
its SAME physical root/cell stock; no edge is inserted or forgotten. -/
theorem election_UEE_ENTIRE_rooted_SET_extraction_retains_EVERY_original_BRANCH_arc
    {U : Type} (vertices : FiniteListing U) (graph : ElectionUEEOriginalRootedGraph U)
    (C : Quotient ((electionUEEOriginalRootedSetGraphLabels vertices).forward graph).fst)
    (a b : {v : Sum Unit U//electionAVRootPartitionCell
      ((electionUEEOriginalRootedSetGraphLabels vertices).forward graph).fst C v}) :
    (((electionUEEOriginalRootedSetGraphLabels vertices).forward graph).snd C).val a b↔graph.val a.val b.val := Iff.rfl

/-- The independently supplied partition/branch allocation is compiled
by the literal physical union of its supplied branch arcs. It is not
defined by using the source extractor's inverse as its graph relation. -/
theorem election_UEE_ENTIRE_independent_rooted_SET_allocation_IS_literal_supplied_BRANCH_arc_UNION
    {U : Type} (vertices : FiniteListing U) (data : ElectionUEEOriginalRootPartitionAssembly U)
    (a b : Sum Unit U) : ((electionUEEOriginalRootedSetGraphLabels vertices).backward data).val a b↔
      ∃ C : Quotient data.fst,∃ (ha : electionAVRootPartitionCell data.fst C a)
        (hb : electionAVRootPartitionCell data.fst C b),(data.snd C).val ⟨a,ha⟩ ⟨b,hb⟩ := Iff.rfl

/-- BOTH complete independent allocation/source inverses for the
original rooted UEE graph/SET stock. Every branch, partition, original
root and physical arc is retained. No desired grammar is a premise. -/
theorem election_UEE_ENTIRE_WHOLE_original_rooted_GRAPH_and_independent_SET_allocation_source_BOTH_inverses
    {U : Type} (vertices : FiniteListing U) :
    (∀ graph : ElectionUEEOriginalRootedGraph U,
      (electionUEEOriginalRootedSetGraphLabels vertices).backward
        ((electionUEEOriginalRootedSetGraphLabels vertices).forward graph)=graph) ∧
    (∀ data : ElectionUEEOriginalRootPartitionAssembly U,
      (electionUEEOriginalRootedSetGraphLabels vertices).forward
        ((electionUEEOriginalRootedSetGraphLabels vertices).backward data)=data) :=
  ⟨(electionUEEOriginalRootedSetGraphLabels vertices).left_inverse,
    (electionUEEOriginalRootedSetGraphLabels vertices).right_inverse⟩

/-- Actual original graph census; no source coefficient is used to
construct or filter this loopless UEE physical population. -/
noncomputable def electionUEEOriginalRootedGraphListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionUEEOriginalRootedGraph U) :=
  let whole:=sumListing unitListing vertices
  subtypeListing (relationListing whole.elements whole.complete) (fun E=>Loopless E ∧ ElectionOriginalUniqueEntryEdge E)

/-- Independent original UEE branch census on ONE actual partition cell.
The real root is present and the private cell is genuinely nonempty. -/
noncomputable def electionUEEOriginalRootPartitionBranchListing {U : Type} (vertices : FiniteListing U)
    (partition : Setoid U) (C : Quotient partition) :
    FiniteListing (ElectionUEEOriginalRootBranchGraph
      {v : Sum Unit U//electionAVRootPartitionCell partition C v} (electionAVRootPartitionCellRoot partition C)) :=
  let whole:=subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C)
  subtypeListing (relationListing whole.elements whole.complete) (fun E=>Loopless E ∧ ElectionOriginalUniqueEntryEdge E ∧
    ElectionAVRootDeletedSupportConnected E (electionAVRootPartitionCellRoot partition C) ∧
    ∃ v,v≠electionAVRootPartitionCellRoot partition C)

noncomputable def electionUEEOriginalRootPartitionBranchesListing {U : Type} (vertices : FiniteListing U)
    (partition : Setoid U) :
    FiniteListing ((C : Quotient partition)→ElectionUEEOriginalRootBranchGraph
      {v : Sum Unit U//electionAVRootPartitionCell partition C v} (electionAVRootPartitionCellRoot partition C)) :=
  generalPiListing (quotientListing vertices partition) (electionUEEOriginalRootPartitionBranchListing vertices partition)

noncomputable def electionUEEOriginalRootPartitionAssemblyListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionUEEOriginalRootPartitionAssembly U) :=
  sigmaListing (unrootedPartitionListing vertices) (electionUEEOriginalRootPartitionBranchesListing vertices)

/-- ENTIRE actual rooted UEE graph count is the complete independent
physical SET partition sum of products of original UEE branch counts.
This counts EVERY original graph ONCE, at arbitrary finite populations,
including the singleton/empty-SET boundary. No count is an input premise. -/
theorem election_UEE_ENTIRE_ALL_original_PHYSICAL_rooted_GRAPH_count_IS_independent_SET_partition_SUM_BRANCH_PRODUCT
    {U : Type} (vertices : FiniteListing U) :
    finiteCardinality ⟨electionUEEOriginalRootedGraphListing vertices⟩=
      ((unrootedPartitionListing vertices).elements.map (fun partition=>
        ((quotientListing vertices partition).elements.map (fun C=>
          finiteCardinality ⟨electionUEEOriginalRootPartitionBranchListing vertices partition C⟩)).prod)).sum := by
  let iso:=electionUEEOriginalRootedSetGraphLabels vertices
  rw [cardinality_bijection _ ⟨electionUEEOriginalRootPartitionAssemblyListing vertices⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse,
    cardinality_sigma (unrootedPartitionListing vertices) (fun partition=>⟨electionUEEOriginalRootPartitionBranchesListing vertices partition⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_pi_general (quotientListing vertices partition)
    (fun C=>⟨electionUEEOriginalRootPartitionBranchListing vertices partition C⟩) ⟨electionUEEOriginalRootPartitionBranchesListing vertices partition⟩

/-- The actual original singleton has exactly ONE rooted UEE graph,
on ANY empty private physical stock. This derives the eventual scalar
A[0]=1 boundary from the graph domain, not from a table initialization. -/
theorem election_UEE_ENTIRE_original_EMPTY_private_PHYSICAL_stock_rooted_GRAPH_count_ONE
    {U : Type} (vertices : FiniteListing U) (empty : ∀ u : U,False) :
    finiteCardinality ⟨electionUEEOriginalRootedGraphListing vertices⟩=1 := by
  have sameVertex:∀ a b : Sum Unit U,a=b:=by
    intro a b
    cases a with
    | inl a=>
      cases b with
      | inl b=>cases a;cases b;rfl
      | inr b=>exact False.elim (empty b)
    | inr a=>exact False.elim (empty a)
  have strong:Strong (fun (_ _ : Sum Unit U)=>False):=by
    intro a b
    cases sameVertex a b
    exact Reach.refl
  have valid:ElectionOriginalUniqueEntryEdge (fun (_ _ : Sum Unit U)=>False):=by
    refine ⟨strong,?_⟩
    intro root t different
    exact False.elim (different (sameVertex t root))
  let graph:ElectionUEEOriginalRootedGraph U:=⟨(fun _ _=>False),(fun _ edge=>edge),valid⟩
  have only:∀ other : ElectionUEEOriginalRootedGraph U,other=graph:=by
    intro other
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro edge
      have loop:other.val a a:=(congrArg (fun target=>other.val a target) (sameVertex b a)).mp edge
      exact other.property.1 a loop
    · intro impossible
      exact False.elim impossible
  let single:FiniteListing (ElectionUEEOriginalRootedGraph U):=
    ⟨[graph],List.pairwise_singleton _ _,fun other=>List.mem_singleton.mpr (only other)⟩
  rw [cardinality_from_listing _ single]
  rfl

/-- ENTIRE actual marked-block graft domain: its whole original graph
is UEE iff its genuine original base AND EVERY complete child is UEE.
Every owner/fibre is kept; no desired graft grammar is a hypothesis. -/
theorem election_UEE_ENTIRE_independent_MARKED_BLOCK_graft_IS_UEE_IFF_original_BASE_and_ALL_actual_CHILDREN
    {V : Type} (vertices : FiniteListing V) (frame : ElectionBlockTreePhysicalFrame V)
    (data : ElectionBlockTreePhysicalGraft frame) :
    ElectionOriginalUniqueEntryEdge (electionBlockTreePhysicalGraftGraph frame data) ↔
      ElectionOriginalUniqueEntryEdge data.base ∧ ∀ root,ElectionOriginalUniqueEntryEdge (data.child root) := by
  have strong:=election_block_tree_ENTIRE_independent_graft_STRONG frame data
  have loopless:=election_block_tree_ENTIRE_independent_graft_LOOPLESS frame data
  constructor
  · intro valid
    refine ⟨?_,?_⟩
    · exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
        (subtypeListing vertices frame.base) vertices valid loopless data.baseOriginal.1.2.1
        Subtype.val (fun a b same=>Subtype.ext same)
        (fun a b edge=>(election_block_tree_ENTIRE_independent_graft_BASE_restriction frame data a b).mpr edge)
    · intro root
      exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
        (subtypeListing vertices (fun v=>frame.owner v=root)) vertices valid loopless (data.childStrong root)
        Subtype.val (fun a b same=>Subtype.ext same)
        (fun a b edge=>(election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame data root a b).mpr edge)
  · rintro ⟨base,children⟩
    apply (election_UEE_ENTIRE_original_GRAPH_condition_IFF_same_condition_on_ALL_actual_BLOCKS vertices loopless).mpr
    refine ⟨strong,?_⟩
    intro block
    have localStrong:=support_block_directed_strong strong block.property.1
    rcases election_block_tree_ENTIRE_independent_graft_ALL_actual_blocks_localize frame data block.val block.property.1 with
      inBase|⟨root,inChild⟩
    · let embed:{v : V//block.val v}→{v : V//frame.base v}:=fun v=>⟨v.val,inBase v.val v.property⟩
      exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
        (subtypeListing vertices block.val) (subtypeListing vertices frame.base) base data.baseOriginal.1.1 localStrong
        embed (fun a b same=>by
          apply Subtype.ext
          exact congrArg (fun w : {v : V//frame.base v}=>w.val) same)
        (fun a b edge=>(election_block_tree_ENTIRE_independent_graft_BASE_restriction frame data (embed a) (embed b)).mp edge)
    · let embed:{v : V//block.val v}→ElectionBlockTreePhysicalFibre frame root:=fun v=>⟨v.val,inChild v.val v.property⟩
      exact election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS
        (subtypeListing vertices block.val) (subtypeListing vertices (fun v=>frame.owner v=root))
        (children root) (data.childLoopless root) localStrong
        embed (fun a b same=>by
          apply Subtype.ext
          exact congrArg (fun w : ElectionBlockTreePhysicalFibre frame root=>w.val) same)
        (fun a b edge=>(election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame data root (embed a) (embed b)).mp edge)

/-- BOTH complete physical marked-UEE-graph/independent-base-and-UEE-
children inverse maps. The base is the ACTUAL marked support block;
all original owner allocations, roots and directed arcs are retained. -/
noncomputable def electionUEEWholeOriginalMarkedGraphGraftLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso
      {source : ElectionBlockTreeIndependentPhysicalSource V//ElectionOriginalUniqueEntryEdge source.snd.base ∧
        ∀ root,ElectionOriginalUniqueEntryEdge (source.snd.child root)}
      {graph : ElectionBlockTreeOriginalMarkedGraph V//ElectionOriginalUniqueEntryEdge graph.fst.val} :=
  restrictedLabelIso (electionBlockTreeWholeOriginalMarkedGraphGraftLabels vertices) _ _
    (fun source=>(election_UEE_ENTIRE_independent_MARKED_BLOCK_graft_IS_UEE_IFF_original_BASE_and_ALL_actual_CHILDREN
      vertices source.fst source.snd).symm)

/-- The genuine base of every UEE graft is a literal directed cycle,
with its OWN physical population and EVERY base arc retained. This is
the required sequence interface before removing a parent/root label. -/
theorem election_UEE_ENTIRE_genuine_MARKED_BLOCK_base_HAS_literal_directed_CYCLE_order
    {V : Type} (vertices : FiniteListing V) (frame : ElectionBlockTreePhysicalFrame V)
    (data : ElectionBlockTreePhysicalGraft frame) (valid : ElectionOriginalUniqueEntryEdge data.base)
    (root : {v : V//frame.base v}) :
    ∃ order : RootedCycleOrder (subtypeListing vertices frame.base) root,
      ∀ a b,data.base a b↔cycleOrderRelation (subtypeListing vertices frame.base) root order b a := by
  have size:2≤(subtypeListing vertices frame.base).elements.length:=
    (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count _).mp data.baseOriginal.2
  have functional:=election_UEE_ENTIRE_original_ROBUST_support_FORCES_ALL_successors_unique valid
    data.baseOriginal.1.1 data.baseOriginal.1.2.2.1
  exact election_UEE_ENTIRE_original_STRONG_unique_successor_graph_HAS_literal_complete_CYCLIC_ORDER
    (subtypeListing vertices frame.base) size valid.1 data.baseOriginal.1.1 functional root

end

section
open Classical

abbrev ElectionUEEOriginalCycleBlockGraph (V : Type) :=
  {E : V→V→Prop//ElectionOriginalProperBlockCondition E ∧ ElectionOriginalUniqueEntryEdge E}

/-- On the original finite physical stock, proper UEE blocks are
EXACTLY genuine directed cycle graphs. All extra selected/header fields
are DERIVED, and both maps retain the SAME directed relation. -/
noncomputable def electionUEEOriginalCycleSelectedGraphLabels {V : Type}
    (vertices : FiniteListing V) (size : 2≤vertices.elements.length) (root : V) :
    LabelIso (ElectionUEEOriginalCycleBlockGraph V) (SelectedHeaderGraph V (fun _=>True)) where
  forward graph:=by
    have functional:=election_UEE_ENTIRE_original_ROBUST_support_FORCES_ALL_successors_unique
      graph.property.2 graph.property.1.1.1 graph.property.1.1.2.2.1
    have incoming:=election_UEE_ENTIRE_finite_STRONG_functional_GRAPH_ALL_predecessors_unique vertices size
      graph.property.2.1 graph.property.1.1.1 functional
    let selected:SelectedStrongGraph V (fun _=>True):=⟨graph.val,graph.property.1.1.1,graph.property.2.1,fun v _=>by
      obtain ⟨p,edge⟩:=finite_strong_outgoing vertices size (strong_reverse.mp graph.property.2.1) v
      refine ⟨p,edge,?_,?_⟩
      · intro same
        exact graph.property.1.1.1 v (by simpa only [same] using edge)
      · intro q other
        exact Or.inl (incoming q p v other edge)⟩
    exact ⟨selected,root,graph.property.1.1.2.2.2 root⟩
  backward graph:=by
    have functional:=fun a b c=>full_predecessor_unique_outgoing vertices size graph.val.property.1
      graph.val.property.2.1 (graphPredecessors graph.val) (a:=a) (b:=b) (c:=c)
    have valid:=election_UEE_ENTIRE_original_finite_directed_CYCLE_satisfies_EXACT_UEE_condition vertices size
      graph.val.property.2.1 graph.val.property.1 functional
    have proper:ElectionOriginalProperBlockCondition graph.val.val:=by
      obtain ⟨start,xs,cycle,all⟩:=full_predecessor_hamiltonian vertices size graph.val.property.1
        graph.val.property.2.1 (graphPredecessors graph.val) root
      have block:SupportBlock graph.val.val (fun _=>True):=by
        refine ⟨⟨root,True.intro⟩,?_,fun _ _=>True.intro⟩
        intro a b _ _
        exact cycle_vertices_support_inseparable cycle (all.mem_iff.mpr (vertices.complete a)) (all.mem_iff.mpr (vertices.complete b))
      exact ⟨⟨graph.val.property.1,graph.val.property.2.1,
        support_block_robust graph.val.property.2.1 block,
        full_predecessor_every_header vertices graph.val.property.1 graph.val.property.2.1 (graphPredecessors graph.val)⟩,
        (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count vertices).mpr size⟩
    exact ⟨graph.val.val,proper,valid⟩
  left_inverse graph:=Subtype.ext rfl
  right_inverse graph:=Subtype.ext (Subtype.ext rfl)

/-- BOTH graph/order inverse maps use the ACTUAL directed cyclic
word. In particular, no pole reversal or orientation factor is inserted. -/
noncomputable def electionUEEOriginalCycleOrderLabels {V : Type}
    (vertices : FiniteListing V) (size : 2≤vertices.elements.length) (root : V) :
    LabelIso (ElectionUEEOriginalCycleBlockGraph V) (RootedCycleOrder vertices root) :=
  (electionUEEOriginalCycleSelectedGraphLabels vertices size root).trans (cycleOrderLabels vertices size root)

theorem election_UEE_ENTIRE_independent_actual_CYCLE_order_compiles_EVERY_original_directed_arc
    {V : Type} (vertices : FiniteListing V) (size : 2≤vertices.elements.length) (root : V)
    (order : RootedCycleOrder vertices root) (a b : V) :
    ((electionUEEOriginalCycleOrderLabels vertices size root).backward order).val a b↔
      cycleOrderRelation vertices root order a b := Iff.rfl

/-- Independent physical owner partition with the parent fixed as its
singleton fibre. Properness records a genuinely NONEMPTY child sequence. -/
structure ElectionUEEParentPhysicalFrame (V : Type) (parent : V) where
  physical : ElectionBlockTreePhysicalFrame V
  parentMember : physical.base parent
  parentBoundary : ∀ v,v≠parent→(physical.owner v).val≠parent
  proper : ∃ a b : {v : V//physical.base v},a≠b

def electionUEEParentBaseVertex {V : Type} {parent : V} (frame : ElectionUEEParentPhysicalFrame V parent) :
    {v : V//frame.physical.base v} := ⟨parent,frame.parentMember⟩

abbrev ElectionUEEIndependentPhysicalChildren {V : Type} (frame : ElectionBlockTreePhysicalFrame V) :=
  (root : {v : V//frame.base v})→
    {E : ElectionBlockTreePhysicalFibre frame root→ElectionBlockTreePhysicalFibre frame root→Prop//
      Loopless E ∧ ElectionOriginalUniqueEntryEdge E}

abbrev ElectionUEEParentPhysicalGraftSource {V : Type} (parent : V) :=
  Sigma (fun frame : ElectionUEEParentPhysicalFrame V parent=>
    ElectionUEEOriginalCycleBlockGraph {v : V//frame.physical.base v} × ElectionUEEIndependentPhysicalChildren frame.physical)

/-- Independent NONEMPTY sequence of disjoint original rooted child
stocks. The owner frame supplies the complete physical partition; the
list orders its distinct child roots. No target graph is stored here. -/
abbrev ElectionUEEParentSequenceSource {V : Type} (vertices : FiniteListing V) (parent : V) :=
  Sigma (fun frame : ElectionUEEParentPhysicalFrame V parent=>
    RootedCycleOrder (subtypeListing vertices frame.physical.base) (electionUEEParentBaseVertex frame) ×
      ElectionUEEIndependentPhysicalChildren frame.physical)

theorem electionUEEParentBaseSize {V : Type} (vertices : FiniteListing V) {parent : V}
    (frame : ElectionUEEParentPhysicalFrame V parent) :
    2≤(subtypeListing vertices frame.physical.base).elements.length :=
  (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count _).mp frame.proper

/-- Every order is supplied independently, and both conversion maps
retain ALL child graphs and EVERY owner allocation coordinate. -/
noncomputable def electionUEEParentGraftSequenceLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (ElectionUEEParentPhysicalGraftSource parent) (ElectionUEEParentSequenceSource vertices parent) where
  forward source:=⟨source.fst,(electionUEEOriginalCycleOrderLabels (subtypeListing vertices source.fst.physical.base)
    (electionUEEParentBaseSize vertices source.fst) (electionUEEParentBaseVertex source.fst)).forward source.snd.fst,source.snd.snd⟩
  backward source:=⟨source.fst,(electionUEEOriginalCycleOrderLabels (subtypeListing vertices source.fst.physical.base)
    (electionUEEParentBaseSize vertices source.fst) (electionUEEParentBaseVertex source.fst)).backward source.snd.fst,source.snd.snd⟩
  left_inverse source:=by
    cases source with
    | mk frame pair=>
      cases pair with
      | mk base children=>
        dsimp only
        exact congrArg (fun base=>(⟨frame,base,children⟩ : ElectionUEEParentPhysicalGraftSource parent))
          ((electionUEEOriginalCycleOrderLabels
          (subtypeListing vertices frame.physical.base) (electionUEEParentBaseSize vertices frame)
          (electionUEEParentBaseVertex frame)).left_inverse base)
  right_inverse source:=by
    cases source with
    | mk frame pair=>
      cases pair with
      | mk order children=>
        dsimp only
        exact congrArg (fun order=>(⟨frame,order,children⟩ : ElectionUEEParentSequenceSource vertices parent))
          ((electionUEEOriginalCycleOrderLabels
          (subtypeListing vertices frame.physical.base) (electionUEEParentBaseSize vertices frame)
          (electionUEEParentBaseVertex frame)).right_inverse order)

abbrev ElectionUEEParentRestrictedPhysicalSource (V : Type) (parent : V) :=
  {source : ElectionBlockTreeIndependentPhysicalSource V//ElectionOriginalUniqueEntryEdge source.snd.base ∧
    (∀ root,ElectionOriginalUniqueEntryEdge (source.snd.child root)) ∧ source.fst.base parent ∧
      ∀ v,v≠parent→(source.fst.owner v).val≠parent}

/-- The physical graft stores the actual independently supplied base
and child graphs; all ambient validity fields are derived from UEE. -/
noncomputable def electionUEEParentGraftPhysicalLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (ElectionUEEParentPhysicalGraftSource parent) (ElectionUEEParentRestrictedPhysicalSource V parent) where
  forward source:=by
    let frame:=source.fst.physical
    let data:ElectionBlockTreePhysicalGraft frame:={
      base:=source.snd.fst.val
      baseOriginal:=source.snd.fst.property.1
      child:=fun root=>(source.snd.snd root).val
      childLoopless:=fun root=>(source.snd.snd root).property.1
      childStrong:=fun root=>(source.snd.snd root).property.2.1
      childValid:=fun root=>election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS
        (subtypeListing vertices (fun v=>frame.owner v=root)) (source.snd.snd root).property.2}
    exact ⟨⟨frame,data⟩,source.snd.fst.property.2,(fun root=>(source.snd.snd root).property.2),source.fst.parentMember,source.fst.parentBoundary⟩
  backward source:=⟨⟨source.val.fst,source.property.2.2.1,source.property.2.2.2,source.val.snd.baseOriginal.2⟩,
    ⟨source.val.snd.base,source.val.snd.baseOriginal,source.property.1⟩,
    fun root=>⟨source.val.snd.child root,source.val.snd.childLoopless root,source.property.2.1 root⟩⟩
  left_inverse source:=by
    cases source with
    | mk frame pair=>
      cases frame
      cases pair
      rfl
  right_inverse source:=by
    apply Subtype.ext
    cases source with
    | mk source good=>
      cases source with
      | mk frame data=>
        apply Sigma.ext rfl
        apply heq_of_eq
        apply election_block_tree_ENTIRE_independent_graft_ext <;> rfl

abbrev ElectionUEEParentRestrictedMarkedGraph (V : Type) (parent : V) :=
  {graph : ElectionBlockTreeOriginalMarkedGraph V//ElectionOriginalUniqueEntryEdge graph.fst.val ∧ graph.snd.val parent ∧
    ∀ v,v≠parent→(electionOriginalBlockOwner graph.fst.property.2.1 graph.snd.property.1 v).val≠parent}

/-- Restriction of the independent whole original graft inverse uses
actual root membership and the literal recovered physical owners. -/
noncomputable def electionUEEParentPhysicalMarkedLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (ElectionUEEParentRestrictedPhysicalSource V parent) (ElectionUEEParentRestrictedMarkedGraph V parent) :=
  restrictedLabelIso (electionBlockTreeWholeOriginalMarkedGraphGraftLabels vertices) _ _ (by
    intro source
    have whole:=election_UEE_ENTIRE_independent_MARKED_BLOCK_graft_IS_UEE_IFF_original_BASE_and_ALL_actual_CHILDREN
      vertices source.fst source.snd
    have owners:=election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners source.fst source.snd
    constructor
    · rintro ⟨base,children,atParent,boundary⟩
      refine ⟨whole.mpr ⟨base,children⟩,atParent,?_⟩
      intro v different
      change (electionOriginalBlockOwner _ _ v).val≠parent
      intro same
      exact boundary v different ((congrArg (fun b : {v : V//source.fst.base v}=>b.val) (owners v)).symm.trans same)
    · rintro ⟨valid,atParent,boundary⟩
      have components:=whole.mp valid
      refine ⟨components.1,components.2,atParent,?_⟩
      intro v different
      have actual:=boundary v different
      change (electionOriginalBlockOwner _ _ v).val≠parent at actual
      intro same
      exact actual ((congrArg (fun b : {v : V//source.fst.base v}=>b.val) (owners v)).trans same))

/-- The root-deleted-connected original branch has a UNIQUE actual
proper root block. Marking that block introduces no choice multiplicity. -/
noncomputable def electionUEEOriginalBranchMark {V : Type} (vertices : FiniteListing V) (parent : V)
    (graph : ElectionUEEOriginalRootBranchGraph V parent) : ElectionUEEParentRestrictedMarkedGraph V parent := by
  let ambient:ElectionAVOriginalRootBranchGraph V parent:=
    ((electionUEEOriginalRootBranchAmbientLabels vertices parent).forward graph).val
  let selected:=electionAVOriginalRootBranchBlock vertices parent ambient
  let marked:ElectionBlockTreeOriginalMarkedGraph V:=
    ⟨⟨graph.val,graph.property.1,graph.property.2.1.1,
      election_UEE_ENTIRE_original_GRAPH_is_everywhere_VALID_at_ALL_actual_ROOTS vertices graph.property.2.1⟩,selected.val⟩
  exact ⟨marked,graph.property.2.1,selected.property,
    (election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
      graph.property.2.1.1 selected.val.property.1 selected.val.property.2 ⟨parent,selected.property⟩).mpr graph.property.2.2.1⟩

noncomputable def electionUEEOriginalBranchForgetMark {V : Type} (parent : V)
    (graph : ElectionUEEParentRestrictedMarkedGraph V parent) : ElectionUEEOriginalRootBranchGraph V parent := by
  have connected:ElectionAVRootDeletedSupportConnected graph.val.fst.val parent:=
    (election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
      graph.val.fst.property.2.1 graph.val.snd.property.1 graph.val.snd.property.2 ⟨parent,graph.property.2.1⟩).mp graph.property.2.2
  have nontrivial:∃ v,v≠parent:=by
    obtain ⟨v,member,different⟩:=election_AV_rooted_SET_ENTIRE_original_proper_BLOCK_has_vertex_AWAY_from_root graph.val.snd.property.2 parent
    exact ⟨v,different⟩
  exact ⟨graph.val.fst.val,graph.val.fst.property.1,graph.property.1,connected,nontrivial⟩

/-- BOTH whole original branch/uniquely-marked-root-block inverses.
No marked grammar or chosen cycle decomposition is an input condition. -/
noncomputable def electionUEEOriginalBranchMarkedLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (ElectionUEEOriginalRootBranchGraph V parent) (ElectionUEEParentRestrictedMarkedGraph V parent) where
  forward:=electionUEEOriginalBranchMark vertices parent
  backward:=electionUEEOriginalBranchForgetMark parent
  left_inverse _:=Subtype.ext rfl
  right_inverse graph:=by
    apply Subtype.ext
    apply election_block_tree_ENTIRE_original_marked_graph_ext
    · rfl
    · let recovered:=electionUEEOriginalBranchMark vertices parent (electionUEEOriginalBranchForgetMark parent graph)
      exact election_AV_rooted_SET_ENTIRE_root_DELETED_connected_original_GRAPH_has_UNIQUE_actual_root_BLOCK
        graph.val.fst.property.2.1 graph.val.snd.property.1 graph.val.snd.property.2 ⟨parent,graph.property.2.1⟩
        (electionUEEOriginalBranchForgetMark parent graph).property.2.2.1 recovered.val.snd.property.1 recovered.property.2.1

/-- ENTIRE original UEE branch / independently ordered child-sequence
inverse pair, over the ACTUAL physical owner stocks and parent root.
Cycle bases are compiled from the supplied order; children are independent
original UEE graphs. No target graph, count or desired grammar is assumed. -/
noncomputable def electionUEEOriginalBranchSequenceLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (ElectionUEEOriginalRootBranchGraph V parent) (ElectionUEEParentSequenceSource vertices parent) :=
  (electionUEEOriginalBranchMarkedLabels vertices parent).trans
    ((electionUEEParentPhysicalMarkedLabels vertices parent).symm.trans
      ((electionUEEParentGraftPhysicalLabels vertices parent).symm.trans
        (electionUEEParentGraftSequenceLabels vertices parent)))

/-- The independently supplied child order is genuinely NONEMPTY;
proper base size is derived from its actual physical labels. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_order_IS_NONEMPTY
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) :
    source.snd.fst.val≠[] := by
  have length:=rooted_cycle_order_length (subtypeListing vertices source.fst.physical.base)
    (electionUEEParentBaseVertex source.fst) source.snd.fst
  have size:=electionUEEParentBaseSize vertices source.fst
  intro empty
  rw [empty,List.length_nil] at length
  omega

/-- The source list contains distinct child roots and excludes the
actual parent; it orders each remaining base vertex exactly once. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) :
    source.snd.fst.val.Nodup ∧ electionUEEParentBaseVertex source.fst∉source.snd.fst.val ∧
      ∀ root : {v : V//source.fst.physical.base v},root.val≠parent→root∈source.snd.fst.val := by
  refine ⟨(List.nodup_cons.mp (source.snd.fst.property.symm.nodup
    (subtypeListing vertices source.fst.physical.base).nodup)).2,
    rooted_cycle_order_excludes_root _ _ source.snd.fst,?_⟩
  intro root different
  have present:=source.snd.fst.property.mem_iff.mpr ((subtypeListing vertices source.fst.physical.base).complete root)
  exact (List.mem_cons.mp present).resolve_left (fun same=>different (congrArg Subtype.val same))

/-- This is an actual independent ordered partition of EVERY original
nonparent vertex, not an order on a selected subset: exactly ONE listed
child fibre owns each vertex, and the fibre's real root is retained. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_allocates_EVERY_original_nonparent_vertex_TO_EXACTLY_ONE_ordered_CHILD
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent)
    (v : V) (different : v≠parent) :
    ∃ root : {v : V//source.fst.physical.base v},root∈source.snd.fst.val ∧ source.fst.physical.owner v=root ∧
      (∀ other : {v : V//source.fst.physical.base v},source.fst.physical.owner v=other→other=root) ∧
      source.fst.physical.owner root.val=root := by
  let root:=source.fst.physical.owner v
  have present:root∈source.snd.fst.val:=
    (election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS vertices parent source).2.2
      root (source.fst.parentBoundary v different)
  exact ⟨root,present,rfl,(fun _ same=>same.symm),source.fst.physical.pins root⟩

/-- The physical parent fibre is literally the original singleton.
Its child contains no extra private vertex or hidden source population. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_parent_FIBRE_IS_original_SINGLETON
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent)
    (v : ElectionBlockTreePhysicalFibre source.fst.physical (electionUEEParentBaseVertex source.fst)) : v.val=parent := by
  apply Classical.byContradiction
  intro different
  exact source.fst.parentBoundary v.val different (congrArg Subtype.val v.property)

/-- There is no parent-child graph choice: its literal relation is
EMPTY on the actual singleton fibre. This is derived from looplessness,
not postulated as a source weight or a coefficient. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_parent_CHILD_graph_HAS_NO_arcs
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent)
    (a b : ElectionBlockTreePhysicalFibre source.fst.physical (electionUEEParentBaseVertex source.fst)) :
    ¬(source.snd.snd (electionUEEParentBaseVertex source.fst)).val a b := by
  have same:a=b:=Subtype.ext ((election_UEE_ENTIRE_independent_SEQUENCE_parent_FIBRE_IS_original_SINGLETON vertices parent source a).trans
    (election_UEE_ENTIRE_independent_SEQUENCE_parent_FIBRE_IS_original_SINGLETON vertices parent source b).symm)
  intro edge
  exact (source.snd.snd (electionUEEParentBaseVertex source.fst)).property.1 a
    ((congrArg (fun target=>(source.snd.snd (electionUEEParentBaseVertex source.fst)).val a target) same).mpr edge)

/-- The independent sequence compiler is the literal ordered cycle
plus its independently supplied child graphs, on the SAME owner fibres.
Every original directed arc and physical parent coordinate is explicit. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent)
    (a b : V) : ((electionUEEOriginalBranchSequenceLabels vertices parent).backward source).val a b↔
      (∃ (ha : source.fst.physical.base a) (hb : source.fst.physical.base b),
        cycleOrderRelation (subtypeListing vertices source.fst.physical.base) (electionUEEParentBaseVertex source.fst)
          source.snd.fst ⟨a,ha⟩ ⟨b,hb⟩) ∨
      ∃ root : {v : V//source.fst.physical.base v},∃ (ha : source.fst.physical.owner a=root)
        (hb : source.fst.physical.owner b=root),(source.snd.snd root).val ⟨a,ha⟩ ⟨b,hb⟩ := Iff.rfl

/-- BOTH ENTIRE original branch/independent NONEMPTY sequence inverses,
retaining the actual graph, ordered owner partition and EVERY child. -/
theorem election_UEE_ENTIRE_original_BRANCH_and_independent_NONEMPTY_SEQUENCE_graph_source_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (parent : V) :
    (∀ graph : ElectionUEEOriginalRootBranchGraph V parent,
      (electionUEEOriginalBranchSequenceLabels vertices parent).backward
        ((electionUEEOriginalBranchSequenceLabels vertices parent).forward graph)=graph) ∧
    (∀ source : ElectionUEEParentSequenceSource vertices parent,
      (electionUEEOriginalBranchSequenceLabels vertices parent).forward
        ((electionUEEOriginalBranchSequenceLabels vertices parent).backward source)=source) :=
  ⟨(electionUEEOriginalBranchSequenceLabels vertices parent).left_inverse,
    (electionUEEOriginalBranchSequenceLabels vertices parent).right_inverse⟩

/-- Independent original SET of NONEMPTY ordered child-sequences,
on the original physical private partition and its complete root/cells. -/
abbrev ElectionUEEOriginalRootedSetSequenceSource {U : Type} (vertices : FiniteListing U) :=
  Sigma (fun partition : Setoid U=>(C : Quotient partition)→ElectionUEEParentSequenceSource
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
    (electionAVRootPartitionCellRoot partition C))

noncomputable def electionUEEOriginalRootedSetBranchSequenceLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEEOriginalRootPartitionAssembly U) (ElectionUEEOriginalRootedSetSequenceSource vertices) where
  forward source:=⟨source.fst,fun C=>(electionUEEOriginalBranchSequenceLabels
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
    (electionAVRootPartitionCellRoot source.fst C)).forward (source.snd C)⟩
  backward source:=⟨source.fst,fun C=>(electionUEEOriginalBranchSequenceLabels
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
    (electionAVRootPartitionCellRoot source.fst C)).backward (source.snd C)⟩
  left_inverse source:=by
    cases source with
    | mk partition branches=>
      have same:(fun C=>(electionUEEOriginalBranchSequenceLabels
          (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
          (electionAVRootPartitionCellRoot partition C)).backward
          ((electionUEEOriginalBranchSequenceLabels
            (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
            (electionAVRootPartitionCellRoot partition C)).forward (branches C)))=branches:=
        funext (fun C=>(electionUEEOriginalBranchSequenceLabels
          (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
          (electionAVRootPartitionCellRoot partition C)).left_inverse (branches C))
      exact congrArg (fun children=>(⟨partition,children⟩ : ElectionUEEOriginalRootPartitionAssembly U)) same
  right_inverse source:=by
    cases source with
    | mk partition branches=>
      have same:(fun C=>(electionUEEOriginalBranchSequenceLabels
          (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
          (electionAVRootPartitionCellRoot partition C)).forward
          ((electionUEEOriginalBranchSequenceLabels
            (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
            (electionAVRootPartitionCellRoot partition C)).backward (branches C)))=branches:=
        funext (fun C=>(electionUEEOriginalBranchSequenceLabels
          (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C))
          (electionAVRootPartitionCellRoot partition C)).right_inverse (branches C))
      exact congrArg (fun children=>(⟨partition,children⟩ : ElectionUEEOriginalRootedSetSequenceSource vertices)) same

/-- ENTIRE ORIGINAL rooted UEE species decomposition at graph/source
level: ALL direct original graphs correspond to independent SETs of
NONEMPTY ordered sequences of original child graphs. Both directions
preserve actual roots, ordered physical populations and EVERY arc. -/
noncomputable def electionUEEOriginalRootedSetSequenceGraphLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionUEEOriginalRootedGraph U) (ElectionUEEOriginalRootedSetSequenceSource vertices) :=
  (electionUEEOriginalRootedSetGraphLabels vertices).trans (electionUEEOriginalRootedSetBranchSequenceLabels vertices)

theorem election_UEE_ENTIRE_ORIGINAL_rooted_GRAPH_and_independent_SET_of_NONEMPTY_SEQUENCE_source_BOTH_inverses
    {U : Type} (vertices : FiniteListing U) :
    (∀ graph : ElectionUEEOriginalRootedGraph U,
      (electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward
        ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward graph)=graph) ∧
    (∀ source : ElectionUEEOriginalRootedSetSequenceSource vertices,
      (electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward
        ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source)=source) :=
  ⟨(electionUEEOriginalRootedSetSequenceGraphLabels vertices).left_inverse,
    (electionUEEOriginalRootedSetSequenceGraphLabels vertices).right_inverse⟩

end

section
open Classical

/-- Literal word relations commute with an injective physical relabeling,
including the closing edge. No reversal or rotational convention is used. -/
theorem election_UEE_ENTIRE_actual_directed_WORD_relation_commutes_WITH_physical_labels
    {V W : Type} (labels : LabelIso V W) (word : List V) (root a b : V) :
    wordRelation word root a b↔wordRelation (word.map labels.forward) (labels.forward root)
      (labels.forward a) (labels.forward b) := by
  induction word with
  | nil=>exact Iff.rfl
  | cons first rest ih=>
    have head:(rest.map labels.forward).headD (labels.forward root)=labels.forward (rest.headD root):=by
      cases rest <;> rfl
    change ((a=first ∧ b=rest.headD root) ∨ wordRelation rest root a b)↔
      ((labels.forward a=labels.forward first ∧ labels.forward b=(rest.map labels.forward).headD (labels.forward root)) ∨
        wordRelation (rest.map labels.forward) (labels.forward root) (labels.forward a) (labels.forward b))
    rw [head]
    exact or_congr (and_congr ⟨congrArg labels.forward,fun same=>label_iso_injective labels same⟩
      ⟨congrArg labels.forward,fun same=>label_iso_injective labels same⟩) ih

/-- A root-preserving cycle graph isomorphism recovers the ENTIRE
independently supplied linear child order, in the actual directed order. -/
theorem election_UEE_ENTIRE_original_CYCLE_graph_ISOMORPHISM_IFF_entire_ROOTED_WORD_map
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W)
    (root : V) (targetRoot : W) (first : RootedCycleOrder vertices root) (second : RootedCycleOrder targets targetRoot)
    (labels : LabelIso V W) (atRoot : labels.forward root=targetRoot) :
    (∀ a b,cycleOrderRelation vertices root first a b↔
      cycleOrderRelation targets targetRoot second (labels.forward a) (labels.forward b)) ↔
      first.val.map labels.forward=second.val := by
  constructor
  · intro edges
    have moved:=election_rmt_tree_ENTIRE_walk_physical_map labels.forward (fun a b edge=>(edges a b).mp edge)
      (word_relation_walk root first.val root)
    change Walk (cycleOrderRelation targets targetRoot second) (labels.forward root)
      (labels.forward root :: first.val.map labels.forward) (labels.forward root) at moved
    rw [atRoot] at moved
    have sizes:=bijection_listing_length vertices targets labels.forward labels.backward labels.left_inverse labels.right_inverse
    have firstLength:=rooted_cycle_order_length vertices root first
    have secondLength:=rooted_cycle_order_length targets targetRoot second
    have equal: (targetRoot::first.val.map labels.forward).length=(targetRoot::second.val).length:=by
      simp only [List.length_cons,List.length_map]
      omega
    have same:=functional_walk_same_length
      (fun a b c left right=>word_relation_outgoing_unique (xs:=targetRoot::second.val) (target:=targetRoot)
        (a:=a) (b:=b) (c:=c) (second.property.symm.nodup targets.nodup) left right)
      moved (word_relation_walk targetRoot second.val targetRoot) equal
    exact (List.cons.inj same).2
  · intro word a b
    change wordRelation (root::first.val) root a b↔wordRelation (targetRoot::second.val) targetRoot (labels.forward a) (labels.forward b)
    have mapped:=election_UEE_ENTIRE_actual_directed_WORD_relation_commutes_WITH_physical_labels labels (root::first.val) root a b
    simpa only [List.map_cons,atRoot,word] using mapped

/-- The existing physical compiler, specialized to an independent
sequence. This stores no whole graph in the source; the genuine cycle
and every complete original child graph are compiled from supplied data. -/
noncomputable def electionUEEParentSequencePhysicalSource {V : Type} (vertices : FiniteListing V)
    (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) : ElectionBlockTreeIndependentPhysicalSource V :=
  ((electionUEEParentGraftPhysicalLabels vertices parent).forward
    ((electionUEEParentGraftSequenceLabels vertices parent).backward source)).val

/-- Root preservation forces the SAME actual root block after a graph
isomorphism; it is not an extra marked-block compatibility premise. -/
theorem election_UEE_ENTIRE_original_BRANCH_ISOMORPHISM_FORCES_independent_SEQUENCE_base_population
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val)
    (atParent : iso.forward parent=targetParent) :
    ∀ v,first.fst.physical.base v↔second.fst.physical.base (iso.forward v) := by
  let left:=electionUEEParentSequencePhysicalSource vertices parent first
  let right:=electionUEEParentSequencePhysicalSource targets targetParent second
  have firstBlock:=election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block left.fst left.snd
  have secondBlock:=election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block right.fst right.snd
  have moved:=election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport iso firstBlock
  have proper:∃ a b,second.fst.physical.base a ∧ second.fst.physical.base b ∧ a≠b:=by
    obtain ⟨a,b,different⟩:=second.fst.proper
    exact ⟨a.val,b.val,a.property,b.property,fun same=>different (Subtype.ext same)⟩
  have backwardParent:iso.backward targetParent=parent:=by
    exact (congrArg iso.backward atParent).symm.trans (iso.left_inverse parent)
  have same:=election_AV_rooted_SET_ENTIRE_root_DELETED_connected_original_GRAPH_has_UNIQUE_actual_root_BLOCK
    ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).property.2.1.1
    secondBlock proper ⟨targetParent,second.fst.parentMember⟩
    ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).property.2.2.1
    moved (by change first.fst.physical.base (iso.backward targetParent);rw [backwardParent];exact first.fst.parentMember)
  intro v
  have point:=congrFun same (iso.forward v)
  change first.fst.physical.base (iso.backward (iso.forward v))=second.fst.physical.base (iso.forward v) at point
  rw [iso.left_inverse] at point
  exact Iff.of_eq point

/-- Every original physical owner is forced by the whole graph
isomorphism and the independently recoverable root block. -/
theorem election_UEE_ENTIRE_original_BRANCH_ISOMORPHISM_FORCES_EVERY_independent_SEQUENCE_owner
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val)
    (atParent : iso.forward parent=targetParent) :
    ∀ v,(second.fst.physical.owner (iso.forward v)).val=iso.forward (first.fst.physical.owner v).val := by
  let left:=electionUEEParentSequencePhysicalSource vertices parent first
  let right:=electionUEEParentSequencePhysicalSource targets targetParent second
  have firstBlock:=election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block left.fst left.snd
  have secondBlock:=election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block right.fst right.snd
  have blocks:=election_UEE_ENTIRE_original_BRANCH_ISOMORPHISM_FORCES_independent_SEQUENCE_base_population
    vertices targets parent targetParent first second iso atParent
  intro v
  have natural:=election_AV_orbits_ENTIRE_actual_original_BLOCK_owner_TRANSPORT iso
    (election_block_tree_ENTIRE_independent_graft_STRONG left.fst left.snd)
    (election_block_tree_ENTIRE_independent_graft_STRONG right.fst right.snd) firstBlock secondBlock blocks v
  have firstOwner:=election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners left.fst left.snd v
  have secondOwner:=election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners right.fst right.snd (iso.forward v)
  exact ((congrArg Subtype.val secondOwner).symm.trans natural).trans
    (congrArg iso.forward (congrArg Subtype.val firstOwner))

/-- Relabel the independently supplied complete base stock. -/
def electionUEEParentSequenceBaseLabels {V W : Type} {vertices : FiniteListing V} {targets : FiniteListing W}
    {parent : V} {targetParent : W} (first : ElectionUEEParentSequenceSource vertices parent)
    (second : ElectionUEEParentSequenceSource targets targetParent) (labels : LabelIso V W)
    (bases : ∀ v,first.fst.physical.base v↔second.fst.physical.base (labels.forward v)) :
    LabelIso {v : V//first.fst.physical.base v} {w : W//second.fst.physical.base w} :=
  restrictedLabelIso labels first.fst.physical.base second.fst.physical.base bases

/-- Relabel an ENTIRE independent child fibre, retaining its real root.
Both directions follow from the supplied physical allocation equations. -/
def electionUEEParentSequenceChildLabels {V W : Type} {vertices : FiniteListing V} {targets : FiniteListing W}
    {parent : V} {targetParent : W} (first : ElectionUEEParentSequenceSource vertices parent)
    (second : ElectionUEEParentSequenceSource targets targetParent) (labels : LabelIso V W)
    (bases : ∀ v,first.fst.physical.base v↔second.fst.physical.base (labels.forward v))
    (owners : ∀ v,(second.fst.physical.owner (labels.forward v)).val=labels.forward (first.fst.physical.owner v).val)
    (root : {v : V//first.fst.physical.base v}) :
    LabelIso (ElectionBlockTreePhysicalFibre first.fst.physical root)
      (ElectionBlockTreePhysicalFibre second.fst.physical ((electionUEEParentSequenceBaseLabels first second labels bases).forward root)) :=
  restrictedLabelIso labels _ _ (by
    intro v
    constructor
    · intro same
      apply Subtype.ext
      exact (owners v).trans (congrArg labels.forward (congrArg Subtype.val same))
    · intro same
      apply Subtype.ext
      exact label_iso_injective labels ((owners v).symm.trans (congrArg Subtype.val same)))

/-- Independent source isomorphism uses only physical labels,
parent, base, owners, the literal child order and supplied child graphs. -/
structure ElectionUEEParentSequenceRelabeling {V W : Type} {vertices : FiniteListing V} {targets : FiniteListing W}
    {parent : V} {targetParent : W} (first : ElectionUEEParentSequenceSource vertices parent)
    (second : ElectionUEEParentSequenceSource targets targetParent) (labels : LabelIso V W) : Prop where
  parentFixed : labels.forward parent=targetParent
  bases : ∀ v,first.fst.physical.base v↔second.fst.physical.base (labels.forward v)
  owners : ∀ v,(second.fst.physical.owner (labels.forward v)).val=labels.forward (first.fst.physical.owner v).val
  order : first.snd.fst.val.map (electionUEEParentSequenceBaseLabels first second labels bases).forward=second.snd.fst.val
  children : ∀ (root : {v : V//first.fst.physical.base v}) (a b : ElectionBlockTreePhysicalFibre first.fst.physical root),
    (first.snd.snd root).val a b ↔
      (second.snd.snd ((electionUEEParentSequenceBaseLabels first second labels bases).forward root)).val
        ((electionUEEParentSequenceChildLabels first second labels bases owners root).forward a)
        ((electionUEEParentSequenceChildLabels first second labels bases owners root).forward b)

/-- Whole original root-preserving branch graph isomorphisms DERIVE
all independent physical allocation, ordered roots and child graph laws. -/
theorem election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_DERIVES_ALL_independent_SEQUENCE_data
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (labels : LabelIso V W) (atParent : labels.forward parent=targetParent)
    (edges : ∀ a b,((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val a b↔
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val (labels.forward a) (labels.forward b)) :
    ElectionUEEParentSequenceRelabeling first second labels := by
  let iso:GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val:=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,edges⟩
  have bases:=election_UEE_ENTIRE_original_BRANCH_ISOMORPHISM_FORCES_independent_SEQUENCE_base_population
    vertices targets parent targetParent first second iso atParent
  have owners:=election_UEE_ENTIRE_original_BRANCH_ISOMORPHISM_FORCES_EVERY_independent_SEQUENCE_owner
    vertices targets parent targetParent first second iso atParent
  let left:=electionUEEParentSequencePhysicalSource vertices parent first
  let right:=electionUEEParentSequencePhysicalSource targets targetParent second
  let base:=electionUEEParentSequenceBaseLabels first second labels bases
  refine ⟨atParent,bases,owners,?_,?_⟩
  · apply (election_UEE_ENTIRE_original_CYCLE_graph_ISOMORPHISM_IFF_entire_ROOTED_WORD_map
      (subtypeListing vertices first.fst.physical.base) (subtypeListing targets second.fst.physical.base)
      (electionUEEParentBaseVertex first.fst) (electionUEEParentBaseVertex second.fst)
      first.snd.fst second.snd.fst base (Subtype.ext atParent)).mp
    intro a b
    exact (election_block_tree_ENTIRE_independent_graft_BASE_restriction left.fst left.snd a b).symm.trans
      ((edges a.val b.val).trans
        (election_block_tree_ENTIRE_independent_graft_BASE_restriction right.fst right.snd (base.forward a) (base.forward b)))
  · intro root a b
    let child:=electionUEEParentSequenceChildLabels first second labels bases owners root
    exact (election_block_tree_ENTIRE_independent_graft_CHILD_restriction left.fst left.snd root a b).symm.trans
      ((edges a.val b.val).trans (election_block_tree_ENTIRE_independent_graft_CHILD_restriction
        right.fst right.snd (base.forward root) (child.forward a) (child.forward b)))

/-- Conversely the independent order/owner/child laws preserve EVERY
compiled original graph edge. The source criterion mentions no target
graph, extraction, desired fixed count or grammar assumption. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_data_ISOMORPHISM_preserves_EVERY_original_BRANCH_arc
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (labels : LabelIso V W) (compatible : ElectionUEEParentSequenceRelabeling first second labels) :
    ∀ a b,((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val a b↔
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val (labels.forward a) (labels.forward b) := by
  let base:=electionUEEParentSequenceBaseLabels first second labels compatible.bases
  have cycles:∀ a b,cycleOrderRelation (subtypeListing vertices first.fst.physical.base)
      (electionUEEParentBaseVertex first.fst) first.snd.fst a b↔
      cycleOrderRelation (subtypeListing targets second.fst.physical.base)
        (electionUEEParentBaseVertex second.fst) second.snd.fst (base.forward a) (base.forward b):=
    (election_UEE_ENTIRE_original_CYCLE_graph_ISOMORPHISM_IFF_entire_ROOTED_WORD_map
      (subtypeListing vertices first.fst.physical.base) (subtypeListing targets second.fst.physical.base)
      (electionUEEParentBaseVertex first.fst) (electionUEEParentBaseVertex second.fst)
      first.snd.fst second.snd.fst base (Subtype.ext compatible.parentFixed)).mpr compatible.order
  intro a b
  rw [election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs,
    election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs]
  constructor
  · rintro (⟨ha,hb,edge⟩|⟨root,ha,hb,edge⟩)
    · exact Or.inl ⟨(compatible.bases a).mp ha,(compatible.bases b).mp hb,(cycles ⟨a,ha⟩ ⟨b,hb⟩).mp edge⟩
    · let child:=electionUEEParentSequenceChildLabels first second labels compatible.bases compatible.owners root
      exact Or.inr ⟨base.forward root,(child.forward ⟨a,ha⟩).property,(child.forward ⟨b,hb⟩).property,
        (compatible.children root ⟨a,ha⟩ ⟨b,hb⟩).mp edge⟩
  · rintro (⟨ha,hb,edge⟩|⟨root,ha,hb,edge⟩)
    · have oldA: first.fst.physical.base a:=(compatible.bases a).mpr ha
      have oldB: first.fst.physical.base b:=(compatible.bases b).mpr hb
      exact Or.inl ⟨oldA,oldB,(cycles ⟨a,oldA⟩ ⟨b,oldB⟩).mpr edge⟩
    · let old:=base.backward root
      have rootSame:base.forward old=root:=base.right_inverse root
      have oldA:first.fst.physical.owner a=old:=by
        apply Subtype.ext
        apply label_iso_injective labels
        exact (compatible.owners a).symm.trans ((congrArg Subtype.val ha).trans (congrArg Subtype.val rootSame).symm)
      have oldB:first.fst.physical.owner b=old:=by
        apply Subtype.ext
        apply label_iso_injective labels
        exact (compatible.owners b).symm.trans ((congrArg Subtype.val hb).trans (congrArg Subtype.val rootSame).symm)
      have recovered:=compatible.children old ⟨a,oldA⟩ ⟨b,oldB⟩
      apply Or.inr
      refine ⟨old,oldA,oldB,recovered.mpr ?_⟩
      change (second.snd.snd (base.forward old)).val ⟨labels.forward a,_⟩ ⟨labels.forward b,_⟩
      have transport : ∀ (r : {w : W//second.fst.physical.base w}),r=root→
          ∀ (aa : second.fst.physical.owner (labels.forward a)=r) (bb : second.fst.physical.owner (labels.forward b)=r),
          (second.snd.snd r).val ⟨labels.forward a,aa⟩ ⟨labels.forward b,bb⟩:=by
        intro r same aa bb
        cases same
        exact edge
      exact transport (base.forward old) rootSame _ _

/-- ENTIRE graph/source isomorphism correspondence, not merely inverse
identities on fixed labels. ALL ordered child graphs and physical owner
stocks are recovered in BOTH directions, for arbitrary finite populations. -/
theorem election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent) :
    (∃ iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val,iso.forward parent=targetParent) ↔
    ∃ labels : LabelIso V W,ElectionUEEParentSequenceRelabeling first second labels := by
  constructor
  · rintro ⟨iso,atParent⟩
    exact ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩,
      election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_DERIVES_ALL_independent_SEQUENCE_data
        vertices targets parent targetParent first second _ atParent iso.edge_iff⟩
  · rintro ⟨labels,compatible⟩
    exact ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
      election_UEE_ENTIRE_independent_SEQUENCE_data_ISOMORPHISM_preserves_EVERY_original_BRANCH_arc
        vertices targets parent targetParent first second labels compatible⟩,compatible.parentFixed⟩

/-- Original root-preserving graph isomorphism is defined directly on
original graph relations and the original physical parent. -/
def electionUEEOriginalBranchIsomorphismSetoid (V : Type) (parent : V) :
    Setoid (ElectionUEEOriginalRootBranchGraph V parent) where
  r first second:=∃ iso : GraphIso first.val second.val,iso.forward parent=parent
  iseqv:=⟨fun graph=>⟨GraphIso.refl graph.val,rfl⟩,
    (by
      rintro first second ⟨iso,fixed⟩
      exact ⟨iso.symm,(congrArg iso.backward fixed).symm.trans (iso.left_inverse parent)⟩),
    (by
      rintro first second third ⟨left,leftRoot⟩ ⟨right,rightRoot⟩
      exact ⟨left.trans right,(congrArg right.forward leftRoot).trans rightRoot⟩)⟩

/-- The correspondence also holds for arbitrary original graphs, with
actual extraction on the source side and no supplied root block. -/
theorem election_UEE_ENTIRE_ALL_original_BRANCH_isomorphisms_IFF_extracted_independent_SEQUENCE_isomorphisms
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEOriginalRootBranchGraph V parent) (second : ElectionUEEOriginalRootBranchGraph W targetParent) :
    (∃ iso : GraphIso first.val second.val,iso.forward parent=targetParent) ↔
    ∃ labels : LabelIso V W,ElectionUEEParentSequenceRelabeling
      ((electionUEEOriginalBranchSequenceLabels vertices parent).forward first)
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).forward second) labels := by
  let firstSource:=(electionUEEOriginalBranchSequenceLabels vertices parent).forward first
  let secondSource:=(electionUEEOriginalBranchSequenceLabels targets targetParent).forward second
  have firstEdges:∀ a b,((electionUEEOriginalBranchSequenceLabels vertices parent).backward firstSource).val a b↔first.val a b:=by
    intro a b
    exact Iff.of_eq (congrArg (fun g : ElectionUEEOriginalRootBranchGraph V parent=>g.val a b)
      ((electionUEEOriginalBranchSequenceLabels vertices parent).left_inverse first))
  have secondEdges:∀ a b,((electionUEEOriginalBranchSequenceLabels targets targetParent).backward secondSource).val a b↔second.val a b:=by
    intro a b
    exact Iff.of_eq (congrArg (fun g : ElectionUEEOriginalRootBranchGraph W targetParent=>g.val a b)
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).left_inverse second))
  constructor
  · rintro ⟨iso,atParent⟩
    apply (election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
      vertices targets parent targetParent firstSource secondSource).mp
    exact ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse,
      fun a b=>(firstEdges a b).trans ((iso.edge_iff a b).trans (secondEdges (iso.forward a) (iso.forward b)).symm)⟩,atParent⟩
  · intro related
    obtain ⟨iso,atParent⟩:=(election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
      vertices targets parent targetParent firstSource secondSource).mpr related
    exact ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse,
      fun a b=>(firstEdges a b).symm.trans ((iso.edge_iff a b).trans (secondEdges (iso.forward a) (iso.forward b)))⟩,atParent⟩

/-- The source equivalence is INDEPENDENTLY stated in terms of the
owner partition, directed order and child graphs. It does not define
isomorphism by compiling to a whole target graph. -/
def electionUEEIndependentSequenceIsomorphismSetoid {V : Type} (vertices : FiniteListing V) (parent : V) :
    Setoid (ElectionUEEParentSequenceSource vertices parent) where
  r first second:=∃ labels : LabelIso V V,ElectionUEEParentSequenceRelabeling first second labels
  iseqv:=by
    let graphs:=electionUEEOriginalBranchIsomorphismSetoid V parent
    have compatible:=fun first second=>
      election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
        vertices vertices parent parent first second
    refine ⟨?_,?_,?_⟩
    · intro source
      exact (compatible source source).mp (graphs.iseqv.refl _)
    · intro first second related
      exact (compatible second first).mp (graphs.iseqv.symm ((compatible first second).mpr related))
    · intro first second third left right
      exact (compatible first third).mp (graphs.iseqv.trans ((compatible first second).mpr left) ((compatible second third).mpr right))

/-- BOTH quotient maps between ACTUAL original branch graph
isomorphism classes and independent ordered child-source classes.
No label action or class relation is defined by a desired coefficient. -/
noncomputable def electionUEEOriginalBranchSequenceIsomorphismClassLabels {V : Type} (vertices : FiniteListing V) (parent : V) :
    LabelIso (Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent))
      (Quotient (electionUEEIndependentSequenceIsomorphismSetoid vertices parent)) where
  forward:=Quotient.lift (fun graph=>Quotient.mk (electionUEEIndependentSequenceIsomorphismSetoid vertices parent)
    ((electionUEEOriginalBranchSequenceLabels vertices parent).forward graph)) (by
    intro first second related
    apply Quotient.sound
    exact (election_UEE_ENTIRE_ALL_original_BRANCH_isomorphisms_IFF_extracted_independent_SEQUENCE_isomorphisms
      vertices vertices parent parent first second).mp related)
  backward:=Quotient.lift (fun source=>Quotient.mk (electionUEEOriginalBranchIsomorphismSetoid V parent)
    ((electionUEEOriginalBranchSequenceLabels vertices parent).backward source)) (by
    intro first second related
    apply Quotient.sound
    exact (election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
      vertices vertices parent parent first second).mpr related)
  left_inverse orbit:=by
    induction orbit using Quotient.inductionOn with
    | h graph=>
      exact congrArg (Quotient.mk (electionUEEOriginalBranchIsomorphismSetoid V parent))
        ((electionUEEOriginalBranchSequenceLabels vertices parent).left_inverse graph)
  right_inverse orbit:=by
    induction orbit using Quotient.inductionOn with
    | h source=>
      exact congrArg (Quotient.mk (electionUEEIndependentSequenceIsomorphismSetoid vertices parent))
        ((electionUEEOriginalBranchSequenceLabels vertices parent).right_inverse source)

/-- Listing the genuine original domain, without a sequence condition
or extra all-valid/decomposition premise. -/
noncomputable def electionUEEOriginalBranchGraphListing {V : Type} (vertices : FiniteListing V) (parent : V) :
    FiniteListing (ElectionUEEOriginalRootBranchGraph V parent) :=
  subtypeListing (relationListing vertices.elements vertices.complete) (fun E=>Loopless E ∧ ElectionOriginalUniqueEntryEdge E ∧
    ElectionAVRootDeletedSupportConnected E parent ∧ ∃ v,v≠parent)

/-- The independently defined source is finite because EVERY source
has a unique original graph; this listing is only a finiteness witness. -/
noncomputable def electionUEEIndependentSequenceSourceListing {V : Type} (vertices : FiniteListing V) (parent : V) :
    FiniteListing (ElectionUEEParentSequenceSource vertices parent) :=
  listingFromCover ((electionUEEOriginalBranchGraphListing vertices parent).elements.map
    (electionUEEOriginalBranchSequenceLabels vertices parent).forward) (by
      intro source
      exact List.mem_map.mpr ⟨(electionUEEOriginalBranchSequenceLabels vertices parent).backward source,
        (electionUEEOriginalBranchGraphListing vertices parent).complete _,
        (electionUEEOriginalBranchSequenceLabels vertices parent).right_inverse source⟩)

/-- ENTIRE original UNLABELED branch count equals the independent
ordered-child source quotient count, at EVERY finite physical stock.
This is an exact graph-isomorphism class count; no graph-mask evaluator
or assumed scalar grammar supplies the value. -/
theorem election_UEE_ENTIRE_ALL_original_UNLABELED_BRANCH_count_IS_independent_ordered_CHILD_SOURCE_isomorphism_class_count
    {V : Type} (vertices : FiniteListing V) (parent : V) :
    finiteCardinality ⟨quotientListing (electionUEEOriginalBranchGraphListing vertices parent)
      (electionUEEOriginalBranchIsomorphismSetoid V parent)⟩=
    finiteCardinality ⟨quotientListing (electionUEEIndependentSequenceSourceListing vertices parent)
      (electionUEEIndependentSequenceIsomorphismSetoid vertices parent)⟩ := by
  let iso:=electionUEEOriginalBranchSequenceIsomorphismClassLabels vertices parent
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

end

section
open Classical

/-- Physical private relabeling fixes the original distinguished root. -/
def electionUEERootedPrivateLabels {U W : Type} (labels : LabelIso U W) : LabelIso (Sum Unit U) (Sum Unit W) where
  forward v:=match v with | .inl p=>.inl p | .inr u=>.inr (labels.forward u)
  backward v:=match v with | .inl p=>.inl p | .inr w=>.inr (labels.backward w)
  left_inverse v:=by cases v <;> simp only [labels.left_inverse]
  right_inverse v:=by cases v <;> simp only [labels.right_inverse]

/-- Independent private partition compatibility gives BOTH actual
cell-index maps; no representative choice is added to the source. -/
noncomputable def electionUEERootPartitionBlockLabels {U W : Type} (first : Setoid U) (second : Setoid W)
    (labels : LabelIso U W) (compatible : ∀ a b,first.r a b↔second.r (labels.forward a) (labels.forward b)) :
    LabelIso (Quotient first) (Quotient second) where
  forward:=Quotient.lift (fun u=>Quotient.mk second (labels.forward u)) (by
    intro a b related
    exact Quotient.sound ((compatible a b).mp related))
  backward:=Quotient.lift (fun w=>Quotient.mk first (labels.backward w)) (by
    intro a b related
    apply Quotient.sound
    apply (compatible (labels.backward a) (labels.backward b)).mpr
    simpa only [labels.right_inverse] using related)
  left_inverse C:=by
    induction C using Quotient.inductionOn with
    | h u=>exact congrArg (Quotient.mk first) (labels.left_inverse u)
  right_inverse C:=by
    induction C using Quotient.inductionOn with
    | h w=>exact congrArg (Quotient.mk second) (labels.right_inverse w)

/-- The full actual cell stock, including its original root, follows
the independent private partition relabeling in BOTH directions. -/
def electionUEERootPartitionCellLabels {U W : Type} (first : Setoid U) (second : Setoid W)
    (labels : LabelIso U W) (compatible : ∀ a b,first.r a b↔second.r (labels.forward a) (labels.forward b))
    (C : Quotient first) :
    LabelIso {v : Sum Unit U//electionAVRootPartitionCell first C v}
      {w : Sum Unit W//electionAVRootPartitionCell second ((electionUEERootPartitionBlockLabels first second labels compatible).forward C) w} :=
  restrictedLabelIso (electionUEERootedPrivateLabels labels) _ _ (by
    intro v
    cases v with
    | inl p=>exact Iff.rfl
    | inr u=>
      let blocks:=electionUEERootPartitionBlockLabels first second labels compatible
      change (Quotient.mk first u=C)↔(blocks.forward (Quotient.mk first u)=blocks.forward C)
      exact ⟨congrArg blocks.forward,fun same=>label_iso_injective blocks same⟩)

/-- The existing rooted SET compiler with the independently supplied
ordered-child sequence at EVERY branch. It only derives ambient validity. -/
noncomputable def electionUEERootedSetSequenceAmbientSource {U : Type} (vertices : FiniteListing U)
    (source : ElectionUEEOriginalRootedSetSequenceSource vertices) : ElectionAVRootPartitionAssembly U :=
  ((electionUEEOriginalRootPartitionDirectLabels vertices).backward
    ((electionUEEOriginalRootedSetBranchSequenceLabels vertices).backward source)).val

/-- The complete source is compiled by the literal union of EVERY
supplied independent branch, on the actual original private partition. -/
theorem election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION
    {U : Type} (vertices : FiniteListing U) (source : ElectionUEEOriginalRootedSetSequenceSource vertices)
    (a b : Sum Unit U) : ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val a b↔
    ∃ C : Quotient source.fst,∃ (ha : electionAVRootPartitionCell source.fst C a) (hb : electionAVRootPartitionCell source.fst C b),
      ((electionUEEOriginalBranchSequenceLabels
        (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
        (electionAVRootPartitionCellRoot source.fst C)).backward (source.snd C)).val ⟨a,ha⟩ ⟨b,hb⟩ := Iff.rfl

/-- Every independently supplied branch is the ENTIRE induced graph
on its complete physical cell, including all arcs at the parent. -/
theorem election_UEE_ENTIRE_independent_SET_SEQUENCE_restriction_IS_EVERY_complete_BRANCH_graph
    {U : Type} (vertices : FiniteListing U) (source : ElectionUEEOriginalRootedSetSequenceSource vertices)
    (C : Quotient source.fst) (a b : {v : Sum Unit U//electionAVRootPartitionCell source.fst C v}) :
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val a.val b.val↔
      ((electionUEEOriginalBranchSequenceLabels
        (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell source.fst C))
        (electionAVRootPartitionCellRoot source.fst C)).backward (source.snd C)).val a b :=
  election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction
    (electionUEERootedSetSequenceAmbientSource vertices source) C a b

/-- The actual root-deleted components recover the independent source
partition exactly; no component decomposition is an input assumption. -/
theorem election_UEE_ENTIRE_independent_SET_SEQUENCE_partition_IS_actual_original_deleted_COMPONENTS
    {U : Type} (vertices : FiniteListing U) (source : ElectionUEEOriginalRootedSetSequenceSource vertices) :
    electionAVOriginalRootDeletedPartition ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source).val=source.fst := by
  exact congrArg (fun s : ElectionUEEOriginalRootedSetSequenceSource vertices=>s.fst)
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).right_inverse source)

/-- A whole graph isomorphism forces the complete actual private
component relation on both independently supplied partitions. -/
theorem election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_FORCES_independent_SET_partition
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (labels : LabelIso U W)
    (edges : ∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b)) :
    ∀ a b,first.fst.r a b↔second.fst.r (labels.forward a) (labels.forward b) := by
  let moved:=electionUEERootedPrivateLabels labels
  let iso:GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val:=
    ⟨moved.forward,moved.backward,moved.left_inverse,moved.right_inverse,edges⟩
  have firstPartition:=election_UEE_ENTIRE_independent_SET_SEQUENCE_partition_IS_actual_original_deleted_COMPONENTS vertices first
  have secondPartition:=election_UEE_ENTIRE_independent_SET_SEQUENCE_partition_IS_actual_original_deleted_COMPONENTS targets second
  intro a b
  have actual:=iso_reach_iff ((electionAVOriginalSupportIso iso).deleted (Sum.inl ())) (a:=Sum.inr a) (b:=Sum.inr b)
  exact (Iff.of_eq (congrArg (fun p : Setoid U=>p.r a b) firstPartition)).symm.trans
    (actual.trans (Iff.of_eq (congrArg (fun p : Setoid W=>p.r (labels.forward a) (labels.forward b)) secondPartition)))

/-- Independently stated SET isomorphism: a private label bijection
preserves its partition, and every complete cell carries the independently
proved ordered-child source isomorphism. No whole target graph is stored. -/
structure ElectionUEERootedSetSequenceRelabeling {U W : Type} {vertices : FiniteListing U} {targets : FiniteListing W}
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (labels : LabelIso U W) : Prop where
  partition : ∀ a b,first.fst.r a b↔second.fst.r (labels.forward a) (labels.forward b)
  children : ∀ C : Quotient first.fst,ElectionUEEParentSequenceRelabeling (first.snd C)
    (second.snd ((electionUEERootPartitionBlockLabels first.fst second.fst labels partition).forward C))
    (electionUEERootPartitionCellLabels first.fst second.fst labels partition C)

/-- The WHOLE graph isomorphism derives EVERY independent SET cell
and EVERY independently ordered child source isomorphism. -/
theorem election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_DERIVES_ALL_independent_SET_SEQUENCE_data
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (labels : LabelIso U W)
    (edges : ∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b)) :
    ElectionUEERootedSetSequenceRelabeling first second labels := by
  have partition:=election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_FORCES_independent_SET_partition vertices targets first second labels edges
  refine ⟨partition,?_⟩
  intro C
  let blocks:=electionUEERootPartitionBlockLabels first.fst second.fst labels partition
  let cell:=electionUEERootPartitionCellLabels first.fst second.fst labels partition C
  apply election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_DERIVES_ALL_independent_SEQUENCE_data
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst C))
    (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst (blocks.forward C)))
    (electionAVRootPartitionCellRoot first.fst C) (electionAVRootPartitionCellRoot second.fst (blocks.forward C))
    (first.snd C) (second.snd (blocks.forward C)) cell (Subtype.ext rfl)
  intro a b
  exact (election_UEE_ENTIRE_independent_SET_SEQUENCE_restriction_IS_EVERY_complete_BRANCH_graph vertices first C a b).symm.trans
    ((edges a.val b.val).trans (election_UEE_ENTIRE_independent_SET_SEQUENCE_restriction_IS_EVERY_complete_BRANCH_graph
      targets second (blocks.forward C) (cell.forward a) (cell.forward b)))

/-- Conversely the independent SET/cell/ordered-child isomorphism
preserves ALL original graph arcs, in both directions. -/
theorem election_UEE_ENTIRE_independent_SET_SEQUENCE_data_ISOMORPHISM_preserves_ALL_original_rooted_GRAPH_arcs
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (labels : LabelIso U W) (compatible : ElectionUEERootedSetSequenceRelabeling first second labels) :
    ∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b) := by
  let blocks:=electionUEERootPartitionBlockLabels first.fst second.fst labels compatible.partition
  let cell:=electionUEERootPartitionCellLabels first.fst second.fst labels compatible.partition
  have childEdges:=fun C=>election_UEE_ENTIRE_independent_SEQUENCE_data_ISOMORPHISM_preserves_EVERY_original_BRANCH_arc
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell first.fst C))
    (subtypeListing (sumListing unitListing targets) (electionAVRootPartitionCell second.fst (blocks.forward C)))
    (electionAVRootPartitionCellRoot first.fst C) (electionAVRootPartitionCellRoot second.fst (blocks.forward C))
    (first.snd C) (second.snd (blocks.forward C)) (cell C) (compatible.children C)
  intro a b
  rw [election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION,
    election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION]
  constructor
  · rintro ⟨C,ha,hb,edge⟩
    exact ⟨blocks.forward C,((cell C).forward ⟨a,ha⟩).property,((cell C).forward ⟨b,hb⟩).property,
      (childEdges C ⟨a,ha⟩ ⟨b,hb⟩).mp edge⟩
  · rintro ⟨D,ha,hb,edge⟩
    obtain ⟨C,rfl⟩ : ∃ C,blocks.forward C=D:=⟨blocks.backward D,blocks.right_inverse D⟩
    let x : {w : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) w}:=
      ⟨(electionUEERootedPrivateLabels labels).forward a,ha⟩
    let y : {w : Sum Unit W//electionAVRootPartitionCell second.fst (blocks.forward C) w}:=
      ⟨(electionUEERootedPrivateLabels labels).forward b,hb⟩
    have localEdge:=(childEdges C ((cell C).backward x) ((cell C).backward y)).mpr
      (by simpa only [(cell C).right_inverse] using edge)
    have old:((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
        ((cell C).backward x).val ((cell C).backward y).val:=
      (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first _ _).mpr
        ⟨C,((cell C).backward x).property,((cell C).backward y).property,localEdge⟩
    change ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEERootedPrivateLabels labels).backward ((electionUEERootedPrivateLabels labels).forward a))
      ((electionUEERootedPrivateLabels labels).backward ((electionUEERootedPrivateLabels labels).forward b)) at old
    have original:=by simpa only [(electionUEERootedPrivateLabels labels).left_inverse] using old
    exact (election_UEE_ENTIRE_independent_SET_SEQUENCE_compiles_literal_ALL_branch_arc_UNION vertices first a b).mp original

/-- ENTIRE rooted graph/source isomorphism criterion at fixed physical
labels. Both directions cover every independent partition and branch. -/
theorem election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_IFF_independent_SET_SEQUENCE_relabeling
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets)
    (labels : LabelIso U W) :
    (∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val a b↔
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val
        ((electionUEERootedPrivateLabels labels).forward a) ((electionUEERootedPrivateLabels labels).forward b)) ↔
      ElectionUEERootedSetSequenceRelabeling first second labels :=
  ⟨election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_DERIVES_ALL_independent_SET_SEQUENCE_data vertices targets first second labels,
    election_UEE_ENTIRE_independent_SET_SEQUENCE_data_ISOMORPHISM_preserves_ALL_original_rooted_GRAPH_arcs vertices targets first second labels⟩

/-- A root-preserving graph isomorphism cannot send a private vertex
to the original root; its private image is an actual private label. -/
theorem election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE
    {U W : Type} {E : Sum Unit U→Sum Unit U→Prop} {F : Sum Unit W→Sum Unit W→Prop}
    (iso : GraphIso E F) (atRoot : iso.forward (Sum.inl ())=Sum.inl ()) (u : U) :
    ∃ w : W,iso.forward (Sum.inr u)=Sum.inr w := by
  cases found:iso.forward (Sum.inr u) with
  | inl p=>
    cases p
    have impossible:=iso_injective iso (found.trans atRoot.symm)
    cases impossible
  | inr w=>exact ⟨w,rfl⟩

/-- Every whole original rooted graph isomorphism induces the complete
private label bijection, with both inverse laws; no vertex is discarded. -/
noncomputable def electionUEERootedIsoPrivateLabels {U W : Type}
    {E : Sum Unit U→Sum Unit U→Prop} {F : Sum Unit W→Sum Unit W→Prop}
    (iso : GraphIso E F) (atRoot : iso.forward (Sum.inl ())=Sum.inl ()) : LabelIso U W where
  forward u:=Classical.choose (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso atRoot u)
  backward w:=Classical.choose (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso.symm
    ((congrArg iso.backward atRoot).symm.trans (iso.left_inverse (Sum.inl ()))) w)
  left_inverse u:=by
    have first:=Classical.choose_spec (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso atRoot u)
    have last:=Classical.choose_spec (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso.symm
      ((congrArg iso.backward atRoot).symm.trans (iso.left_inverse (Sum.inl ())))
      (Classical.choose (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso atRoot u)))
    apply Sum.inr.inj
    exact last.symm.trans ((congrArg iso.backward first).symm.trans (iso.left_inverse (Sum.inr u)))
  right_inverse w:=by
    have first:=Classical.choose_spec (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso.symm
      ((congrArg iso.backward atRoot).symm.trans (iso.left_inverse (Sum.inl ()))) w)
    have last:=Classical.choose_spec (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso atRoot
      (Classical.choose (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso.symm
        ((congrArg iso.backward atRoot).symm.trans (iso.left_inverse (Sum.inl ()))) w)))
    apply Sum.inr.inj
    exact last.symm.trans ((congrArg iso.forward first).symm.trans (iso.right_inverse (Sum.inr w)))

theorem election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX
    {U W : Type} {E : Sum Unit U→Sum Unit U→Prop} {F : Sum Unit W→Sum Unit W→Prop}
    (iso : GraphIso E F) (atRoot : iso.forward (Sum.inl ())=Sum.inl ()) (v : Sum Unit U) :
    (electionUEERootedPrivateLabels (electionUEERootedIsoPrivateLabels iso atRoot)).forward v=iso.forward v := by
  cases v with
  | inl p=>cases p;exact atRoot.symm
  | inr u=>exact (Classical.choose_spec (election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_has_private_IMAGE iso atRoot u)).symm

/-- BOTH complete isomorphism criteria use ACTUAL original rooted
graph isomorphisms on the left and independent SET/sequence data on
the right. The physical cell bijection is derived from original paths. -/
theorem election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedSetSequenceSource vertices) (second : ElectionUEEOriginalRootedSetSequenceSource targets) :
    (∃ iso : GraphIso ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward first).val
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward second).val,
      iso.forward (Sum.inl ())=Sum.inl ()) ↔
    ∃ labels : LabelIso U W,ElectionUEERootedSetSequenceRelabeling first second labels := by
  constructor
  · rintro ⟨iso,atRoot⟩
    let labels:=electionUEERootedIsoPrivateLabels iso atRoot
    refine ⟨labels,?_⟩
    apply (election_UEE_ENTIRE_original_rooted_GRAPH_ISOMORPHISM_IFF_independent_SET_SEQUENCE_relabeling
      vertices targets first second labels).mp
    intro a b
    simpa only [labels,election_UEE_ENTIRE_original_ROOT_fixing_ISOMORPHISM_private_LABELS_recover_EVERY_physical_VERTEX] using iso.edge_iff a b
  · rintro ⟨labels,compatible⟩
    let physical:=electionUEERootedPrivateLabels labels
    exact ⟨⟨physical.forward,physical.backward,physical.left_inverse,physical.right_inverse,
      election_UEE_ENTIRE_independent_SET_SEQUENCE_data_ISOMORPHISM_preserves_ALL_original_rooted_GRAPH_arcs
        vertices targets first second labels compatible⟩,rfl⟩

/-- Direct original rooted graph isomorphism classes, without an
extra selected block, source, partition or decomposition premise. -/
def electionUEEOriginalRootedIsomorphismSetoid (U : Type) : Setoid (ElectionUEEOriginalRootedGraph U) where
  r first second:=∃ iso : GraphIso first.val second.val,iso.forward (Sum.inl ())=Sum.inl ()
  iseqv:=⟨fun graph=>⟨GraphIso.refl graph.val,rfl⟩,
    (by
      rintro first second ⟨iso,fixed⟩
      exact ⟨iso.symm,(congrArg iso.backward fixed).symm.trans (iso.left_inverse (Sum.inl ()))⟩),
    (by
      rintro first second third ⟨left,leftRoot⟩ ⟨right,rightRoot⟩
      exact ⟨left.trans right,(congrArg right.forward leftRoot).trans rightRoot⟩)⟩

/-- The whole graph/source isomorphism criterion also covers EVERY
arbitrary original graph through its actual original extraction. -/
theorem election_UEE_ENTIRE_ALL_original_rooted_GRAPH_isomorphisms_IFF_extracted_independent_SET_SEQUENCE_isomorphisms
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (first : ElectionUEEOriginalRootedGraph U) (second : ElectionUEEOriginalRootedGraph W) :
    (∃ iso : GraphIso first.val second.val,iso.forward (Sum.inl ())=Sum.inl ()) ↔
    ∃ labels : LabelIso U W,ElectionUEERootedSetSequenceRelabeling
      ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward first)
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).forward second) labels := by
  let firstSource:=(electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward first
  let secondSource:=(electionUEEOriginalRootedSetSequenceGraphLabels targets).forward second
  have firstEdges:∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward firstSource).val a b↔first.val a b:=by
    intro a b
    exact Iff.of_eq (congrArg (fun g : ElectionUEEOriginalRootedGraph U=>g.val a b)
      ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).left_inverse first))
  have secondEdges:∀ a b,((electionUEEOriginalRootedSetSequenceGraphLabels targets).backward secondSource).val a b↔second.val a b:=by
    intro a b
    exact Iff.of_eq (congrArg (fun g : ElectionUEEOriginalRootedGraph W=>g.val a b)
      ((electionUEEOriginalRootedSetSequenceGraphLabels targets).left_inverse second))
  constructor
  · rintro ⟨iso,atRoot⟩
    apply (election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
      vertices targets firstSource secondSource).mp
    exact ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse,
      fun a b=>(firstEdges a b).trans ((iso.edge_iff a b).trans (secondEdges (iso.forward a) (iso.forward b)).symm)⟩,atRoot⟩
  · intro related
    obtain ⟨iso,atRoot⟩:=(election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
      vertices targets firstSource secondSource).mpr related
    exact ⟨⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse,
      fun a b=>(firstEdges a b).symm.trans ((iso.edge_iff a b).trans (secondEdges (iso.forward a) (iso.forward b)))⟩,atRoot⟩

/-- The SET source equivalence is independently stated on physical
private partitions, cell bijections and ordered-child graph data. -/
noncomputable def electionUEEIndependentRootedSetSequenceIsomorphismSetoid {U : Type} (vertices : FiniteListing U) :
    Setoid (ElectionUEEOriginalRootedSetSequenceSource vertices) where
  r first second:=∃ labels : LabelIso U U,ElectionUEERootedSetSequenceRelabeling first second labels
  iseqv:=by
    let graphs:=electionUEEOriginalRootedIsomorphismSetoid U
    have compatible:=fun first second=>
      election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
        vertices vertices first second
    refine ⟨?_,?_,?_⟩
    · intro source
      exact (compatible source source).mp (graphs.iseqv.refl _)
    · intro first second related
      exact (compatible second first).mp (graphs.iseqv.symm ((compatible first second).mpr related))
    · intro first second third left right
      exact (compatible first third).mp (graphs.iseqv.trans ((compatible first second).mpr left) ((compatible second third).mpr right))

/-- BOTH whole rooted graph/independent SET-source quotient maps,
with BOTH complete quotient roundtrips over the original physical stock. -/
noncomputable def electionUEEOriginalRootedSetSequenceIsomorphismClassLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (Quotient (electionUEEOriginalRootedIsomorphismSetoid U))
      (Quotient (electionUEEIndependentRootedSetSequenceIsomorphismSetoid vertices)) where
  forward:=Quotient.lift (fun graph=>Quotient.mk (electionUEEIndependentRootedSetSequenceIsomorphismSetoid vertices)
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward graph)) (by
    intro first second related
    apply Quotient.sound
    exact (election_UEE_ENTIRE_ALL_original_rooted_GRAPH_isomorphisms_IFF_extracted_independent_SET_SEQUENCE_isomorphisms
      vertices vertices first second).mp related)
  backward:=Quotient.lift (fun source=>Quotient.mk (electionUEEOriginalRootedIsomorphismSetoid U)
    ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source)) (by
    intro first second related
    apply Quotient.sound
    exact (election_UEE_ENTIRE_original_root_preserving_GRAPH_ISOMORPHISM_IFF_independent_SET_of_SEQUENCE_isomorphism
      vertices vertices first second).mpr related)
  left_inverse orbit:=by
    induction orbit using Quotient.inductionOn with
    | h graph=>
      exact congrArg (Quotient.mk (electionUEEOriginalRootedIsomorphismSetoid U))
        ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).left_inverse graph)
  right_inverse orbit:=by
    induction orbit using Quotient.inductionOn with
    | h source=>
      exact congrArg (Quotient.mk (electionUEEIndependentRootedSetSequenceIsomorphismSetoid vertices))
        ((electionUEEOriginalRootedSetSequenceGraphLabels vertices).right_inverse source)

/-- The complete independent SET of sequences is finite; this witness
uses the proved whole graph/source inverse, not a production evaluator. -/
noncomputable def electionUEEIndependentRootedSetSequenceSourceListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionUEEOriginalRootedSetSequenceSource vertices) :=
  listingFromCover ((electionUEEOriginalRootedGraphListing vertices).elements.map
    (electionUEEOriginalRootedSetSequenceGraphLabels vertices).forward) (by
      intro source
      exact List.mem_map.mpr ⟨(electionUEEOriginalRootedSetSequenceGraphLabels vertices).backward source,
        (electionUEEOriginalRootedGraphListing vertices).complete _,
        (electionUEEOriginalRootedSetSequenceGraphLabels vertices).right_inverse source⟩)

/-- ENTIRE original rooted UNLABELED graph class count equals the
independently defined SET of NONEMPTY child-sequence source class
count, at EVERY finite original private stock including the empty stock.
Multiset/ordinary-series regrouping is a separate mathematical obligation. -/
theorem election_UEE_ENTIRE_ALL_original_UNLABELED_ROOTED_graph_count_IS_independent_SET_SEQUENCE_source_isomorphism_class_count
    {U : Type} (vertices : FiniteListing U) :
    finiteCardinality ⟨quotientListing (electionUEEOriginalRootedGraphListing vertices)
      (electionUEEOriginalRootedIsomorphismSetoid U)⟩=
    finiteCardinality ⟨quotientListing (electionUEEIndependentRootedSetSequenceSourceListing vertices)
      (electionUEEIndependentRootedSetSequenceIsomorphismSetoid vertices)⟩ := by
  let iso:=electionUEEOriginalRootedSetSequenceIsomorphismClassLabels vertices
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

end

section
open Classical

/-- An original rooted UEE graph on a genuine finite physical stock.
The carrier is retained so classes can be compared across child fibres. -/
structure ElectionUEEFiniteRootedGraph : Type 1 where
  carrier : Type
  vertices : FiniteListing carrier
  root : carrier
  graph : carrier→carrier→Prop
  loopless : Loopless graph
  uee : ElectionOriginalUniqueEntryEdge graph

/-- Actual root-preserving graph isomorphism, independent of a source,
word, coefficient or chosen canonical physical carrier. -/
def electionUEEFiniteRootedGraphIsomorphismSetoid : Setoid ElectionUEEFiniteRootedGraph where
  r first second:=∃ iso : GraphIso first.graph second.graph,iso.forward first.root=second.root
  iseqv:=⟨fun graph=>⟨GraphIso.refl graph.graph,rfl⟩,
    (by
      rintro first second ⟨iso,atRoot⟩
      exact ⟨iso.symm,(congrArg iso.backward atRoot).symm.trans (iso.left_inverse first.root)⟩),
    (by
      rintro first second third ⟨left,leftRoot⟩ ⟨right,rightRoot⟩
      exact ⟨left.trans right,(congrArg right.forward leftRoot).trans rightRoot⟩)⟩

abbrev ElectionUEERootedChildClass := Quotient electionUEEFiniteRootedGraphIsomorphismSetoid

/-- Weight is the actual number of original vertices, including the
child root. Graph isomorphism proves this definition representative-free. -/
noncomputable def electionUEERootedChildClassWeight : ElectionUEERootedChildClass→Nat :=
  Quotient.lift (fun graph=>graph.vertices.elements.length) (by
    rintro first second ⟨iso,_⟩
    exact bijection_listing_length first.vertices second.vertices iso.forward iso.backward iso.left_inverse iso.right_inverse)

theorem election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE (atom : ElectionUEERootedChildClass) :
    0<electionUEERootedChildClassWeight atom := by
  induction atom using Quotient.inductionOn with
  | h graph=>exact finite_listing_positive graph.vertices graph.root

/-- The atom comes from the independently supplied original child
relation on its ENTIRE actual owner fibre and its real base root. -/
noncomputable def electionUEESequenceChildAtom {V : Type} (vertices : FiniteListing V) (parent : V)
    (source : ElectionUEEParentSequenceSource vertices parent) (root : {v : V//source.fst.physical.base v}) : ElectionUEERootedChildClass :=
  Quotient.mk _ {
    carrier:=ElectionBlockTreePhysicalFibre source.fst.physical root
    vertices:=subtypeListing vertices (fun v=>source.fst.physical.owner v=root)
    root:=electionBlockTreePhysicalRoot source.fst.physical root
    graph:=(source.snd.snd root).val
    loopless:=(source.snd.snd root).property.1
    uee:=(source.snd.snd root).property.2}

/-- Literal ordered word of actual rooted-child graph classes. -/
noncomputable def electionUEESequenceClassWord {V : Type} (vertices : FiniteListing V) (parent : V)
    (source : ElectionUEEParentSequenceSource vertices parent) : List ElectionUEERootedChildClass :=
  source.snd.fst.val.map (electionUEESequenceChildAtom vertices parent source)

noncomputable def electionUEESequenceNonparentPosition {V : Type} (vertices : FiniteListing V) (parent : V)
    (source : ElectionUEEParentSequenceSource vertices parent) (v : V) (different : v≠parent) : Fin source.snd.fst.val.length :=
  ⟨source.snd.fst.val.idxOf (source.fst.physical.owner v),List.idxOf_lt_length_of_mem
    ((election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS vertices parent source).2.2
      (source.fst.physical.owner v) (source.fst.parentBoundary v different))⟩

theorem election_UEE_ENTIRE_actual_nonparent_POSITION_recovers_original_OWNER
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent)
    (v : V) (different : v≠parent) :
    source.snd.fst.val[(electionUEESequenceNonparentPosition vertices parent source v different).val]=source.fst.physical.owner v :=
  List.getElem_idxOf _

abbrev ElectionUEESequencePositionedChildren {V : Type} {vertices : FiniteListing V} {parent : V}
    (source : ElectionUEEParentSequenceSource vertices parent) :=
  Sigma (fun i : Fin source.snd.fst.val.length=>ElectionBlockTreePhysicalFibre source.fst.physical source.snd.fst.val[i.val])

/-- BOTH complete physical allocation maps: every original vertex is
the parent or belongs to exactly one original ordered child stock. -/
noncomputable def electionUEESequencePhysicalPositionLabels {V : Type} (vertices : FiniteListing V) (parent : V)
    (source : ElectionUEEParentSequenceSource vertices parent) : LabelIso V (Sum Unit (ElectionUEESequencePositionedChildren source)) where
  forward v:=if same:v=parent then Sum.inl () else
    Sum.inr ⟨electionUEESequenceNonparentPosition vertices parent source v same,
      ⟨v,(election_UEE_ENTIRE_actual_nonparent_POSITION_recovers_original_OWNER vertices parent source v same).symm⟩⟩
  backward value:=match value with | .inl _=>parent | .inr point=>point.snd.val
  left_inverse v:=by
    by_cases same:v=parent
    · rw [dite_eq_left same]
      exact same.symm
    · rw [dite_eq_right same]
  right_inverse value:=by
    cases value with
    | inl p=>cases p;dsimp only;rw [dite_eq_left rfl]
    | inr point=>
      rcases point with ⟨i,v⟩
      have fresh:source.snd.fst.val[i.val]≠electionUEEParentBaseVertex source.fst:=by
        intro same
        exact (election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS vertices parent source).2.1
          (Eq.mp (congrArg (fun root=>root∈source.snd.fst.val) same) (List.getElem_mem i.isLt))
      have apart:v.val≠parent:=by
        intro same
        apply fresh
        apply Subtype.ext
        exact (congrArg Subtype.val v.property).symm.trans
          ((congrArg (fun x=>(source.fst.physical.owner x).val) same).trans
            (congrArg Subtype.val (source.fst.physical.pins (electionUEEParentBaseVertex source.fst))))
      have position:electionUEESequenceNonparentPosition vertices parent source v.val apart=i:=by
        apply Fin.ext
        change source.snd.fst.val.idxOf (source.fst.physical.owner v.val)=i.val
        rw [v.property]
        exact (election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS vertices parent source).1.idxOf_getElem i.val i.isLt
      dsimp only
      rw [dite_eq_right apart]
      apply congrArg Sum.inr
      have pairExt:∀ (i j : Fin source.snd.fst.val.length)
          (a : ElectionBlockTreePhysicalFibre source.fst.physical source.snd.fst.val[i.val])
          (b : ElectionBlockTreePhysicalFibre source.fst.physical source.snd.fst.val[j.val]),
          i=j→a.val=b.val→(⟨i,a⟩ : ElectionUEESequencePositionedChildren source)=⟨j,b⟩:=by
        intro i j a b same values
        cases same
        exact congrArg (Sigma.mk i) (Subtype.ext values)
      exact pairExt _ _ _ _ position rfl

/-- The index list gives exactly the actual directed child order. -/
theorem election_UEE_ENTIRE_actual_order_word_IS_complete_position_list
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) :
    (finListing source.snd.fst.val.length).elements.map (fun i=>source.snd.fst.val[i.val])=source.snd.fst.val := by
  apply List.ext_getElem
  · rw [List.length_map,fin_listing_length]
  · intro i left right
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

/-- The weighted word is genuinely NONEMPTY and every atom has
strictly positive size, derived from original finite child populations. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_is_NONEMPTY_with_POSITIVE_weights
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) :
    electionUEESequenceClassWord vertices parent source≠[] ∧
      ∀ atom,atom∈electionUEESequenceClassWord vertices parent source→0<electionUEERootedChildClassWeight atom := by
  refine ⟨?_,fun atom _=>election_UEE_ENTIRE_original_ROOTED_CHILD_CLASS_weight_IS_POSITIVE atom⟩
  intro empty
  have size:=congrArg List.length empty
  simp only [electionUEESequenceClassWord,List.length_map,List.length_nil] at size
  exact election_UEE_ENTIRE_independent_SEQUENCE_order_IS_NONEMPTY vertices parent source (List.length_eq_zero_iff.mp size)

/-- ALL original nonparent vertices, exactly once: the sum of actual
rooted-child class weights is the full private stock size. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_total_WEIGHT_IS_ENTIRE_original_private_POPULATION
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) :
    (electionUEESequenceClassWord vertices parent source |>.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length := by
  let children:=sigmaListing (finListing source.snd.fst.val.length)
    (fun i=>subtypeListing vertices (fun v=>source.fst.physical.owner v=source.snd.fst.val[i.val]))
  let iso:=electionUEESequencePhysicalPositionLabels vertices parent source
  have count:=bijection_listing_length vertices (sumListing unitListing children) iso.forward iso.backward iso.left_inverse iso.right_inverse
  have words:=congrArg (fun roots=>(roots.map (fun root=>(subtypeListing vertices
      (fun v=>source.fst.physical.owner v=root)).elements.length)).sum)
    (election_UEE_ENTIRE_actual_order_word_IS_complete_position_list vertices parent source)
  simp only [List.map_map] at words
  simp only [electionUEESequenceClassWord,List.map_map]
  change ((source.snd.fst.val.map (fun root=>(subtypeListing vertices
    (fun v=>source.fst.physical.owner v=root)).elements.length)).sum+1)=vertices.elements.length
  simp only [sumListing,List.length_append,List.length_map,unitListing,List.length_cons,List.length_nil] at count
  have childCount:=listSigma_length (finListing source.snd.fst.val.length).elements
    (fun i=>(subtypeListing vertices (fun v=>source.fst.physical.owner v=source.snd.fst.val[i.val])).elements)
  change children.elements.length=_ at childCount
  exact (congrArg (fun n=>n+1) words.symm).trans
    ((Nat.add_comm _ 1).trans (count.trans (congrArg (fun n=>1+n) childCount)).symm)

/-- An independently stated sequence-source isomorphism preserves the
actual rooted child graph class at every ordered position. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_isomorphism_preserves_ENTIRE_weighted_CHILD_CLASS_word
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (labels : LabelIso V W) (compatible : ElectionUEEParentSequenceRelabeling first second labels) :
    electionUEESequenceClassWord vertices parent first=electionUEESequenceClassWord targets targetParent second := by
  let base:=electionUEEParentSequenceBaseLabels first second labels compatible.bases
  have atoms:∀ root,electionUEESequenceChildAtom vertices parent first root=
      electionUEESequenceChildAtom targets targetParent second (base.forward root):=by
    intro root
    apply Quotient.sound
    let child:=electionUEEParentSequenceChildLabels first second labels compatible.bases compatible.owners root
    exact ⟨⟨child.forward,child.backward,child.left_inverse,child.right_inverse,compatible.children root⟩,Subtype.ext rfl⟩
  change first.snd.fst.val.map _=second.snd.fst.val.map _
  calc
    _=first.snd.fst.val.map (fun root=>electionUEESequenceChildAtom targets targetParent second (base.forward root)):=
      List.map_congr_left (fun root _=>atoms root)
    _=(first.snd.fst.val.map base.forward).map (electionUEESequenceChildAtom targets targetParent second):=by rw [List.map_map];rfl
    _=_:=congrArg (List.map (electionUEESequenceChildAtom targets targetParent second)) compatible.order

/-- Literal word relations commute with ANY injective physical
embedding, including embeddings of the actual base into the whole stock. -/
theorem election_UEE_ENTIRE_actual_WORD_relation_commutes_WITH_injective_physical_embedding
    {V W : Type} (map : V→W) (injective : ∀ a b,map a=map b→a=b) (word : List V) (root a b : V) :
    wordRelation word root a b↔wordRelation (word.map map) (map root) (map a) (map b) := by
  induction word with
  | nil=>exact Iff.rfl
  | cons first rest ih=>
    have head:(rest.map map).headD (map root)=map (rest.headD root):=by cases rest <;> rfl
    change ((a=first ∧ b=rest.headD root) ∨ wordRelation rest root a b)↔
      ((map a=map first ∧ map b=(rest.map map).headD (map root)) ∨ wordRelation (rest.map map) (map root) (map a) (map b))
    rw [head]
    exact or_congr (and_congr ⟨congrArg map,injective _ _⟩ ⟨congrArg map,injective _ _⟩) ih

noncomputable def electionUEESequencePhysicalBaseWord {V : Type} {vertices : FiniteListing V} {parent : V}
    (source : ElectionUEEParentSequenceSource vertices parent) : List V := parent::source.snd.fst.val.map Subtype.val

/-- The actual base graph is EXACTLY its directed word relation on
original physical vertices, with the parent closing the cycle. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_base_arc_IFF_original_physical_WORD_arc
    {V : Type} (vertices : FiniteListing V) (parent : V) (source : ElectionUEEParentSequenceSource vertices parent) (a b : V) :
    (∃ (ha : source.fst.physical.base a) (hb : source.fst.physical.base b),
      cycleOrderRelation (subtypeListing vertices source.fst.physical.base) (electionUEEParentBaseVertex source.fst)
        source.snd.fst ⟨a,ha⟩ ⟨b,hb⟩) ↔ wordRelation (electionUEESequencePhysicalBaseWord source) parent a b := by
  have mapped:=fun (x y : {v : V//source.fst.physical.base v})=>
    election_UEE_ENTIRE_actual_WORD_relation_commutes_WITH_injective_physical_embedding Subtype.val
      (fun a b same=>Subtype.ext same) (electionUEEParentBaseVertex source.fst::source.snd.fst.val)
      (electionUEEParentBaseVertex source.fst) x y
  have inBase:∀ v,v∈(parent::source.snd.fst.val.map Subtype.val)→source.fst.physical.base v:=by
    intro v member
    rcases List.mem_cons.mp member with same|member
    · exact same.symm ▸ source.fst.parentMember
    · obtain ⟨root,_,same⟩:=List.mem_map.mp member
      exact same ▸ root.property
  constructor
  · rintro ⟨ha,hb,edge⟩
    exact (mapped ⟨a,ha⟩ ⟨b,hb⟩).mp edge
  · intro edge
    have first:=inBase a (word_relation_source_mem edge)
    have last:=word_relation_target_mem edge
    have bBase:source.fst.physical.base b:=by
      rcases List.mem_append.mp last with member|member
      · exact inBase b (List.mem_cons.mpr (Or.inr member))
      · exact (List.mem_singleton.mp member).symm ▸ source.fst.parentMember
    exact ⟨first,bBase,(mapped ⟨a,first⟩ ⟨b,bBase⟩).mpr edge⟩

/-- Each directed word arc maps through an arbitrary physical map. -/
theorem election_UEE_ENTIRE_actual_directed_WORD_arc_MAP
    {V W : Type} (map : V→W) (word : List V) (root a b : V)
    (edge : wordRelation word root a b) : wordRelation (word.map map) (map root) (map a) (map b) := by
  induction word with
  | nil=>exact False.elim edge
  | cons first rest ih=>
    rcases edge with head|tail
    · apply Or.inl
      refine ⟨congrArg map head.1,?_⟩
      have headMap:(rest.map map).headD (map root)=map (rest.headD root):=by cases rest <;> rfl
      exact (congrArg map head.2).trans headMap.symm
    · exact Or.inr (ih tail)

/-- Sufficient whole-graph arc preservation follows from actual base
word transport and maps on EVERY complete nonparent child. Parent-child
arcs are empty by the original singleton-fibre theorem. -/
theorem election_UEE_ENTIRE_independent_SEQUENCE_ALL_graph_arcs_map_FROM_actual_WORD_and_complete_CHILD_maps
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (map : V→W) (atRoot : map parent=targetParent)
    (words : (electionUEESequencePhysicalBaseWord first).map map=electionUEESequencePhysicalBaseWord second)
    (children : ∀ (root : {v : V//first.fst.physical.base v}),root∈first.snd.fst.val→
      ∀ (a b : ElectionBlockTreePhysicalFibre first.fst.physical root),(first.snd.snd root).val a b→
      ∃ (other : {w : W//second.fst.physical.base w})
        (ha : second.fst.physical.owner (map a.val)=other) (hb : second.fst.physical.owner (map b.val)=other),
        (second.snd.snd other).val ⟨map a.val,ha⟩ ⟨map b.val,hb⟩) :
    ∀ a b,((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val a b→
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val (map a) (map b) := by
  intro a b edge
  rcases (election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs vertices parent first a b).mp edge with
    base|⟨root,ha,hb,edge⟩
  · have old:=(election_UEE_ENTIRE_independent_SEQUENCE_base_arc_IFF_original_physical_WORD_arc vertices parent first a b).mp base
    have moved:=election_UEE_ENTIRE_actual_directed_WORD_arc_MAP map (electionUEESequencePhysicalBaseWord first) parent a b old
    have movedWord:=Eq.mp (congrArg (fun word=>wordRelation word (map parent) (map a) (map b)) words) moved
    have actual:=Eq.mp (congrArg (fun root=>wordRelation (electionUEESequencePhysicalBaseWord second) root (map a) (map b)) atRoot) movedWord
    exact (election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs targets targetParent second (map a) (map b)).mpr
      (Or.inl ((election_UEE_ENTIRE_independent_SEQUENCE_base_arc_IFF_original_physical_WORD_arc targets targetParent second _ _).mpr actual))
  · by_cases atParent:root=electionUEEParentBaseVertex first.fst
    · cases atParent
      exact False.elim (election_UEE_ENTIRE_independent_SEQUENCE_parent_CHILD_graph_HAS_NO_arcs vertices parent first ⟨a,ha⟩ ⟨b,hb⟩ edge)
    · have different:root.val≠parent:=fun same=>atParent (Subtype.ext same)
      have present:=(election_UEE_ENTIRE_independent_SEQUENCE_order_HAS_all_distinct_nonparent_ROOTS vertices parent first).2.2 root different
      exact (election_UEE_ENTIRE_independent_SEQUENCE_compiles_EXACT_ordered_CYCLE_and_ALL_original_CHILD_arcs targets targetParent second _ _).mpr
        (Or.inr (children root present ⟨a,ha⟩ ⟨b,hb⟩ edge))

/-- A typed family of actual complete child graph isomorphisms at
corresponding ordered positions, retaining each actual physical root. -/
structure ElectionUEESequencePositionIsomorphisms {V W : Type} {vertices : FiniteListing V} {targets : FiniteListing W}
    {parent : V} {targetParent : W} (first : ElectionUEEParentSequenceSource vertices parent)
    (second : ElectionUEEParentSequenceSource targets targetParent) (length : first.snd.fst.val.length=second.snd.fst.val.length) where
  child : ∀ i : Fin first.snd.fst.val.length,
    GraphIso (first.snd.snd first.snd.fst.val[i.val]).val (second.snd.snd second.snd.fst.val[(Fin.cast length i).val]).val
  roots : ∀ i : Fin first.snd.fst.val.length,
    (child i).forward (electionBlockTreePhysicalRoot first.fst.physical first.snd.fst.val[i.val])=
      electionBlockTreePhysicalRoot second.fst.physical second.snd.fst.val[(Fin.cast length i).val]

/-- Equality of actual rooted-child classes supplies all positionwise
physical graph isomorphisms, rather than assuming a global grammar. -/
theorem election_UEE_ENTIRE_equal_CLASS_words_supply_ALL_actual_POSITION_child_ISOMORPHISMS
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (sameWord : electionUEESequenceClassWord vertices parent first=electionUEESequenceClassWord targets targetParent second) :
    ∃ length : first.snd.fst.val.length=second.snd.fst.val.length,Nonempty (ElectionUEESequencePositionIsomorphisms first second length) := by
  have length:first.snd.fst.val.length=second.snd.fst.val.length:=by
    have h:=congrArg List.length sameWord
    simpa only [electionUEESequenceClassWord,List.length_map] using h
  let indices:=finLabelIso length
  let leftFibre:=fun i : Fin first.snd.fst.val.length=>ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]
  let rightFibre:=fun j : Fin second.snd.fst.val.length=>ElectionBlockTreePhysicalFibre second.fst.physical second.snd.fst.val[j.val]
  have pairs:∀ i : Fin first.snd.fst.val.length,
      ∃ iso : GraphIso (first.snd.snd first.snd.fst.val[i.val]).val
          (second.snd.snd second.snd.fst.val[(indices.forward i).val]).val,
        iso.forward (electionBlockTreePhysicalRoot first.fst.physical first.snd.fst.val[i.val])=
          electionBlockTreePhysicalRoot second.fst.physical second.snd.fst.val[(indices.forward i).val]:=by
    intro i
    have found:=congrArg (fun word : List ElectionUEERootedChildClass=>word[i.val]?) sameWord
    have leftBound:i.val<(electionUEESequenceClassWord vertices parent first).length:=by
      simpa only [electionUEESequenceClassWord,List.length_map] using i.isLt
    have rightBound:i.val<(electionUEESequenceClassWord targets targetParent second).length:=by
      simpa only [electionUEESequenceClassWord,List.length_map,←length] using i.isLt
    rw [List.getElem?_eq_getElem leftBound,List.getElem?_eq_getElem rightBound] at found
    have atomSame:=Option.some.inj found
    simp only [electionUEESequenceClassWord,List.getElem_map] at atomSame
    exact Quotient.exact atomSame
  exact ⟨length,⟨{child:=fun i=>Classical.choose (pairs i),roots:=fun i=>Classical.choose_spec (pairs i)}⟩⟩

/-- Complete physical gluing interface: one actual label bijection,
its parent, and the ENTIRE independently specified map on every child. -/
structure ElectionUEESequencePhysicalGluing {V W : Type} {vertices : FiniteListing V} {targets : FiniteListing W}
    {parent : V} {targetParent : W} (first : ElectionUEEParentSequenceSource vertices parent)
    (second : ElectionUEEParentSequenceSource targets targetParent) (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length) where
  labels : LabelIso V W
  parent_fixed : labels.forward parent=targetParent
  children_forward : ∀ (i : Fin first.snd.fst.val.length)
    (a : ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]),
    labels.forward a.val=((children.child i).forward a).val

/-- Construct BOTH global physical allocation maps from ALL supplied
positionwise child isomorphisms and the actual independent owner stocks. -/
noncomputable def electionUEESequenceGluePhysicalLabels
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length) : ElectionUEESequencePhysicalGluing first second length children := by
  let indices:=finLabelIso length
  let leftFibre:=fun i : Fin first.snd.fst.val.length=>ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]
  let rightFibre:=fun j : Fin second.snd.fst.val.length=>ElectionBlockTreePhysicalFibre second.fst.physical second.snd.fst.val[j.val]
  let child:=children.child
  have childRoot:=children.roots
  let fibreLabels:=fun i : Fin first.snd.fst.val.length=>(
    {forward:=(child i).forward,backward:=(child i).backward,left_inverse:=(child i).left_inverse,
      right_inverse:=(child i).right_inverse} : LabelIso (leftFibre i) (rightFibre (indices.forward i)))
  let points:LabelIso (ElectionUEESequencePositionedChildren first) (ElectionUEESequencePositionedChildren second):=
    (sigmaFiberwiseLabels leftFibre (fun i=>rightFibre (indices.forward i)) fibreLabels).trans
      (dependentSigmaReindexLabels indices rightFibre)
  let leftPositions:=electionUEESequencePhysicalPositionLabels vertices parent first
  let rightPositions:=electionUEESequencePhysicalPositionLabels targets targetParent second
  let labels:=leftPositions.trans ((electionUEERootedPrivateLabels points).trans rightPositions.symm)
  have mapChild:∀ (i : Fin first.snd.fst.val.length) (a : leftFibre i),labels.forward a.val=((child i).forward a).val:=by
    intro i a
    have coordinate:leftPositions.forward a.val=Sum.inr ⟨i,a⟩:=leftPositions.right_inverse (Sum.inr ⟨i,a⟩)
    change rightPositions.backward ((electionUEERootedPrivateLabels points).forward (leftPositions.forward a.val))=_
    rw [coordinate]
    rfl
  have atRoot:labels.forward parent=targetParent:=by
    have coordinate:leftPositions.forward parent=Sum.inl ():=leftPositions.right_inverse (Sum.inl ())
    change rightPositions.backward ((electionUEERootedPrivateLabels points).forward (leftPositions.forward parent))=_
    rw [coordinate]
    rfl
  exact ⟨labels,atRoot,mapChild⟩

/-- The physical gluing transports the ENTIRE directed base word. -/
theorem election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_complete_directed_BASE_WORD
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length)
    (physical : ElectionUEESequencePhysicalGluing first second length children) :
    (electionUEESequencePhysicalBaseWord first).map physical.labels.forward=electionUEESequencePhysicalBaseWord second := by
  let indices:=finLabelIso length
  let leftFibre:=fun i : Fin first.snd.fst.val.length=>ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]
  let rightFibre:=fun j : Fin second.snd.fst.val.length=>ElectionBlockTreePhysicalFibre second.fst.physical second.snd.fst.val[j.val]
  let child:=children.child
  have childRoot:=children.roots
  let labels:=physical.labels
  have mapChild:=physical.children_forward
  have atRoot:=physical.parent_fixed
  have roots:∀ i : Fin first.snd.fst.val.length,labels.forward first.snd.fst.val[i.val].val=
      second.snd.fst.val[(indices.forward i).val].val:=by
    intro i
    exact (mapChild i (electionBlockTreePhysicalRoot first.fst.physical first.snd.fst.val[i.val])).trans
      (congrArg Subtype.val (childRoot i))
  have mapWord:(electionUEESequencePhysicalBaseWord first).map labels.forward=electionUEESequencePhysicalBaseWord second:=by
    have rest:(first.snd.fst.val.map Subtype.val).map labels.forward=second.snd.fst.val.map Subtype.val:=by
      apply List.ext_getElem
      · simp only [List.length_map,length]
      · intro i left right
        have bound:i<first.snd.fst.val.length:=by simpa only [List.length_map] using left
        have actual:=roots ⟨i,bound⟩
        simpa only [List.getElem_map,indices,finLabelIso,Fin.val_cast] using actual
    change labels.forward parent::(first.snd.fst.val.map Subtype.val).map labels.forward=targetParent::second.snd.fst.val.map Subtype.val
    rw [atRoot,rest]
  exact mapWord

/-- Every original nonparent child arc maps through the complete
independently supplied physical gluing. -/
theorem election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_ALL_forward_CHILD_arcs
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length)
    (physical : ElectionUEESequencePhysicalGluing first second length children) :
∀ (root : {v : V//first.fst.physical.base v}),root∈first.snd.fst.val→
      ∀ (a b : ElectionBlockTreePhysicalFibre first.fst.physical root),(first.snd.snd root).val a b→
      ∃ (other : {w : W//second.fst.physical.base w})
        (ha : second.fst.physical.owner (physical.labels.forward a.val)=other) (hb : second.fst.physical.owner (physical.labels.forward b.val)=other),
        (second.snd.snd other).val ⟨physical.labels.forward a.val,ha⟩ ⟨physical.labels.forward b.val,hb⟩ := by
  let indices:=finLabelIso length
  let leftFibre:=fun i : Fin first.snd.fst.val.length=>ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]
  let rightFibre:=fun j : Fin second.snd.fst.val.length=>ElectionBlockTreePhysicalFibre second.fst.physical second.snd.fst.val[j.val]
  let child:=children.child
  have childRoot:=children.roots
  let labels:=physical.labels
  have mapChild:=physical.children_forward
  have atRoot:=physical.parent_fixed
  intro root member
  obtain ⟨i,rfl⟩ : ∃ i : Fin first.snd.fst.val.length,first.snd.fst.val[i.val]=root:=
    ⟨⟨first.snd.fst.val.idxOf root,List.idxOf_lt_length_of_mem member⟩,List.getElem_idxOf _⟩
  intro a b edge
  have ha:second.fst.physical.owner (labels.forward a.val)=second.snd.fst.val[(indices.forward i).val]:=by
    rw [mapChild i a]
    exact ((child i).forward a).property
  have hb:second.fst.physical.owner (labels.forward b.val)=second.snd.fst.val[(indices.forward i).val]:=by
    rw [mapChild i b]
    exact ((child i).forward b).property
  have aa:(⟨labels.forward a.val,ha⟩ : rightFibre (indices.forward i))=(child i).forward a:=Subtype.ext (mapChild i a)
  have bb:(⟨labels.forward b.val,hb⟩ : rightFibre (indices.forward i))=(child i).forward b:=Subtype.ext (mapChild i b)
  exact ⟨_,ha,hb,((congrArg (fun x=>(second.snd.snd second.snd.fst.val[(indices.forward i).val]).val x ⟨labels.forward b.val,hb⟩) aa).trans
    (congrArg ((second.snd.snd second.snd.fst.val[(indices.forward i).val]).val ((child i).forward a)) bb)).mpr (((child i).edge_iff a b).mp edge)⟩

/-- Every target nonparent child arc returns through the SAME whole
physical inverse and supplied child graph isomorphisms. -/
theorem election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_ALL_backward_CHILD_arcs
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length)
    (physical : ElectionUEESequencePhysicalGluing first second length children) :
∀ (root : {w : W//second.fst.physical.base w}),root∈second.snd.fst.val→
      ∀ (a b : ElectionBlockTreePhysicalFibre second.fst.physical root),(second.snd.snd root).val a b→
      ∃ (other : {v : V//first.fst.physical.base v})
        (ha : first.fst.physical.owner (physical.labels.backward a.val)=other) (hb : first.fst.physical.owner (physical.labels.backward b.val)=other),
        (first.snd.snd other).val ⟨physical.labels.backward a.val,ha⟩ ⟨physical.labels.backward b.val,hb⟩ := by
  let indices:=finLabelIso length
  let leftFibre:=fun i : Fin first.snd.fst.val.length=>ElectionBlockTreePhysicalFibre first.fst.physical first.snd.fst.val[i.val]
  let rightFibre:=fun j : Fin second.snd.fst.val.length=>ElectionBlockTreePhysicalFibre second.fst.physical second.snd.fst.val[j.val]
  let child:=children.child
  have childRoot:=children.roots
  let labels:=physical.labels
  have mapChild:=physical.children_forward
  have atRoot:=physical.parent_fixed
  have backChild:∀ (i : Fin first.snd.fst.val.length) (b : rightFibre (indices.forward i)),
      labels.backward b.val=((child i).backward b).val:=by
    intro i b
    apply label_iso_injective labels
    exact (labels.right_inverse b.val).trans
      ((mapChild i ((child i).backward b)).trans (congrArg Subtype.val ((child i).right_inverse b))).symm
  intro root member
  obtain ⟨j,rfl⟩ : ∃ j : Fin second.snd.fst.val.length,second.snd.fst.val[j.val]=root:=
    ⟨⟨second.snd.fst.val.idxOf root,List.idxOf_lt_length_of_mem member⟩,List.getElem_idxOf _⟩
  obtain ⟨i,rfl⟩ : ∃ i,indices.forward i=j:=⟨indices.backward j,indices.right_inverse j⟩
  intro a b edge
  have ha:first.fst.physical.owner (labels.backward a.val)=first.snd.fst.val[i.val]:=by
    rw [backChild i a]
    exact ((child i).backward a).property
  have hb:first.fst.physical.owner (labels.backward b.val)=first.snd.fst.val[i.val]:=by
    rw [backChild i b]
    exact ((child i).backward b).property
  have aa:(⟨labels.backward a.val,ha⟩ : leftFibre i)=(child i).backward a:=Subtype.ext (backChild i a)
  have bb:(⟨labels.backward b.val,hb⟩ : leftFibre i)=(child i).backward b:=Subtype.ext (backChild i b)
  exact ⟨_,ha,hb,((congrArg (fun x=>(first.snd.snd first.snd.fst.val[i.val]).val x ⟨labels.backward b.val,hb⟩) aa).trans
    (congrArg ((first.snd.snd first.snd.fst.val[i.val]).val ((child i).backward a)) bb)).mpr (((child i).symm.edge_iff a b).mp edge)⟩

/-- The complete physical gluing preserves EVERY original branch
arc in BOTH directions, on the complete original domain. -/
theorem election_UEE_ENTIRE_actual_PHYSICAL_gluing_IS_WHOLE_original_BRANCH_graph_ISOMORPHISM
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length)
    (physical : ElectionUEESequencePhysicalGluing first second length children) :
    ∃ iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val,iso.forward parent=targetParent := by
  let labels:=physical.labels
  have atRoot:=physical.parent_fixed
  have mapWord:=election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_complete_directed_BASE_WORD
    vertices targets parent targetParent first second length children physical
  have backWord:(electionUEESequencePhysicalBaseWord second).map labels.backward=electionUEESequencePhysicalBaseWord first:=by
    calc
      _=((electionUEESequencePhysicalBaseWord first).map labels.forward).map labels.backward:=congrArg (List.map labels.backward) mapWord.symm
      _=_:=by
        rw [List.map_map]
        apply List.ext_getElem
        · exact List.length_map _
        · intro i _ _
          simp only [List.getElem_map,Function.comp_apply,labels.left_inverse]
  have forwardChildren:=election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_ALL_forward_CHILD_arcs
    vertices targets parent targetParent first second length children physical
  have backwardChildren:=election_UEE_ENTIRE_actual_PHYSICAL_gluing_preserves_ALL_backward_CHILD_arcs
    vertices targets parent targetParent first second length children physical
  have forward:=election_UEE_ENTIRE_independent_SEQUENCE_ALL_graph_arcs_map_FROM_actual_WORD_and_complete_CHILD_maps
    vertices targets parent targetParent first second labels.forward atRoot mapWord forwardChildren
  have backward:=election_UEE_ENTIRE_independent_SEQUENCE_ALL_graph_arcs_map_FROM_actual_WORD_and_complete_CHILD_maps
    targets vertices targetParent parent second first labels.backward
    ((congrArg labels.backward atRoot).symm.trans (labels.left_inverse parent)) backWord backwardChildren
  refine ⟨⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩,atRoot⟩
  intro a b
  constructor
  · exact forward a b
  · intro edge
    have old:=backward (labels.forward a) (labels.forward b) edge
    simpa only [labels.left_inverse] using old

/-- ALL supplied actual child isomorphisms glue to ONE whole
original branch graph isomorphism, with the original parent and arcs. -/
theorem election_UEE_ENTIRE_ALL_actual_POSITION_child_ISOMORPHISMS_glue_TO_WHOLE_original_BRANCH_graph
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (length : first.snd.fst.val.length=second.snd.fst.val.length)
    (children : ElectionUEESequencePositionIsomorphisms first second length) :
    ∃ iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val,iso.forward parent=targetParent :=
  election_UEE_ENTIRE_actual_PHYSICAL_gluing_IS_WHOLE_original_BRANCH_graph_ISOMORPHISM
    vertices targets parent targetParent first second length children
    (electionUEESequenceGluePhysicalLabels vertices targets parent targetParent first second length children)

/-- Equal independent weighted child-class words derive the complete
original root-preserving branch graph isomorphism. -/
theorem election_UEE_ENTIRE_equal_weighted_CHILD_CLASS_words_DERIVE_original_WHOLE_BRANCH_graph_ISOMORPHISM
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent)
    (sameWord : electionUEESequenceClassWord vertices parent first=electionUEESequenceClassWord targets targetParent second) :
    ∃ iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val,iso.forward parent=targetParent := by
  obtain ⟨length,⟨children⟩⟩:=election_UEE_ENTIRE_equal_CLASS_words_supply_ALL_actual_POSITION_child_ISOMORPHISMS
    vertices targets parent targetParent first second sameWord
  exact election_UEE_ENTIRE_ALL_actual_POSITION_child_ISOMORPHISMS_glue_TO_WHOLE_original_BRANCH_graph
    vertices targets parent targetParent first second length children

/-- COMPLETE class invariant: equality of the independent ordered
rooted-child class words is EXACTLY original root-preserving branch
graph isomorphism, at arbitrary finite original physical stocks. -/
theorem election_UEE_ENTIRE_original_BRANCH_GRAPH_isomorphism_IFF_equal_independent_weighted_CHILD_CLASS_words
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEParentSequenceSource vertices parent) (second : ElectionUEEParentSequenceSource targets targetParent) :
    (∃ iso : GraphIso ((electionUEEOriginalBranchSequenceLabels vertices parent).backward first).val
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).backward second).val,iso.forward parent=targetParent) ↔
      electionUEESequenceClassWord vertices parent first=electionUEESequenceClassWord targets targetParent second := by
  constructor
  · intro isomorphic
    obtain ⟨labels,compatible⟩:=(election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
      vertices targets parent targetParent first second).mp isomorphic
    exact election_UEE_ENTIRE_independent_SEQUENCE_isomorphism_preserves_ENTIRE_weighted_CHILD_CLASS_word
      vertices targets parent targetParent first second labels compatible
  · exact election_UEE_ENTIRE_equal_weighted_CHILD_CLASS_words_DERIVE_original_WHOLE_BRANCH_graph_ISOMORPHISM
      vertices targets parent targetParent first second

/-- The actual original graph determines its complete independent
weighted word through the proved original branch extraction. -/
noncomputable def electionUEEOriginalBranchClassWord {V : Type} (vertices : FiniteListing V) (parent : V)
    (graph : ElectionUEEOriginalRootBranchGraph V parent) : List ElectionUEERootedChildClass :=
  electionUEESequenceClassWord vertices parent ((electionUEEOriginalBranchSequenceLabels vertices parent).forward graph)

/-- COMPLETE weighted word classification for ALL direct original
branch graphs; no source, block, word or grammar is an input premise. -/
theorem election_UEE_ENTIRE_ALL_original_BRANCH_graph_ISOMORPHISM_IFF_actual_weighted_CHILD_CLASS_WORD_equality
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) (parent : V) (targetParent : W)
    (first : ElectionUEEOriginalRootBranchGraph V parent) (second : ElectionUEEOriginalRootBranchGraph W targetParent) :
    (∃ iso : GraphIso first.val second.val,iso.forward parent=targetParent) ↔
      electionUEEOriginalBranchClassWord vertices parent first=electionUEEOriginalBranchClassWord targets targetParent second := by
  constructor
  · intro isomorphic
    obtain ⟨labels,compatible⟩:=(election_UEE_ENTIRE_ALL_original_BRANCH_isomorphisms_IFF_extracted_independent_SEQUENCE_isomorphisms
      vertices targets parent targetParent first second).mp isomorphic
    exact election_UEE_ENTIRE_independent_SEQUENCE_isomorphism_preserves_ENTIRE_weighted_CHILD_CLASS_word
      vertices targets parent targetParent _ _ labels compatible
  · intro sameWord
    have isomorphic:=election_UEE_ENTIRE_equal_weighted_CHILD_CLASS_words_DERIVE_original_WHOLE_BRANCH_graph_ISOMORPHISM
      vertices targets parent targetParent
      ((electionUEEOriginalBranchSequenceLabels vertices parent).forward first)
      ((electionUEEOriginalBranchSequenceLabels targets targetParent).forward second) sameWord
    have compatible:=(election_UEE_ENTIRE_original_BRANCH_graph_ISOMORPHISM_IFF_independent_ordered_CHILD_SEQUENCE_isomorphism
      vertices targets parent targetParent _ _).mp isomorphic
    exact (election_UEE_ENTIRE_ALL_original_BRANCH_isomorphisms_IFF_extracted_independent_SEQUENCE_isomorphisms
      vertices targets parent targetParent first second).mpr compatible

/-- Every original branch has a genuinely NONEMPTY weighted word and
its atoms account for EXACTLY the entire original private stock. -/
theorem election_UEE_ENTIRE_ALL_original_BRANCH_class_WORD_is_NONEMPTY_and_has_EXACT_original_POPULATION
    {V : Type} (vertices : FiniteListing V) (parent : V) (graph : ElectionUEEOriginalRootBranchGraph V parent) :
    electionUEEOriginalBranchClassWord vertices parent graph≠[] ∧
      ((electionUEEOriginalBranchClassWord vertices parent graph).map electionUEERootedChildClassWeight).sum+1=vertices.elements.length :=
  ⟨(election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_is_NONEMPTY_with_POSITIVE_weights vertices parent
      ((electionUEEOriginalBranchSequenceLabels vertices parent).forward graph)).1,
    election_UEE_ENTIRE_independent_SEQUENCE_class_WORD_total_WEIGHT_IS_ENTIRE_original_private_POPULATION vertices parent
      ((electionUEEOriginalBranchSequenceLabels vertices parent).forward graph)⟩

/-- The original graph class has a well-defined complete weighted word.
Surjectivity onto ALL weight-valid words is a separate remaining theorem,
not supplied by this definition or used as a counting hypothesis. -/
noncomputable def electionUEEOriginalBranchWeightedWordCode {V : Type} (vertices : FiniteListing V) (parent : V) :
    Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent)→
      {word : List ElectionUEERootedChildClass//word≠[] ∧
        (word.map electionUEERootedChildClassWeight).sum+1=vertices.elements.length} :=
  Quotient.lift (fun graph=>⟨electionUEEOriginalBranchClassWord vertices parent graph,
    election_UEE_ENTIRE_ALL_original_BRANCH_class_WORD_is_NONEMPTY_and_has_EXACT_original_POPULATION vertices parent graph⟩)
    (by
      intro first second related
      apply Subtype.ext
      exact (election_UEE_ENTIRE_ALL_original_BRANCH_graph_ISOMORPHISM_IFF_actual_weighted_CHILD_CLASS_WORD_equality
        vertices vertices parent parent first second).mp related)

/-- The word loses NO original graph class: equality of codes implies
actual root-preserving graph isomorphism, at EVERY original finite stock. -/
theorem election_UEE_ENTIRE_original_BRANCH_CLASS_weighted_WORD_code_IS_INJECTIVE
    {V : Type} (vertices : FiniteListing V) (parent : V)
    (first second : Quotient (electionUEEOriginalBranchIsomorphismSetoid V parent))
    (same : electionUEEOriginalBranchWeightedWordCode vertices parent first=
      electionUEEOriginalBranchWeightedWordCode vertices parent second) : first=second := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction second using Quotient.inductionOn with
    | h second=>
      apply Quotient.sound
      exact (election_UEE_ENTIRE_ALL_original_BRANCH_graph_ISOMORPHISM_IFF_actual_weighted_CHILD_CLASS_WORD_equality
        vertices vertices parent parent first second).mpr (congrArg Subtype.val same)

end

section
open Classical

/-- Original UEE is preserved by arbitrary actual finite graph
isomorphisms; no source grammar or marked decomposition is assumed. -/
theorem election_UEE_ENTIRE_original_condition_preserved_BY_actual_finite_GRAPH_ISOMORPHISM
    {V W : Type} (vertices : FiniteListing V) (targets : FiniteListing W) {E : V→V→Prop} {F : W→W→Prop}
    (iso : GraphIso E F) (loopless : Loopless E) (valid : ElectionOriginalUniqueEntryEdge E) :
    ElectionOriginalUniqueEntryEdge F :=
  election_UEE_ENTIRE_original_condition_INHERITED_by_ALL_STRONG_injective_physical_SUBGRAPHS targets vertices valid loopless
    (graph_iso_strong iso valid.1) iso.backward (fun _ _ same=>iso_injective iso.symm same)
    (fun a b edge=>(iso.symm.edge_iff a b).mp edge)

/-- Independent canonical stocks: one parent atom and every COMPLETE
actual supplied rooted child graph. No whole branch graph is stored. -/
def electionUEEWordTagGraph {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) : Sum Unit (Fin n)→ElectionUEEFiniteRootedGraph
  | .inl _=>{
      carrier:=Unit
      vertices:=unitListing
      root:=()
      graph:=fun _ _=>False
      loopless:=fun _ h=>h
      uee:=election_UEE_ENTIRE_original_loopless_SINGLETON_is_ACCEPTED}
  | .inr i=>data i

abbrev ElectionUEEWordStock {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) :=
  Sigma (fun tag : Sum Unit (Fin n)=>(electionUEEWordTagGraph data tag).carrier)

def electionUEEWordParent {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) : ElectionUEEWordStock data := ⟨Sum.inl (),()⟩

noncomputable def electionUEEWordStockListing {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) : FiniteListing (ElectionUEEWordStock data) :=
  sigmaListing (sumListing unitListing (finListing n)) (fun tag=>(electionUEEWordTagGraph data tag).vertices)

/-- Actual independent owner allocation, with precisely one genuine
root per supplied stock; base membership is equality to that root. -/
def electionUEEWordPhysicalFrame {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) : ElectionBlockTreePhysicalFrame (ElectionUEEWordStock data) where
  base v:=v.snd=(electionUEEWordTagGraph data v.fst).root
  owner v:=⟨⟨v.fst,(electionUEEWordTagGraph data v.fst).root⟩,rfl⟩
  pins b:=Subtype.ext (Sigma.ext rfl (heq_of_eq b.property.symm))

def electionUEEWordBaseLabels {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph) :
    LabelIso {v : ElectionUEEWordStock data//(electionUEEWordPhysicalFrame data).base v} (Sum Unit (Fin n)) where
  forward root:=root.val.fst
  backward tag:=⟨⟨tag,(electionUEEWordTagGraph data tag).root⟩,rfl⟩
  left_inverse root:=Subtype.ext (Sigma.ext rfl (heq_of_eq root.property.symm))
  right_inverse _:=rfl

def electionUEEWordParentFrame {n : Nat} (positive : 0<n) (data : Fin n→ElectionUEEFiniteRootedGraph) :
    ElectionUEEParentPhysicalFrame (ElectionUEEWordStock data) (electionUEEWordParent data) where
  physical:=electionUEEWordPhysicalFrame data
  parentMember:=rfl
  parentBoundary v different:=by
    cases v with
    | mk tag x=>
      cases tag with
      | inl p=>cases p;cases x;exact False.elim (different rfl)
      | inr i=>intro same;have impossible:=congrArg Sigma.fst same;cases impossible
  proper:=⟨(electionUEEWordBaseLabels data).backward (Sum.inl ()),
    (electionUEEWordBaseLabels data).backward (Sum.inr ⟨0,positive⟩),by
      intro same
      have impossible:=congrArg (electionUEEWordBaseLabels data).forward same
      cases impossible⟩

/-- Every whole owner fibre is EXACTLY its independently supplied
stock, in BOTH directions, with no loss of physical vertices. -/
noncomputable def electionUEEWordFibreLabels {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph)
    (root : {v : ElectionUEEWordStock data//(electionUEEWordPhysicalFrame data).base v}) :
    LabelIso (ElectionBlockTreePhysicalFibre (electionUEEWordPhysicalFrame data) root)
      (electionUEEWordTagGraph data root.val.fst).carrier := by
  have represents:∀ a : ElectionBlockTreePhysicalFibre (electionUEEWordPhysicalFrame data) root,
      ∃ x : (electionUEEWordTagGraph data root.val.fst).carrier,(⟨root.val.fst,x⟩ : ElectionUEEWordStock data)=a.val:=by
    intro a
    have tag:a.val.fst=root.val.fst:=congrArg (fun b : {v : ElectionUEEWordStock data//(electionUEEWordPhysicalFrame data).base v}=>b.val.fst) a.property
    have stock:∀ (v : ElectionUEEWordStock data) (tag : Sum Unit (Fin n)),v.fst=tag→
        ∃ x : (electionUEEWordTagGraph data tag).carrier,(⟨tag,x⟩ : ElectionUEEWordStock data)=v:=by
      intro v tag same
      cases v with
      | mk i x=>cases same;exact ⟨x,rfl⟩
    exact stock a.val root.val.fst tag
  let forward:=fun a=>Classical.choose (represents a)
  have point:∀ x : (electionUEEWordTagGraph data root.val.fst).carrier,
      (electionUEEWordPhysicalFrame data).owner ⟨root.val.fst,x⟩=root:=by
    intro x
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq root.property.symm))
  let backward:=fun x=>(⟨⟨root.val.fst,x⟩,point x⟩ : ElectionBlockTreePhysicalFibre (electionUEEWordPhysicalFrame data) root)
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    exact Subtype.ext (Classical.choose_spec (represents a))
  · intro x
    have same:=Classical.choose_spec (represents (backward x))
    have injective:∀ (a b : (electionUEEWordTagGraph data root.val.fst).carrier),
        (⟨root.val.fst,a⟩ : ElectionUEEWordStock data)=⟨root.val.fst,b⟩→a=b:=by
      intro a b same
      cases same
      rfl
    exact injective _ x same

/-- The fibre coordinate map retains the ACTUAL supplied child root. -/
theorem election_UEE_ENTIRE_independent_WORD_fibre_coordinate_MAP_preserves_original_ROOT
    {n : Nat} (data : Fin n→ElectionUEEFiniteRootedGraph)
    (root : {v : ElectionUEEWordStock data//(electionUEEWordPhysicalFrame data).base v}) :
    (electionUEEWordFibreLabels data root).forward (electionBlockTreePhysicalRoot (electionUEEWordPhysicalFrame data) root)=
      (electionUEEWordTagGraph data root.val.fst).root := by
  have inverse: (electionUEEWordFibreLabels data root).backward (electionUEEWordTagGraph data root.val.fst).root=
      electionBlockTreePhysicalRoot (electionUEEWordPhysicalFrame data) root:=by
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq root.property.symm)
  exact (congrArg (electionUEEWordFibreLabels data root).forward inverse).symm.trans
    ((electionUEEWordFibreLabels data root).right_inverse _)

end
end ReducibleFlow.Formal
