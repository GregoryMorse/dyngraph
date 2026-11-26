module
public import StandaloneValidHeaderSubsets
public import StandaloneValidHeaderCounter
public import ExecutableProtectedBlockSupport

@[expose] public section

/-! Complete actual `_t2m_block` and `_t2m_root_block` producers. Preserve
their distinct singleton/empty branches, every signed += write, left
shifts, nonempty-retained guard, zero trimming and final sorted tuple.
The complete coefficients are the already proved inverse-forest kernels. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

theorem standalone_valid_header_sign_exact (n : Nat) :
    standaloneValidHeaderSign n = AlternatingSign n :=
  (standalone_cfg_even_sign n).symm

def standaloneValidHeaderBlockTerms (weights : List Nat) : FiniteWeightedTable Nat :=
  (standaloneValidHeaderSubs weights).flatMap (fun choice =>
    let retained := choice.fst
    if retained = [] then [] else
      let mass := retained.sum
      let qsum := (retained.map (fun w => ((1 : Nat) <<< w) - 1)).sum
      let roots := (retained.map (fun w => (((1 : Nat) <<< w) - 1) <<< (mass - w))).sum
      [(mass, standaloneValidHeaderSign (weights.length - retained.length) * (choice.snd : Int) *
        (qsum ^ (weights.length - 2) : Nat) * (roots : Int))])

def standaloneValidHeaderBlockRow (weights : List Nat) : FiniteWeightedTable Nat :=
  if weights.length = 1 then [(weights.headD 0, 1)] else
    standaloneValidHeaderCounterFinish (fun a b => decide (a ≤ b))
      (standaloneValidHeaderBlockTerms weights)

theorem standalone_valid_header_block_terms_observation (weights : List Nat)
    (notSingleton : weights.length ≠ 1) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderBlockTerms weights) observe =
      weightedTableObservation (rawMassBlockTerms weights) observe := by
  unfold standaloneValidHeaderBlockTerms rawMassBlockTerms weightedTableObservation
  rw [standalone_valid_header_subs_exact, flat_map_weight_sum_integer, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choice _
  dsimp only [Function.comp_apply]
  by_cases empty : choice.fst = []
  · rw [ite_eq_left empty, empty, compact_mass_block_factor_empty]
    simp only [List.map_nil, List.sum_nil, Int.mul_zero, Int.zero_mul]
  · rw [ite_eq_right empty]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      compactMassBlockFactor, notSingleton, ite_false, standalone_valid_header_sign_exact,
      Nat.shiftLeft_eq, Nat.one_mul, Int.natCast_mul, Int.mul_assoc,
      Int.mul_left_comm]

theorem standalone_valid_header_block_row_observation (weights : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderBlockRow weights) observe =
      weightedTableObservation (compactMassBlockTerms weights) observe := by
  by_cases singleton : weights.length = 1
  · cases weights with
    | nil => simp only [List.length_nil] at singleton; omega
    | cons w tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at singleton
        omega)
      subst tail
      rw [compact_mass_block_support_singleton]
      rfl
  · unfold standaloneValidHeaderBlockRow
    rw [ite_eq_right singleton, standalone_valid_header_counter_finish_observation,
      standalone_valid_header_block_terms_observation weights singleton]
    unfold compactMassBlockTerms weightedTableObservation
    rw [permutation_sum_integer ((List.mergeSort_perm _ _).map _)]
    exact aggregate_coefficient_terms_sum _ observe

theorem standalone_valid_header_block_row_unique (weights : List Nat) :
    ((standaloneValidHeaderBlockRow weights).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderBlockRow
  split
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self]
  · exact standalone_valid_header_counter_finish_unique _ _

theorem standalone_valid_header_block_row_nonzero (weights : List Nat) (entry : Nat × Int)
    (member : entry ∈ standaloneValidHeaderBlockRow weights) : entry.snd ≠ 0 := by
  unfold standaloneValidHeaderBlockRow at member
  split at member
  · have same := List.mem_singleton.mp member
    subst entry
    change (1 : Int) ≠ 0
    decide
  · exact standalone_valid_header_counter_finish_nonzero _ _ entry member

theorem standalone_valid_header_block_row_every_key (weights : List Nat) (mass : Nat) :
    weightedTableLookup (standaloneValidHeaderBlockRow weights) mass = listBlockMassKernel weights mass := by
  rw [weightedTableLookup, standalone_valid_header_block_row_observation,
    weightedTableObservation, ← coefficient_at_indicator_sum, executable_mass_block_support_exact]

theorem standalone_valid_header_block_row_actual_getter (weights : List Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderBlockRow weights) mass =
      listBlockMassKernel weights mass := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_block_row_unique weights), standalone_valid_header_block_row_every_key]

theorem standalone_valid_header_block_singleton (w : Nat) :
    standaloneValidHeaderBlockRow [w] = [(w, 1)] := rfl

def standaloneValidHeaderRootBlockTerms (root : Nat) (weights : List Nat) : FiniteWeightedTable Nat :=
  (standaloneValidHeaderSubs weights).map (fun choice =>
    let retained := choice.fst
    let qr := ((1 : Nat) <<< root) - 1
    let qsum := qr + (retained.map (fun w => ((1 : Nat) <<< w) - 1)).sum
    (root + retained.sum, standaloneValidHeaderSign (weights.length - retained.length) *
      (choice.snd : Int) * (qr : Int) * (qsum ^ (weights.length - 1) : Nat) *
      (((1 : Nat) <<< retained.sum) : Int)))

def standaloneValidHeaderRootBlockRow (root : Nat) (weights : List Nat) : FiniteWeightedTable Nat :=
  if weights = [] then [(root, 1)] else
    standaloneValidHeaderCounterFinish (fun a b => decide (a ≤ b))
      (standaloneValidHeaderRootBlockTerms root weights)

theorem standalone_valid_header_root_block_terms_exact (root : Nat) (weights : List Nat)
    (nonempty : weights ≠ []) :
    standaloneValidHeaderRootBlockTerms root weights = rawProtectedMassBlockTerms root weights := by
  have size : weights.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp zero)
  unfold standaloneValidHeaderRootBlockTerms rawProtectedMassBlockTerms
  rw [standalone_valid_header_subs_exact]
  apply List.map_congr_left
  intro choice _
  simp only [compactProtectedMassBlockFactor, size, ite_false,
    standalone_valid_header_sign_exact, Nat.one_shiftLeft, Int.natCast_mul,
    Int.mul_assoc, Int.mul_left_comm]

theorem standalone_valid_header_root_block_row_observation (root : Nat) (weights : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderRootBlockRow root weights) observe =
      weightedTableObservation (compactProtectedMassBlockTerms root weights) observe := by
  by_cases empty : weights = []
  · subst weights
    rw [compact_protected_mass_block_support_empty]
    rfl
  · unfold standaloneValidHeaderRootBlockRow
    rw [ite_eq_right empty, standalone_valid_header_counter_finish_observation,
      standalone_valid_header_root_block_terms_exact root weights empty]
    unfold compactProtectedMassBlockTerms weightedTableObservation
    rw [permutation_sum_integer ((List.mergeSort_perm _ _).map _)]
    exact aggregate_coefficient_terms_sum _ observe

theorem standalone_valid_header_root_block_row_unique (root : Nat) (weights : List Nat) :
    ((standaloneValidHeaderRootBlockRow root weights).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderRootBlockRow
  split
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self]
  · exact standalone_valid_header_counter_finish_unique _ _

theorem standalone_valid_header_root_block_row_nonzero (root : Nat) (weights : List Nat)
    (entry : Nat × Int) (member : entry ∈ standaloneValidHeaderRootBlockRow root weights) : entry.snd ≠ 0 := by
  unfold standaloneValidHeaderRootBlockRow at member
  split at member
  · have same := List.mem_singleton.mp member
    subst entry
    change (1 : Int) ≠ 0
    decide
  · exact standalone_valid_header_counter_finish_nonzero _ _ entry member

theorem standalone_valid_header_root_block_row_every_key (root : Nat) (weights : List Nat) (mass : Nat) :
    weightedTableLookup (standaloneValidHeaderRootBlockRow root weights) mass =
      listProtectedBlockMassKernel root weights mass := by
  rw [weightedTableLookup, standalone_valid_header_root_block_row_observation,
    weightedTableObservation, ← coefficient_at_indicator_sum, executable_protected_mass_block_support_exact]

theorem standalone_valid_header_root_block_row_actual_getter (root : Nat) (weights : List Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderRootBlockRow root weights) mass =
      listProtectedBlockMassKernel root weights mass := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_root_block_row_unique root weights), standalone_valid_header_root_block_row_every_key]

theorem standalone_valid_header_root_block_empty (root : Nat) :
    standaloneValidHeaderRootBlockRow root [] = [(root, 1)] := rfl

end ReducibleFlow.Formal

