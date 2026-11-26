module
public import MassAssemblyFullSizeBoundary
public import ExecutableHeaderMass

@[expose] public section

/-! ACTUAL sparse source assembly rows satisfy the written some assertion:
no oversized state, and the full-size row is the original sorted input
with coefficient exactly one. Zero coefficients are removed as written. -/
namespace ReducibleFlow.Formal

open Classical

theorem standalone_valid_header_unique_row_coefficient {K : Type} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup)
    (entry : K × Int) (member : entry ∈ table) : weightedTableLookup table entry.fst = entry.snd := by
  rw [← standalone_cfg_dictionary_read_whole_lookup table unique]
  induction table generalizing entry with
  | nil => cases member
  | cons head table ih =>
    have distinct := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      simp only [standaloneCfgDictionaryRead, ite_true]
    · have different : head.fst ≠ entry.fst := fun same =>
        distinct.1 (List.mem_map.mpr ⟨entry, later, same.symm⟩)
      change (if head.fst = entry.fst then head.snd else standaloneCfgDictionaryRead table entry.fst) = entry.snd
      rw [ite_eq_right different]
      exact ih distinct.2 entry later

theorem standalone_valid_header_assembly_row_size_bound (weights : List Nat) (entry : List Nat × Int)
    (member : entry ∈ standaloneValidHeaderAssemblies weights) : entry.fst.length ≤ weights.length := by
  apply Classical.byContradiction
  intro large
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderAssemblies weights)
    (standalone_valid_header_assemblies_unique weights) entry member
  rw [standalone_valid_header_assemblies_every_key] at coefficient
  have bounded := list_mass_assembly_value_bounded weights (fun state => if state = entry.fst then 1 else 0)
    (fun _ => 0) (by
      intro state size
      have different : state ≠ entry.fst := by intro same; rw [same] at size; exact large size
      exact ite_eq_right different)
  rw [bounded] at coefficient
  have zero : listMassAssemblySum weights (fun _ => 0) = 0 := by
    simp only [listMassAssemblySum, massAssemblySum, Int.mul_zero, sum_map_zero_integer]
  rw [zero] at coefficient
  exact standalone_valid_header_assemblies_nonzero weights entry member coefficient.symm

theorem standalone_valid_header_assembly_full_size_getter (weights word : List Nat)
    (full : word.length = weights.length) :
    weightedTableLookup (standaloneValidHeaderAssemblies weights) word =
      if sortedMassList weights = word then 1 else 0 := by
  have masked : (fun state : List Nat => if state = word then (1 : Int) else 0) =
      (fun state => if state.length = weights.length then (if state = word then 1 else 0) else 0) := by
    funext state
    by_cases same : state = word
    · rw [same]
      simp only [full, ite_true]
    · simp only [same, ite_false, ite_self]
  rw [standalone_valid_header_assemblies_every_key, masked, list_mass_assembly_original_full_size_stratum]

theorem standalone_valid_header_some_full_size_assertion (weights : List Nat)
    (ordered : sortedMassList weights = weights) (entry : List Nat × Int)
    (member : entry ∈ standaloneValidHeaderAssemblies weights) (full : entry.fst.length = weights.length) :
    entry.fst = weights ∧ entry.snd = 1 := by
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderAssemblies weights)
    (standalone_valid_header_assemblies_unique weights) entry member
  rw [standalone_valid_header_assembly_full_size_getter weights entry.fst full] at coefficient
  by_cases same : sortedMassList weights = entry.fst
  · rw [ite_eq_left same] at coefficient
    exact ⟨same.symm.trans ordered, coefficient.symm⟩
  · rw [ite_eq_right same] at coefficient
    exact False.elim (standalone_valid_header_assemblies_nonzero weights entry member coefficient.symm)

theorem standalone_valid_header_some_proper_child_strict (weights : List Nat) (entry : List Nat × Int)
    (member : entry ∈ standaloneValidHeaderAssemblies weights) (proper : entry.fst.length ≠ weights.length) :
    entry.fst.length < weights.length := by
  have bound := standalone_valid_header_assembly_row_size_bound weights entry member
  omega

theorem standalone_valid_header_assembly_original_state_support (weights : List Nat) (property : List Nat → Prop)
    (states : ∀ partition : Setoid (Fin weights.length),
      ∀ vector : PartitionMassVector (finListing weights.length) partition (fun i => weights[i.val]'i.isLt),
        property (partitionSortedMassState (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector))
    (entry : List Nat × Int) (member : entry ∈ standaloneValidHeaderAssemblies weights) : property entry.fst := by
  apply Classical.byContradiction
  intro absent
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderAssemblies weights)
    (standalone_valid_header_assemblies_unique weights) entry member
  rw [standalone_valid_header_assemblies_every_key] at coefficient
  have zero : listMassAssemblySum weights (fun state => if state = entry.fst then 1 else 0) = 0 := by
    unfold listMassAssemblySum massAssemblySum
    have rows : ∀ partition : Setoid (Fin weights.length),
        ((partitionMassVectorListing (finListing weights.length) partition (fun i => weights[i.val]'i.isLt)).elements.map
          (fun vector => partitionKernelCoefficient (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector *
            (if partitionSortedMassState (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector = entry.fst
              then 1 else 0))).sum = 0 := by
      intro partition
      have terms := List.map_congr_left
        (l := (partitionMassVectorListing (finListing weights.length) partition (fun i => weights[i.val]'i.isLt)).elements)
        (f := fun vector => partitionKernelCoefficient (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector *
          (if partitionSortedMassState (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector = entry.fst
            then 1 else 0)) (g := fun _ => (0 : Int)) (by
          intro vector _
          have different : partitionSortedMassState (finListing weights.length) partition (fun i => weights[i.val]'i.isLt) vector ≠
              entry.fst := fun same => absent (same ▸ states partition vector)
          rw [ite_eq_right different, Int.mul_zero])
      rw [terms, sum_map_zero_integer]
    simp only [rows, sum_map_zero_integer]
  rw [zero] at coefficient
  exact standalone_valid_header_assemblies_nonzero weights entry member coefficient.symm

theorem standalone_valid_header_some_child_nonempty (weights : List Nat) (nonempty : 0 < weights.length)
    (entry : List Nat × Int) (member : entry ∈ standaloneValidHeaderAssemblies weights) : 0 < entry.fst.length := by
  apply standalone_valid_header_assembly_original_state_support weights (fun state => 0 < state.length) _ entry member
  intro partition vector
  unfold partitionSortedMassState
  rw [sorted_mass_list_length, List.length_map]
  have positive := partition_block_count_positive (finListing weights.length) partition (⟨0, nonempty⟩ : Fin weights.length)
  omega

theorem standalone_valid_header_some_child_sorted (weights : List Nat) (entry : List Nat × Int)
    (member : entry ∈ standaloneValidHeaderAssemblies weights) : sortedMassList entry.fst = entry.fst := by
  apply standalone_valid_header_assembly_original_state_support weights (fun state => sortedMassList state = state) _ entry member
  intro partition vector
  exact sorted_mass_permutation_equal (sorted_mass_list_permutation _)

end ReducibleFlow.Formal

