module
public import OeisSourceElectionAssemblyBijection
public import LevelAssemblyFinitePlainKeys
public import OeisLabeledExitSourceQueries

@[expose] public section

/-! The whole literal A397965 cardinality is the D-column sum. Its
native implementation uses the genuine terminating cached labeled system. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem oeis_source_election_original_d_sum (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisSourceElectionListing vertices⟩ =
      NatPrefixSum (vertices.elements.length + 1) (RegionAcyclicAssemblyNumber vertices.elements.length) := by
  classical
  let listing := optionListing vertices
  let tag : PointedPartition (Option V) none → Fin (vertices.elements.length + 1) := fun p =>
    ⟨partitionBlockCount listing p, by
      have bounded := pointed_partition_block_bound listing none p
      rw [option_listing_size] at bounded
      omega⟩
  let weight := fun p : PointedPartition (Option V) none =>
    finiteCardinality ⟨partitionRegionAssemblyListing listing p⟩
  have whole := cardinality_sigma (pointedPartitionListing listing none)
    (fun p => ⟨partitionRegionAssemblyListing listing p⟩) ⟨oeisSourceElectionAssemblyListing vertices⟩
  rw [oeis_source_election_acyclic_assembly_count vertices]
  refine whole.trans ?_
  have grouped := weighted_tag_grouping_nat (pointedPartitionListing listing none).elements
    (finListing (vertices.elements.length + 1)) tag weight (fun _ => 1)
  simp only [Nat.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have masks : (fun p : PointedPartition (Option V) none => if tag p = k then weight p else 0) =
      (fun p => if partitionBlockCount listing p = k.val then weight p else 0) := by
    funext p
    have same : tag p = k ↔ partitionBlockCount listing p = k.val :=
      ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩
    by_cases member : tag p = k
    · rw [ite_eq_left member, ite_eq_left (same.mp member)]
    · rw [ite_eq_right member, ite_eq_right (fun h => member (same.mpr h))]
  rw [masks]
  have counted := region_acyclic_assembly_count_by_size listing none k.val
  rw [region_acyclic_assembly_partition_sum, option_listing_size, Nat.add_sub_cancel] at counted
  exact counted

noncomputable def A397965EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisSourceElectionListing (finListing n)⟩

theorem a397965_literal_count (n : Nat) :
    A397965EntryNumber n = NatPrefixSum (n + 1) (RegionAcyclicAssemblyNumber n) := by
  have counted := oeis_source_election_original_d_sum (finListing n)
  rw [fin_listing_length] at counted
  exact counted

theorem a397965_empty_count : A397965EntryNumber 0 = 1 := by
  rw [a397965_literal_count]
  change RegionAcyclicAssemblyNumber 0 0 + 0 = 1
  rw [region_acyclic_assembly_number_empty, Nat.add_zero]

theorem a397965_cached_positive_sum (bound n : Nat) (frame : n + 1 ≤ bound) :
    ((List.range' 1 (n + 1)).map (fun k => labeledTableCache bound (.acyclic (n + 1) k))).sum =
      (A397965EntryNumber (n + 1) : Int) := by
  have whole : IntPrefixSum (n + 2) (fun k => labeledTableCache bound (.acyclic (n + 1) k)) =
      (A397965EntryNumber (n + 1) : Int) := by
    rw [a397965_literal_count]
    unfold IntPrefixSum NatPrefixSum
    rw [← sum_map_nat_cast]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    exact labeled_table_cache_exact bound (by omega) (.acyclic (n + 1) k.val) ⟨frame, by omega⟩
  rw [int_prefix_sum_head, labeled_table_cache_exact bound (by omega) (.acyclic (n + 1) 0)
    ⟨frame, by omega⟩] at whole
  change (RegionAcyclicAssemblyNumber (n + 1) 0 : Int) + _ = _ at whole
  rw [region_acyclic_assembly_number_nonempty_zero, Int.natCast_zero, Int.zero_add,
    standalone_cfg_prefix_as_range] at whole
  rw [List.range'_eq_map_range, List.map_map]
  refine Eq.trans ?_ whole
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 k]

def A397965BoundedNative (bound : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (((List.range' 1 (n + 1)).map (fun k => labeledTableCache bound (.acyclic (n + 1) k))).sum).toNat

def A397965Native (n : Nat) : Nat := A397965BoundedNative n n

theorem a397965_bounded_native_export (bound n : Nat) (frame : n ≤ bound) :
    A397965BoundedNative bound n = A397965EntryNumber n := by
  cases n with
  | zero => exact a397965_empty_count.symm
  | succ n =>
    rw [A397965BoundedNative, a397965_cached_positive_sum bound n frame, Int.toNat_natCast]

theorem a397965_native_export (n : Nat) : A397965Native n = A397965EntryNumber n :=
  a397965_bounded_native_export n n (Nat.le_refl n)

def A397965ReferenceNative (n : Nat) : Nat := A397965BoundedNative (oeisLabeledReferenceCapacity n) n

theorem a397965_reference_capacity_export (n : Nat) : A397965ReferenceNative n = A397965Native n :=
  (a397965_bounded_native_export _ n (oeis_labeled_reference_capacity_bound n)).trans (a397965_native_export n).symm

def A397965NativeTable (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => A397965BoundedNative bound (i.val + 1))

theorem a397965_native_table_length (bound : Nat) : (A397965NativeTable bound).length = bound := List.length_ofFn

theorem a397965_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A397965NativeTable bound).getD n 0 = A397965EntryNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a397965_native_table_length]; exact frame)]
  simp only [A397965NativeTable, List.getElem_ofFn]
  exact a397965_bounded_native_export bound (n + 1) (by omega)

theorem a397965_complete_native_table (bound : Nat) :
    A397965NativeTable bound = List.ofFn (fun i : Fin bound => A397965EntryNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a397965_bounded_native_export bound (i.val + 1) (by omega)

theorem a397965_core_native_t_row (bound : Nat) :
    (oeisLabeledCoreNativeRows bound).getD 3 [] = A397965NativeTable bound := rfl

def A397965CoreNativeQuery (n : Nat) : Nat :=
  if n = 0 then 1 else
    ((oeisLabeledCoreNativeRows (oeisLabeledReferenceCapacity n)).getD 3 []).getD (n - 1) 0

theorem a397965_core_native_export (n : Nat) : A397965CoreNativeQuery n = A397965EntryNumber n := by
  by_cases empty : n = 0
  · subst n
    exact a397965_empty_count.symm
  · rw [A397965CoreNativeQuery, ite_eq_right empty, a397965_core_native_t_row,
      a397965_native_table_getter _ (n - 1) (by have bounded := oeis_labeled_reference_capacity_bound n; omega)]
    exact congrArg A397965EntryNumber (by omega)

def oeisSourceElectionNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "labeled_reducible_elections" then some (A397965NativeTable bound) else none

theorem a397965_literal_name (bound : Nat) :
    oeisSourceElectionNativeSequence "labeled_reducible_elections" bound =
      some (List.ofFn (fun i : Fin bound => A397965EntryNumber (i.val + 1))) := by
  rw [oeisSourceElectionNativeSequence, ite_eq_left rfl, a397965_complete_native_table]

theorem a397965_empty_export : A397965Native 0 = 1 := rfl

theorem a397965_offset_one : A397965Native 1 = 1 := by
  have blocks : RegionBlockNumber 1 1 = 1 := by
    rw [← block_table_agrees_regions, BlockTable]
    simp only [finListing, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Nat.zero_add, Nat.sub_self, BlockTable]
    change Binomial 0 0 * (1 * StrongRootNumber 1) * 1 + 0 = 1
    rw [strong_root_number_one, binomial_zero_column]
  have count := acyclic_assembly_table_fuel_exact 1 1 1 (Nat.le_refl 1)
  simp only [acyclicAssemblyTableFuel] at count
  rw [int_prefix_sum_succ, int_prefix_sum_zero, Int.zero_add] at count
  rw [int_prefix_sum_succ, int_prefix_sum_zero, Int.zero_add] at count
  rw [a397965_native_export, a397965_literal_count]
  change RegionAcyclicAssemblyNumber 1 0 + RegionAcyclicAssemblyNumber 1 1 + 0 = 1
  rw [region_acyclic_assembly_number_nonempty_zero]
  have cell : RegionAcyclicAssemblyNumber 1 1 = 1 := by
    apply Int.ofNat_inj.mp
    simpa [blocks, Binomial, AlternatingSign] using count.symm
  rw [cell]


theorem a397965_reference_query (n : Nat) (positive : 0 < n) :
    (A397965NativeTable (oeisLabeledReferenceCapacity n)).getD (n - 1) 0 = A397965ReferenceNative n := by
  rw [a397965_native_table_getter _ (n - 1) (by have bounded := oeis_labeled_reference_capacity_bound n; omega),
    a397965_reference_capacity_export, a397965_native_export]
  exact congrArg A397965EntryNumber (by omega)

end ReducibleFlow.Formal

