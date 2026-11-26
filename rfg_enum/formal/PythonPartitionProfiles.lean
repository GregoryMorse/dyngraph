module
public import PythonPartitionUniqueness

@[expose] public section

/-! Both full actual ascending tuple/cycle-partition inverse maps.
Counts preserve every cycle multiplicity and full mass, including empty. -/
namespace ReducibleFlow.Formal

theorem python_parts_source_value_bound (n : Nat) (word : List Nat) (member : word ∈ pythonPartsSource n)
    (value : Nat) (present : value ∈ word) : value ≤ n := by
  obtain ⟨old, source, same⟩ := List.mem_map.mp member
  have valid := python_partitions_source_sound n n old source
  subst word
  exact (valid.2.1 value (List.mem_reverse.mp present)).2

theorem python_partition_word_count_weight (bound : Nat) (word : List Nat)
    (bounded : ∀ value, value ∈ word → value ≤ bound) :
    ((finListing (bound + 1)).elements.map (fun index => index.val * word.count index.val)).sum = word.sum := by
  induction word with
  | nil => exact sum_map_zero_weights _
  | cons head word ih =>
    let key : Fin (bound + 1) := ⟨head, by have h := bounded head List.mem_cons_self; omega⟩
    have rows : ∀ index : Fin (bound + 1),
        index.val * (head :: word).count index.val = index.val * word.count index.val +
          (if index = key then head else 0) := by
      intro index
      by_cases same : index = key
      · subst index
        change head * (head :: word).count head = head * word.count head + (if key = key then head else 0)
        rw [List.count_cons_self, Nat.mul_add, Nat.mul_one, ite_eq_left rfl]
      · have different : head ≠ index.val := fun eq => same (Fin.ext eq.symm)
        simp only [List.count_cons_of_ne different, ite_eq_right same, Nat.add_zero]
    rw [congrArg List.sum (List.map_congr_left (l := (finListing (bound + 1)).elements) (fun index _ => rows index)),
      sum_map_add_weights, ih (fun value present => bounded value (List.mem_cons_of_mem head present)),
      sum_map_single_weight (finListing (bound + 1)).nodup key ((finListing (bound + 1)).complete key) head]
    exact Nat.add_comm _ _

def pythonPartsAsCyclePartition (n : Nat) (word : List Nat) (member : word ∈ pythonPartsSource n) : CyclePartition n := by
  have valid := (python_parts_source_support_iff n word).mp member
  refine ⟨word.count, ?_, ?_, ?_⟩
  · exact List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (valid.2.1 0 present))
  · intro value beyond
    exact List.count_eq_zero_of_not_mem (fun present => Nat.not_le_of_gt beyond (python_parts_source_value_bound n word member value present))
  · exact (python_partition_word_count_weight n word (python_parts_source_value_bound n word member)).trans valid.1

theorem python_parts_cycle_partition_word_roundtrip (n : Nat) (word : List Nat) (member : word ∈ pythonPartsSource n) :
    unrestrictedCycleProfileWord (cyclePartitionNumericProfile n (pythonPartsAsCyclePartition n word member)) = word := by
  have valid := (python_parts_source_support_iff n word).mp member
  have permutation : (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n (pythonPartsAsCyclePartition n word member))).Perm word := by
    apply List.perm_iff_count.mpr
    intro value
    exact unrestricted_profile_word_multiplicity _ value
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (ggf_profile_word_ordered _) valid.2.2 permutation

theorem python_parts_source_contains_every_cycle_partition (n : Nat) (partition : CyclePartition n) :
    unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition) ∈ pythonPartsSource n := by
  apply (python_parts_source_support_iff n _).mpr
  refine ⟨?_, unrestricted_profile_word_positive _, ggf_profile_word_ordered _⟩
  rw [unrestricted_profile_word_weight, cycle_partition_numeric_profile_weight]

abbrev PythonSourcePartWord (n : Nat) := {word : List Nat // word ∈ pythonPartsSource n}

def pythonPartsCyclePartitionLabels (n : Nat) : LabelIso (PythonSourcePartWord n) (CyclePartition n) where
  forward word := pythonPartsAsCyclePartition n word.val word.property
  backward partition := ⟨unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition),
    python_parts_source_contains_every_cycle_partition n partition⟩
  left_inverse word := Subtype.ext (python_parts_cycle_partition_word_roundtrip n word.val word.property)
  right_inverse partition := by
    apply Subtype.ext
    funext value
    exact unrestricted_profile_word_multiplicity _ value

def pythonPartsWordListing (n : Nat) : FiniteListing (PythonSourcePartWord n) where
  elements := (pythonPartsSource n).attach
  nodup := by
    apply List.Pairwise.of_map (S := fun a b => a ≠ b) Subtype.val
      (fun _ _ different same => different (congrArg Subtype.val same))
    change ((pythonPartsSource n).attach.map (fun x => id x.val)).Nodup
    rw [List.attach_map_val, List.map_id]
    exact python_parts_source_nodup n
  complete word := List.mem_attach _ word

theorem python_parts_whole_cycle_partition_sum (n : Nat) (weight : List Nat → Int) :
    ((pythonPartsSource n).map weight).sum =
      ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
        weight (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)))).sum := by
  have moved := weighted_sum_relabel_integer (pythonPartsWordListing n) (oeisArithmeticCyclePartitionListing n)
    (pythonPartsCyclePartitionLabels n) (fun word => weight word.val)
    (fun partition => weight (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)))
    (fun word => congrArg weight (python_parts_cycle_partition_word_roundtrip n word.val word.property).symm)
  change (((pythonPartsSource n).attach).map (fun word => weight word.val)).sum = _ at moved
  rw [List.attach_map_val] at moved
  exact moved

end ReducibleFlow.Formal

