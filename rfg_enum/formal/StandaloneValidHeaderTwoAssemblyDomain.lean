module
public import StandaloneValidHeaderTwoAssemblyAssertions

@[expose] public section

/-! Actual emitted two-root source children retain positive ordered
protected masses and sorted ordinary words. Root positivity uses only
the two protected masses; zero ordinary masses remain allowed. -/
namespace ReducibleFlow.Formal
open Classical

theorem standalone_valid_header_two_assembly_original_support (a b : Nat) (ordinary : List Nat)
    (property : Nat × Nat × List Nat → Prop)
    (states : ∀ partition : SeparatedUnrootedPartition (TwoMarkCoordinates (Fin ordinary.length)) none (some none),
      ∀ vector : PartitionMassVector (twoMarkVertices (finListing ordinary.length)) partition.val
        (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)),
      protectedPartitionKernelCoefficient (twoMarkVertices (finListing ordinary.length)) partition.val
        (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none) vector ≠ 0 →
      property (min (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
        max (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
        twoProtectedOrdinaryMassState (twoMarkVertices (finListing ordinary.length)) partition.val none (some none)
          (fun block => (vector block).val)))
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary) :
    property entry.fst := by
  apply Classical.byContradiction
  intro absent
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderTwoAssemblies a b ordinary)
    (standalone_valid_header_two_assemblies_unique a b ordinary) entry member
  rw [standalone_valid_header_two_assemblies_every_key] at coefficient
  have zero : listTwoProtectedMassAssemblySum a b ordinary (fun first second word =>
      if (min first second, max first second, word) = entry.fst then 1 else 0) = 0 := by
    unfold listTwoProtectedMassAssemblySum twoProtectedMassAssemblySum
    have terms : ∀ partition : SeparatedUnrootedPartition (TwoMarkCoordinates (Fin ordinary.length)) none (some none),
        ∀ vector : PartitionMassVector (twoMarkVertices (finListing ordinary.length)) partition.val
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)),
        protectedPartitionKernelCoefficient (twoMarkVertices (finListing ordinary.length)) partition.val
          (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none) vector *
            (if (min (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
              max (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
              twoProtectedOrdinaryMassState (twoMarkVertices (finListing ordinary.length)) partition.val none (some none)
                (fun block => (vector block).val)) = entry.fst then 1 else 0) = 0 := by
      intro partition vector
      by_cases same : (min (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
          max (vector (Quotient.mk partition.val none)).val (vector (Quotient.mk partition.val (some none))).val,
          twoProtectedOrdinaryMassState (twoMarkVertices (finListing ordinary.length)) partition.val none (some none)
            (fun block => (vector block).val)) = entry.fst
      · have killed : protectedPartitionKernelCoefficient (twoMarkVertices (finListing ordinary.length)) partition.val
            (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none) vector = 0 :=
          Classical.byContradiction (fun nonzero => absent (same ▸ states partition vector nonzero))
        rw [killed, Int.zero_mul]
      · rw [ite_eq_right same, Int.mul_zero]
    simp only [terms, sum_map_zero_integer]
  rw [zero] at coefficient
  exact standalone_valid_header_two_assemblies_nonzero a b ordinary entry member coefficient.symm

theorem standalone_valid_header_two_child_sorted (a b : Nat) (ordinary : List Nat)
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary) :
    sortedMassList entry.fst.snd.snd = entry.fst.snd.snd := by
  apply standalone_valid_header_two_assembly_original_support a b ordinary
    (fun state => sortedMassList state.snd.snd = state.snd.snd) _ entry member
  intro partition vector _
  exact sorted_mass_permutation_equal (sorted_mass_list_permutation _)

theorem standalone_valid_header_two_child_positive_ordered (a b : Nat) (ordinary : List Nat)
    (firstPositive : 0 < a) (secondPositive : 0 < b)
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary) :
    0 < entry.fst.fst ∧ entry.fst.fst ≤ entry.fst.snd.fst := by
  apply standalone_valid_header_two_assembly_original_support a b ordinary
    (fun state => 0 < state.fst ∧ state.fst ≤ state.snd.fst) _ entry member
  intro partition vector nonzero
  have first : 0 < (vector (Quotient.mk partition.val none)).val := by
    apply Classical.byContradiction
    intro absent
    have tag : (vector (Quotient.mk partition.val none)).val = 0 := by omega
    apply nonzero
    unfold protectedPartitionKernelCoefficient
    apply list_product_zero_member_integer
    refine List.mem_map.mpr ⟨Quotient.mk partition.val none,
      (quotientListing (twoMarkVertices (finListing ordinary.length)) partition.val).complete _, ?_⟩
    rw [tag, protected_local_first_kernel _ partition.val _ none (some none) 0 partition.property]
    exact protected_block_kernel_zero _ _ a firstPositive
  have second : 0 < (vector (Quotient.mk partition.val (some none))).val := by
    apply Classical.byContradiction
    intro absent
    have tag : (vector (Quotient.mk partition.val (some none))).val = 0 := by omega
    apply nonzero
    unfold protectedPartitionKernelCoefficient
    apply list_product_zero_member_integer
    refine List.mem_map.mpr ⟨Quotient.mk partition.val (some none),
      (quotientListing (twoMarkVertices (finListing ordinary.length)) partition.val).complete _, ?_⟩
    rw [tag, protected_local_second_kernel _ partition.val _ none (some none) 0 partition.property]
    exact protected_block_kernel_zero _ _ b secondPositive
  by_cases order : (vector (Quotient.mk partition.val none)).val ≤ (vector (Quotient.mk partition.val (some none))).val
  · simp only [Nat.min_eq_left order, Nat.max_eq_right order]
    exact ⟨first, order⟩
  · have reversed : (vector (Quotient.mk partition.val (some none))).val ≤ (vector (Quotient.mk partition.val none)).val := by omega
    simp only [Nat.min_eq_right reversed, Nat.max_eq_left reversed]
    exact ⟨second, reversed⟩

end ReducibleFlow.Formal

