module
public import TwoProtectedDiscreteState

@[expose] public section

/-! Entire ORIGINAL protected partition/vector full-size stratum.
No protected mass, original ordinary position or signed vector is omitted. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
open Classical

theorem two_protected_original_full_size_stratum (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (observe : Nat → Nat → List Nat → Int) :
    twoProtectedMassAssemblySum vertices mass a b
      (fun first second word => if 2 + word.length = vertices.elements.length then observe first second word else 0) =
      observe (mass a) (mass b)
        (sortedMassList ((ordinaryTwoMarkListing vertices a b).elements.map (fun vertex => mass vertex.val))) := by
  let discrete : SeparatedUnrootedPartition V a b :=
    ⟨discretePartition V, fun same => different (Quotient.exact same)⟩
  let expected := observe (mass a) (mass b)
    (sortedMassList ((ordinaryTwoMarkListing vertices a b).elements.map (fun vertex => mass vertex.val)))
  unfold twoProtectedMassAssemblySum
  have changed := List.map_congr_left (l := (separatedPartitionListing vertices a b).elements)
    (f := fun partition => ((partitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
      protectedPartitionKernelCoefficient vertices partition.val mass a b vector *
        (if 2 + (twoProtectedOrdinaryMassState vertices partition.val a b (fun block => (vector block).val)).length =
            vertices.elements.length then observe (vector (Quotient.mk partition.val a)).val
              (vector (Quotient.mk partition.val b)).val
              (twoProtectedOrdinaryMassState vertices partition.val a b (fun block => (vector block).val)) else 0))).sum)
    (g := fun partition => if partition = discrete then expected else 0) (by
      intro partition _
      by_cases same : partition = discrete
      · rw [same, ite_eq_left (rfl : discrete = discrete)]
        have lengths (vector : PartitionMassVector vertices (discretePartition V) mass) :
            2 + (twoProtectedOrdinaryMassState vertices (discretePartition V) a b
              (fun block => (vector block).val)).length = vertices.elements.length := by
          rw [two_protected_ordinary_state_size vertices (discretePartition V) a b discrete.property,
            discrete_mass_partition_size]
        change ((partitionMassVectorListing vertices (discretePartition V) mass).elements.map (fun vector =>
          protectedPartitionKernelCoefficient vertices (discretePartition V) mass a b vector *
            (if 2 + (twoProtectedOrdinaryMassState vertices (discretePartition V) a b
                (fun block => (vector block).val)).length = vertices.elements.length then
              observe (vector (Quotient.mk (discretePartition V) a)).val
                (vector (Quotient.mk (discretePartition V) b)).val
                (twoProtectedOrdinaryMassState vertices (discretePartition V) a b
                  (fun block => (vector block).val)) else 0))).sum = expected
        simp only [lengths, ite_true]
        rw [discrete_two_protected_whole_vector_sum vertices mass a b different,
          discrete_mass_partition_vector_value, discrete_mass_partition_vector_value,
          discrete_two_protected_ordinary_state]
      · rw [ite_eq_right same]
        have proper : (quotientListing vertices partition.val).elements.length ≠ vertices.elements.length :=
          fun full => same (Subtype.ext (mass_partition_full_block_count_discrete vertices partition.val full))
        have zero := List.map_congr_left (l := (partitionMassVectorListing vertices partition.val mass).elements)
          (f := fun vector => protectedPartitionKernelCoefficient vertices partition.val mass a b vector *
            (if 2 + (twoProtectedOrdinaryMassState vertices partition.val a b (fun block => (vector block).val)).length =
                vertices.elements.length then observe (vector (Quotient.mk partition.val a)).val
                  (vector (Quotient.mk partition.val b)).val
                  (twoProtectedOrdinaryMassState vertices partition.val a b (fun block => (vector block).val)) else 0))
          (g := fun _ => (0 : Int)) (by
            intro vector _
            rw [two_protected_ordinary_state_size vertices partition.val a b partition.property,
              ite_eq_right proper, Int.mul_zero])
        rw [zero, sum_map_zero_integer])
  rw [changed]
  exact sum_map_single_integer (separatedPartitionListing vertices a b).nodup discrete
    ((separatedPartitionListing vertices a b).complete discrete) expected

theorem list_two_protected_original_full_size_stratum (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Nat → List Nat → Int) :
    listTwoProtectedMassAssemblySum a b ordinary
      (fun first second word => if word.length = ordinary.length then observe first second word else 0) =
      observe a b (sortedMassList ordinary) := by
  have full := two_protected_original_full_size_stratum (twoMarkVertices (finListing ordinary.length))
    (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none) (by intro same; cases same) observe
  have size : (twoMarkVertices (finListing ordinary.length)).elements.length = 2 + ordinary.length := by
    simp only [twoMarkVertices, protectedBlockVertices, List.length_cons, List.length_map, fin_listing_length]
    omega
  rw [size, literal_two_protected_ordinary_mass_word, indexed_mass_values] at full
  simp only [Nat.add_left_cancel_iff, twoMarkMass, protectedMass] at full
  exact full

end ReducibleFlow.Formal

