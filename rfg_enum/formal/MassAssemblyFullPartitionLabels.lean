module
public import StandaloneValidHeaderAssemblies
public import StandaloneValidHeaderTwoAssemblies

@[expose] public section

/-! The exact full-size assembly boundary required by the written
some/two assertions. Full block count forces the ORIGINAL partition to
be discrete; the canonical mass vector keeps every original singleton. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem mass_partition_full_block_count_discrete (vertices : FiniteListing V) (partition : Setoid V)
    (full : (quotientListing vertices partition).elements.length = vertices.elements.length) :
    partition = discretePartition V := by
  let roots := arbitraryPartitionRoots partition
  have split := forest_root_count_split vertices (fun vertex => vertex ≠ roots.val vertex)
  rw [chosen_partition_root_count vertices partition roots, full] at split
  have zero : (subtypeListing vertices (fun vertex => vertex ≠ roots.val vertex)).elements.length = 0 := by omega
  have fixed : ∀ vertex, roots.val vertex = vertex := by
    intro vertex
    apply Classical.byContradiction
    intro different
    have positive := List.length_pos_of_mem
      ((subtypeListing vertices (fun vertex => vertex ≠ roots.val vertex)).complete ⟨vertex, Ne.symm different⟩)
    omega
  apply partition_ext
  intro first second
  have same := unrooted_chosen_roots_same_class partition roots first second
  rw [fixed first, fixed second] at same
  exact same.symm

def discreteMassQuotientLabels (V : Type u) : LabelIso V (Quotient (discretePartition V)) where
  forward := Quotient.mk (discretePartition V)
  backward := Quotient.lift id (fun _ _ same => same)
  left_inverse _ := rfl
  right_inverse block := by induction block using Quotient.inductionOn with
    | h vertex => rfl

theorem discrete_mass_partition_size (vertices : FiniteListing V) :
    (quotientListing vertices (discretePartition V)).elements.length = vertices.elements.length :=
  (bijection_listing_length vertices (quotientListing vertices (discretePartition V))
    (discreteMassQuotientLabels V).forward (discreteMassQuotientLabels V).backward
    (discreteMassQuotientLabels V).left_inverse (discreteMassQuotientLabels V).right_inverse).symm

theorem discrete_mass_partition_block_singleton (vertices : FiniteListing V) (vertex : V) :
    (partitionBlockListing vertices (discretePartition V) (Quotient.mk (discretePartition V) vertex)).elements =
      [⟨vertex, rfl⟩] :=
  finite_listing_unique (partitionBlockListing vertices (discretePartition V) (Quotient.mk (discretePartition V) vertex)) ⟨vertex, rfl⟩ (fun member => Subtype.ext (Quotient.exact member.property))

noncomputable def discretePartitionMassVector (vertices : FiniteListing V) (mass : V → Nat) :
    PartitionMassVector vertices (discretePartition V) mass :=
  fun block => ⟨((partitionBlockListing vertices (discretePartition V) block).elements.map
    (fun vertex => mass vertex.val)).sum, Nat.lt_succ_self _⟩

theorem discrete_mass_partition_vector_value (vertices : FiniteListing V) (mass : V → Nat) (vertex : V) :
    (discretePartitionMassVector vertices mass (Quotient.mk (discretePartition V) vertex)).val = mass vertex := by
  change ((partitionBlockListing vertices (discretePartition V) (Quotient.mk (discretePartition V) vertex)).elements.map
    (fun point => mass point.val)).sum = mass vertex
  rw [discrete_mass_partition_block_singleton]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem discrete_mass_partition_vector_state (vertices : FiniteListing V) (mass : V → Nat) :
    partitionSortedMassState vertices (discretePartition V) mass (discretePartitionMassVector vertices mass) =
      sortedMassList (vertices.elements.map mass) := by
  have perm := (label_iso_listing_permutation vertices (quotientListing vertices (discretePartition V))
    (discreteMassQuotientLabels V)).map (fun block => (discretePartitionMassVector vertices mass block).val)
  simp only [List.map_map, Function.comp_def] at perm
  have values : vertices.elements.map (fun vertex =>
      (discretePartitionMassVector vertices mass ((discreteMassQuotientLabels V).forward vertex)).val) =
      vertices.elements.map mass :=
    List.map_congr_left (fun vertex _ => discrete_mass_partition_vector_value vertices mass vertex)
  rw [values] at perm
  exact sorted_mass_permutation_equal perm.symm

end ReducibleFlow.Formal

