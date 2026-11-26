module
public import CanonicalMassRecurrence
public import FiniteLabeling
public import Init.Data.List.Sort.Lemmas

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

def sortedMassVertexListing (vertices : FiniteListing V) (mass : V → Nat) : FiniteListing V where
  elements := vertices.elements.mergeSort (fun a b => decide (mass a ≤ mass b))
  nodup := (List.mergeSort_perm vertices.elements _).symm.nodup vertices.nodup
  complete v := (List.mergeSort_perm vertices.elements _).mem_iff.mpr (vertices.complete v)

theorem sorted_vertex_masses (vertices : FiniteListing V) (mass : V → Nat) :
    ((sortedMassVertexListing vertices mass).elements.map mass) =
      sortedMassList (vertices.elements.map mass) :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

theorem sorted_mass_list_permutation (weights : List Nat) : (sortedMassList weights).Perm weights :=
  List.mergeSort_perm weights _

theorem sorted_mass_list_length (weights : List Nat) : (sortedMassList weights).length = weights.length :=
  (sorted_mass_list_permutation weights).length_eq

theorem sorted_mass_list_total (weights : List Nat) : (sortedMassList weights).sum = weights.sum :=
  permutation_sum_nat (sorted_mass_list_permutation weights)

theorem sorted_mass_list_ordered (weights : List Nat) : (sortedMassList weights).Pairwise (· ≤ ·) := by
  have trans : ∀ a b c : Nat, decide (a ≤ b) → decide (b ≤ c) → decide (a ≤ c) := by
    intro a b c first second
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true first) (of_decide_eq_true second))
  have total : ∀ a b : Nat, decide (a ≤ b) || decide (b ≤ a) := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have ordered := List.pairwise_mergeSort trans total weights
  simpa only [sortedMassList, decide_eq_true_eq] using ordered

noncomputable def listHeaderMass (weights : List Nat) : Nat :=
  unpointedHeaderMass (finListing weights.length) (fun i => 2 ^ weights[i.val]'i.isLt - 1)

noncomputable def listingMassLabels (vertices : FiniteListing V) (mass : V → Nat) :
    LabelIso V (Fin (vertices.elements.map mass).length) :=
  (listingLabelIso vertices).trans (finLabelIso (List.length_map (f := mass) (as := vertices.elements)).symm)

theorem listing_mass_backward_weight (vertices : FiniteListing V) (mass : V → Nat)
    (i : Fin (vertices.elements.map mass).length) :
    (vertices.elements.map mass)[i.val]'i.isLt = mass ((listingMassLabels vertices mass).backward i) := by
  rw [List.getElem_map]
  rfl

theorem header_mass_list_state (vertices : FiniteListing V) (mass : V → Nat) :
    unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) =
      listHeaderMass (vertices.elements.map mass) := by
  exact (integer_mass_state_relabel (finListing (vertices.elements.map mass).length) vertices
    (listingMassLabels vertices mass).symm (fun i => (vertices.elements.map mass)[i.val]'i.isLt) mass
    (listing_mass_backward_weight vertices mass)).symm

/-- Sorting transports the complete weighted graph family, including
the existential header property, through an explicit finite labeling. -/
theorem header_mass_sorted_state (vertices : FiniteListing V) (mass : V → Nat) :
    unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) =
      listHeaderMass (sortedMassList (vertices.elements.map mass)) := by
  have reorder := integer_mass_state_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ mass mass (fun _ => rfl)
  exact reorder.trans ((header_mass_list_state (sortedMassVertexListing vertices mass) mass).trans
    (congrArg listHeaderMass (sorted_vertex_masses vertices mass)))

theorem partition_vector_sorted_header_mass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) :
    partitionVectorHeaderMass vertices partition mass vector =
      listHeaderMass (sortedMassList (((quotientListing vertices partition).elements.map
        (fun block => (vector block).val)))) :=
  header_mass_sorted_state (quotientListing vertices partition) (fun block => (vector block).val)

end ReducibleFlow.Formal

