module
public import UnrootedPartitionTransport

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def relabelMassVector (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v))
    (vector : PartitionMassVector source partition first) :
    PartitionMassVector target (relabelSetoid iso partition) second :=
  fun block => ⟨(vector ((unrootedQuotientLabels iso partition).backward block)).val, by
    have bound := (vector ((unrootedQuotientLabels iso partition).backward block)).isLt
    have total := unrooted_block_total_relabel source target iso partition first second weights
      ((unrootedQuotientLabels iso partition).backward block)
    rw [(unrootedQuotientLabels iso partition).right_inverse] at total
    rw [← total]
    exact bound⟩

noncomputable def recoverMassVector (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v))
    (vector : PartitionMassVector target (relabelSetoid iso partition) second) :
    PartitionMassVector source partition first :=
  fun block => ⟨(vector ((unrootedQuotientLabels iso partition).forward block)).val, by
    rw [unrooted_block_total_relabel source target iso partition first second weights block]
    exact (vector ((unrootedQuotientLabels iso partition).forward block)).isLt⟩

noncomputable def unrootedMassVectorLabels (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) :
    LabelIso (PartitionMassVector source partition first)
      (PartitionMassVector target (relabelSetoid iso partition) second) where
  forward := relabelMassVector source target iso partition first second weights
  backward := recoverMassVector source target iso partition first second weights
  left_inverse vector := by
    funext block
    apply Fin.ext
    change (vector ((unrootedQuotientLabels iso partition).backward
      ((unrootedQuotientLabels iso partition).forward block))).val = (vector block).val
    rw [(unrootedQuotientLabels iso partition).left_inverse]
  right_inverse vector := by
    funext block
    apply Fin.ext
    change (vector ((unrootedQuotientLabels iso partition).forward
      ((unrootedQuotientLabels iso partition).backward block))).val = (vector block).val
    rw [(unrootedQuotientLabels iso partition).right_inverse]

theorem relabeled_mass_vector_value (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v))
    (vector : PartitionMassVector source partition first) (block : Quotient partition) :
    (relabelMassVector source target iso partition first second weights vector
      ((unrootedQuotientLabels iso partition).forward block)).val = (vector block).val := by
  change (vector ((unrootedQuotientLabels iso partition).backward
    ((unrootedQuotientLabels iso partition).forward block))).val = _
  rw [(unrootedQuotientLabels iso partition).left_inverse]

theorem partition_kernel_coefficient_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v))
    (vector : PartitionMassVector source partition first) :
    partitionKernelCoefficient source partition first vector =
      partitionKernelCoefficient target (relabelSetoid iso partition) second
        (relabelMassVector source target iso partition first second weights vector) := by
  unfold partitionKernelCoefficient
  apply weighted_product_relabel_integer _ _ (unrootedQuotientLabels iso partition)
  intro block
  rw [relabeled_mass_vector_value]
  exact unrooted_block_kernel_relabel source target iso partition first second weights block (vector block).val

theorem partition_sorted_state_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v))
    (vector : PartitionMassVector source partition first) :
    partitionSortedMassState source partition first vector =
      partitionSortedMassState target (relabelSetoid iso partition) second
        (relabelMassVector source target iso partition first second weights vector) := by
  let labels := unrootedQuotientLabels iso partition
  let mapped := relabelMassVector source target iso partition first second weights vector
  have perm := (label_iso_listing_permutation (quotientListing source partition)
    (quotientListing target (relabelSetoid iso partition)) labels).map (fun block => (mapped block).val)
  rw [List.map_map] at perm
  simp only [Function.comp_def] at perm
  have same : ((quotientListing source partition).elements.map (fun block =>
      (mapped (labels.forward block)).val)) =
      ((quotientListing source partition).elements.map (fun block => (vector block).val)) := by
    apply List.map_congr_left
    intro block _
    exact relabeled_mass_vector_value source target iso partition first second weights vector block
  rw [same] at perm
  exact sorted_mass_permutation_equal perm

theorem partition_assembly_term_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (partition : Setoid V) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (value : List Nat → Int) :
    ((partitionMassVectorListing source partition first).elements.map (fun vector =>
      partitionKernelCoefficient source partition first vector *
        value (partitionSortedMassState source partition first vector))).sum =
      ((partitionMassVectorListing target (relabelSetoid iso partition) second).elements.map (fun vector =>
        partitionKernelCoefficient target (relabelSetoid iso partition) second vector *
          value (partitionSortedMassState target (relabelSetoid iso partition) second vector))).sum := by
  apply weighted_sum_relabel_integer _ _ (unrootedMassVectorLabels source target iso partition first second weights)
  intro vector
  rw [partition_kernel_coefficient_relabel source target iso partition first second weights vector,
    partition_sorted_state_relabel source target iso partition first second weights vector]
  rfl

/-- Full unordered mass assembly is invariant under any mass-preserving
finite label bijection, not merely under a chosen ordering of vertices. -/
theorem mass_assembly_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (value : List Nat → Int) :
    massAssemblySum source first value = massAssemblySum target second value := by
  unfold massAssemblySum
  apply weighted_sum_relabel_integer _ _ (unrootedSetoidLabels iso)
  intro partition
  exact partition_assembly_term_relabel source target iso partition first second weights value

noncomputable def listMassAssemblySum (weights : List Nat) (value : List Nat → Int) : Int :=
  massAssemblySum (finListing weights.length) (fun i => weights[i.val]'i.isLt) value

theorem mass_assembly_list_state (vertices : FiniteListing V) (mass : V → Nat) (value : List Nat → Int) :
    massAssemblySum vertices mass value = listMassAssemblySum (vertices.elements.map mass) value :=
  (mass_assembly_relabel (finListing (vertices.elements.map mass).length) vertices
    (listingMassLabels vertices mass).symm (fun i => (vertices.elements.map mass)[i.val]'i.isLt)
    mass (listing_mass_backward_weight vertices mass) value).symm

theorem mass_assembly_sorted_state (vertices : FiniteListing V) (mass : V → Nat) (value : List Nat → Int) :
    massAssemblySum vertices mass value = listMassAssemblySum (sortedMassList (vertices.elements.map mass)) value := by
  have order := mass_assembly_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ mass mass (fun _ => rfl) value
  exact order.trans ((mass_assembly_list_state (sortedMassVertexListing vertices mass) mass value).trans
    (congrArg (fun state => listMassAssemblySum state value) (sorted_vertex_masses vertices mass)))

end ReducibleFlow.Formal

