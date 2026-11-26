module
public import EquivariantSourcePoolQuotientReindexing
public import EquivariantPartitionSinkReturnKernel
public import HeaderSinkRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {C : Type w} {D : Type z} {V : Type u}

theorem cover_tags_head_relabel_iff (heads : LabelIso C D) (first : A → C) (second : A → D)
    (owners : ∀ a, heads.forward (first a) = second a) (left : C → Prop) (right : D → Prop)
    (marks : ∀ c, right (heads.forward c) ↔ left c) (bits : A → Prop) :
    (∀ d, right d → ∃ a, second a = d ∧ bits a) ↔
      (∀ c, left c → ∃ a, first a = c ∧ bits a) := by
  constructor
  · intro covered c needed
    obtain ⟨a, owned, selected⟩ := covered (heads.forward c) ((marks c).mpr needed)
    exact ⟨a, label_iso_injective heads ((owners a).trans owned), selected⟩
  · intro covered d needed
    have required : left (heads.backward d) := (marks (heads.backward d)).mp
      ((heads.right_inverse d).symm ▸ needed)
    obtain ⟨a, owned, selected⟩ := covered (heads.backward d) required
    exact ⟨a, (owners a).symm.trans ((congrArg heads.forward owned).trans (heads.right_inverse d)), selected⟩

def equivariantCoverTagHeadLabels (permutation : LabelIso A A) (leftPermutation : LabelIso C C)
    (rightPermutation : LabelIso D D) (heads : LabelIso C D) (first : A → C) (second : A → D)
    (owners : ∀ a, heads.forward (first a) = second a)
    (left : InvariantPredicate leftPermutation) (right : InvariantPredicate rightPermutation)
    (marks : ∀ c, right.val (heads.forward c) ↔ left.val c) :
    LabelIso (EquivariantCoverTagBits permutation leftPermutation first left)
      (EquivariantCoverTagBits permutation rightPermutation second right) :=
  markedSubtypeLabels (LabelIso.identity (InvariantPredicate permutation)) _ _
    (fun bits => cover_tags_head_relabel_iff heads first second owners left.val right.val marks bits.val)

def equivariantQuotientSinkPredicate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (graph : EquivariantQuotientSourcePoolGraph partition) :
    InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  ⟨Sink (headerCondensation (Quotient.mk partition.val) graph.val.val.fst.val),
    invariant_relation_sink_permutation_iff _
      (header_condensation_permutation_invariant (Quotient.mk partition.val) permutation
        (equivariantPartitionBlockPermutation partition) (fun _ => rfl) graph.val.property.1)⟩

abbrev EquivariantQuotientSinkReturnBits {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (graph : EquivariantQuotientSourcePoolGraph partition) :=
  EquivariantCoverTagBits permutation (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val) (equivariantQuotientSinkPredicate partition graph)

noncomputable def equivariantQuotientSinkReturnBitsListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (graph : EquivariantQuotientSourcePoolGraph partition) : FiniteListing (EquivariantQuotientSinkReturnBits partition graph) :=
  equivariantCoverTagBitsListing vertices permutation (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val) (equivariantQuotientSinkPredicate partition graph)

theorem equivariant_pointed_quotient_sink_iff {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) (c : PartitionRoot partition.val) :
    (equivariantQuotientSinkPredicate (equivariantPointedComplementPartition permutation fixed partition)
      ((equivariantPointedQuotientPoolGraphLabels permutation fixed partition).forward graph)).val
      ((pointedPartitionQuotientHeaderLabels partition.val).forward c) ↔
    (equivariantPointedPartitionSinkPredicate permutation fixed partition graph).val c :=
  relabeled_header_sink_iff (LabelIso.identity (RootComplement h)) (pointedPartitionQuotientHeaderLabels partition.val)
    (regionAssemblyHeaderOwner partition.val) (Quotient.mk (pointedComplementSetoid partition.val))
    (pointed_quotient_header_owner partition.val) graph.val.val.fst.val c

def equivariantPointedQuotientReturnLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    LabelIso (EquivariantPartitionSinkReturnBits permutation fixed partition graph)
      (EquivariantQuotientSinkReturnBits (equivariantPointedComplementPartition permutation fixed partition)
        ((equivariantPointedQuotientPoolGraphLabels permutation fixed partition).forward graph)) :=
  (equivariantPartitionSinkCoverLabels permutation fixed partition graph).trans
    (equivariantCoverTagHeadLabels (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
      (pointedPartitionQuotientHeaderLabels partition.val) (regionAssemblyHeaderOwner partition.val)
      (Quotient.mk (pointedComplementSetoid partition.val)) (pointed_quotient_header_owner partition.val)
      (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)
      (equivariantQuotientSinkPredicate (equivariantPointedComplementPartition permutation fixed partition)
        ((equivariantPointedQuotientPoolGraphLabels permutation fixed partition).forward graph))
      (equivariant_pointed_quotient_sink_iff permutation fixed partition graph))

theorem equivariant_pointed_quotient_return_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩ =
      finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing (subtypeListing vertices (fun v => v ≠ h))
        (equivariantPointedComplementPartition permutation fixed partition)
        ((equivariantPointedQuotientPoolGraphLabels permutation fixed partition).forward graph)⟩ := by
  let labels := equivariantPointedQuotientReturnLabels permutation fixed partition graph
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def EquivariantQuotientSinkReturnKernel (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (graph : EquivariantQuotientSourcePoolGraph partition) : Nat :=
  EquivariantCoverTagOrbitKernel vertices (quotientListing vertices partition.val) permutation
    (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val) (fun _ => rfl)
    (equivariantQuotientSinkPredicate partition graph)

theorem equivariant_quotient_sink_return_kernel_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (graph : EquivariantQuotientSourcePoolGraph partition) :
    finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing vertices partition graph⟩ =
      EquivariantQuotientSinkReturnKernel vertices partition graph :=
  equivariant_cover_tag_bits_kernel_count vertices (quotientListing vertices partition.val) permutation
    (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val) (fun _ => rfl)
    (equivariantQuotientSinkPredicate partition graph) (fun block _ => by
      induction block using Quotient.inductionOn with
      | h v => exact ⟨v, rfl⟩)

end ReducibleFlow.Formal

