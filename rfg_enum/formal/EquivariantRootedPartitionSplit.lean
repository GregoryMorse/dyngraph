module
public import EquivariantRootedHeaderBijection
public import RootedHeaderPartitionSplit
public import InvariantSubsetPermutations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootedSplitComplementPermutation (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v)) :
    LabelIso (AnchorSetoidComplement data.fst) (AnchorSetoidComplement data.fst) :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation ⟨data.fst.val, invariant⟩)

def RootedSplitPartitionInvariant (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h) : Prop :=
  ∃ invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v),
    ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)

theorem joined_rooted_header_block_invariant (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (commutes : ∀ v, (joinRootedHeaderPartition data).owner (permutation.forward v) =
      permutation.forward ((joinRootedHeaderPartition data).owner v)) :
    ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v) := by
  intro v
  rw [← joined_rooted_header_root_fiber data v, ← joined_rooted_header_root_fiber data (permutation.forward v), commutes v]
  exact ⟨fun member => (congrArg permutation.forward member).trans fixed,
    fun member => label_iso_injective permutation (member.trans fixed.symm)⟩

theorem joined_rooted_header_outside_commutes (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (commutes : ∀ v, (joinRootedHeaderPartition data).owner (permutation.forward v) =
      permutation.forward ((joinRootedHeaderPartition data).owner v))
    (v : AnchorSetoidComplement data.fst) :
    ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v) := by
  apply Subtype.ext
  exact (joined_rooted_header_owner_outside data
    ((rootedSplitComplementPermutation permutation data invariant).forward v)).symm.trans
      ((commutes v.val).trans (congrArg permutation.forward (joined_rooted_header_owner_outside data v)))

theorem joined_rooted_header_commutes_of_split (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    ∀ v, (joinRootedHeaderPartition data).owner (permutation.forward v) =
      permutation.forward ((joinRootedHeaderPartition data).owner v) := by
  intro v
  by_cases member : data.fst.val v
  · change joinedRootedHeaderOwner data (permutation.forward v) = permutation.forward (joinedRootedHeaderOwner data v)
    rw [joined_rooted_header_owner_inside data v member,
      joined_rooted_header_owner_inside data (permutation.forward v) ((invariant v).mp member), fixed]
  · let vertex : AnchorSetoidComplement data.fst := ⟨v, member⟩
    exact (joined_rooted_header_owner_outside data
      ((rootedSplitComplementPermutation permutation data invariant).forward vertex)).trans
        ((congrArg Subtype.val (outside vertex)).trans
          (congrArg permutation.forward (joined_rooted_header_owner_outside data vertex).symm))

theorem joined_rooted_header_equivariant_iff (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h) :
    RootedSplitPartitionInvariant permutation data ↔
      ∀ v, (joinRootedHeaderPartition data).owner (permutation.forward v) =
        permutation.forward ((joinRootedHeaderPartition data).owner v) := by
  constructor
  · rintro ⟨invariant, outside⟩
    exact joined_rooted_header_commutes_of_split permutation fixed data invariant outside
  · intro commutes
    let invariant := joined_rooted_header_block_invariant permutation fixed data commutes
    exact ⟨invariant, joined_rooted_header_outside_commutes permutation data invariant commutes⟩

abbrev EquivariantRootedSplitPartition (permutation : LabelIso V V) (h : V) :=
  {data : RootedHeaderSplitPartition V h // RootedSplitPartitionInvariant permutation data}

noncomputable def equivariantRootedSplitPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedSplitPartition permutation h) :=
  subtypeListing (rootedHeaderSplitPartitionListing vertices h) _

noncomputable def equivariantRootedSplitPartitionLabels (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) :
    LabelIso (EquivariantRootedHeaderPartition permutation h) (EquivariantRootedSplitPartition permutation h) :=
  markedSubtypeLabels (rootedHeaderSplitPartitionLabels V h)
    (fun partition => ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (RootedSplitPartitionInvariant permutation)
    (by
      intro partition
      change RootedSplitPartitionInvariant permutation (splitRootedHeaderPartition partition) ↔ _
      rw [joined_rooted_header_equivariant_iff permutation fixed, rooted_header_partition_join_split])

theorem actual_rooted_fixed_split_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length =
      ((equivariantRootedSplitPartitionListing vertices permutation h).elements.map (fun data =>
        let partition := (equivariantRootedSplitPartitionLabels permutation h fixed).backward data
        finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
          finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation partition⟩)).sum := by
  rw [actual_rooted_fixed_header_partition_sum vertices permutation h fixed]
  exact weighted_sum_relabel _ _ (equivariantRootedSplitPartitionLabels permutation h fixed) _ _
    (fun partition => congrArg (fun partition =>
      finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
        finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation partition⟩)
      ((equivariantRootedSplitPartitionLabels permutation h fixed).left_inverse partition).symm)

end ReducibleFlow.Formal

