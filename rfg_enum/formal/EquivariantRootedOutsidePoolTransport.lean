module
public import EquivariantRootedOutsideRegionTransport
public import EquivariantPointedPoolQuotient

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def equivariantRootedOutsidePoolLabels (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    LabelIso (EquivariantReachablePoolHeaderGraph (rootedSplitOutsideHeaderOwner data)
      (rootedSplitComplementPermutation permutation data invariant)
      (rootedSplitOutsideHeadPermutation permutation data invariant outside)
      (rootedSplitPoolPermutation permutation data invariant))
      (EquivariantPointedPartitionGeneralPoolGraph
        (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
        (rootedSplitPointedPartition permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)) :=
  equivariantReachableHeaderTransportLabels (someNonrootLabels (AnchorSetoidComplement data.fst))
    (LabelIso.identity (PartitionRoot data.snd))
    (rootedSplitOutsideHeaderOwner data) (regionAssemblyHeaderOwner data.snd)
    (rooted_split_outside_header_owners_commute data)
    (rootedSplitComplementPermutation permutation data invariant)
    (fixedRootComplementPermutation
      (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) none rfl)
    (rootedSplitOutsideHeadPermutation permutation data invariant outside)
    (pointedPartitionRootPermutation data.snd
      (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
      (rooted_split_pointed_owner_commutes permutation data invariant outside))
    (rootedSplitPoolPermutation permutation data invariant) (fun _ => Subtype.ext rfl) (fun _ => rfl)

theorem equivariant_rooted_outside_pool_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing (subtypeListing vertices data.fst.val)
      (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
      (rootedSplitOutsideHeaderOwner data) (rootedSplitComplementPermutation permutation data invariant)
      (rootedSplitOutsideHeadPermutation permutation data invariant outside)
      (rootedSplitPoolPermutation permutation data invariant)⟩ =
      finiteCardinality ⟨equivariantPointedPartitionGeneralPoolGraphListing (subtypeListing vertices data.fst.val)
        (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v)))
        (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
        (rootedSplitPointedPartition permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)⟩ := by
  let labels := equivariantRootedOutsidePoolLabels permutation data invariant outside
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

