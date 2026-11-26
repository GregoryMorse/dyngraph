module
public import EquivariantRootedSplitPoolActions
public import EquivariantRootFlowPools
public import EquivariantRootReachableHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def joinedEquivariantRootedPartition (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    EquivariantRootedHeaderPartition permutation h :=
  ⟨joinRootedHeaderPartition data, joined_rooted_header_commutes_of_split permutation fixed data invariant outside⟩

noncomputable def equivariantRootedSplitPoolLabels (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    LabelIso (EquivariantRootedHeaderGraph permutation (joinedEquivariantRootedPartition permutation fixed data invariant outside))
      (EquivariantReachablePoolHeaderGraph (rootedSplitOutsideHeaderOwner data)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)) :=
  (equivariantRootReachableHeaderLabels (joinedRootedTailLabels data) (joinedRootedHeaderLabels data)
    (rootPoolHeaderOwner (rootedSplitOutsideHeaderOwner data)) (rootedHeaderOwner (joinRootedHeaderPartition data))
    (rooted_split_header_owners_commute data)
    (show (joinedRootedHeaderLabels data).forward (.inl ()) = rootedHeaderRoot (joinRootedHeaderPartition data) from rfl)
    ((rootedSplitPoolPermutation permutation data invariant).sum (rootedSplitComplementPermutation permutation data invariant))
    permutation
    (sourceRootPoolPermutation.sum (rootedSplitOutsideHeadPermutation permutation data invariant outside))
    (rootedHeaderPermutation (joinRootedHeaderPartition data) permutation
      (joined_rooted_header_commutes_of_split permutation fixed data invariant outside))
    (joined_rooted_split_tails_permutation_commute permutation data invariant)
    (joined_rooted_split_heads_permutation_commute permutation fixed data invariant outside)).symm.trans
      (equivariantRootFlowPoolLabels (rootedSplitOutsideHeaderOwner data)
        (rootedSplitPoolPermutation permutation data invariant)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside))

theorem equivariant_rooted_split_header_pool_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation
      (joinedEquivariantRootedPartition permutation fixed data invariant outside)⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing (subtypeListing vertices data.fst.val)
        (subtypeListing vertices (fun v => ¬ data.fst.val v))
        (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
        (rootedSplitOutsideHeaderOwner data)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)⟩ := by
  let labels := equivariantRootedSplitPoolLabels permutation fixed data invariant outside
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

