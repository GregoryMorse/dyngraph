module
public import EquivariantRootedExitHeaderComponents
public import EquivariantRootPointedHeaderRelabeling
public import EquivariantRootedSplitPoolCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def equivariantRootedExitSplitPoolLabels (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (exit : V) (away : ¬ data.fst.val exit) :
    LabelIso (EquivariantRootedExitHeaderGraph permutation
      (joinedEquivariantRootedPartition permutation fixed data invariant outside) exit)
      (EquivariantCoReachPointedPoolHeaderGraph (rootedSplitOutsideHeaderOwner data)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)
        (rootedSplitOutsideHeaderOwner data ⟨exit, away⟩)) :=
  (equivariantRootPointedHeaderLabels (joinedRootedTailLabels data) (joinedRootedHeaderLabels data)
    (rootPoolHeaderOwner (rootedSplitOutsideHeaderOwner data)) (rootedHeaderOwner (joinRootedHeaderPartition data))
    (rooted_split_header_owners_commute data)
    (show (joinedRootedHeaderLabels data).forward (.inl ()) = rootedHeaderRoot (joinRootedHeaderPartition data) from rfl)
    (rooted_split_header_owners_commute data (.inr ⟨exit, away⟩))
    ((rootedSplitPoolPermutation permutation data invariant).sum (rootedSplitComplementPermutation permutation data invariant))
    permutation
    (sourceRootPoolPermutation.sum (rootedSplitOutsideHeadPermutation permutation data invariant outside))
    (rootedHeaderPermutation (joinRootedHeaderPartition data) permutation
      (joined_rooted_header_commutes_of_split permutation fixed data invariant outside))
    (joined_rooted_split_tails_permutation_commute permutation data invariant)
    (joined_rooted_split_heads_permutation_commute permutation fixed data invariant outside)).symm.trans
      (equivariantRootPointedFlowPoolLabels (rootedSplitOutsideHeaderOwner data)
        (rootedSplitOutsideHeaderOwner data ⟨exit, away⟩)
        (rootedSplitPoolPermutation permutation data invariant)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside))

theorem equivariant_rooted_exit_split_header_pool_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (exit : V) (away : ¬ data.fst.val exit) :
    finiteCardinality ⟨equivariantRootedExitHeaderGraphListing vertices permutation
      (joinedEquivariantRootedPartition permutation fixed data invariant outside) exit⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing (subtypeListing vertices data.fst.val)
        (subtypeListing vertices (fun v => ¬ data.fst.val v))
        (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
        (rootedSplitOutsideHeaderOwner data)
        (rootedSplitComplementPermutation permutation data invariant)
        (rootedSplitOutsideHeadPermutation permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant)
        (rootedSplitOutsideHeaderOwner data ⟨exit, away⟩)⟩ := by
  let labels := equivariantRootedExitSplitPoolLabels permutation fixed data invariant outside exit away
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

