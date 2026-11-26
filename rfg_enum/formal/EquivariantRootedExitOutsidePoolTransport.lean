module
public import EquivariantRootedOutsidePoolTransport
public import EquivariantPointedCoReachQuotient

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem equivariant_rooted_exit_outside_pool_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (exit : V) (away : ¬ data.fst.val exit) :
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing (subtypeListing vertices data.fst.val)
      (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
      (rootedSplitOutsideHeaderOwner data) (rootedSplitComplementPermutation permutation data invariant)
      (rootedSplitOutsideHeadPermutation permutation data invariant outside)
      (rootedSplitPoolPermutation permutation data invariant) (rootedSplitOutsideHeaderOwner data ⟨exit, away⟩)⟩ =
      finiteCardinality ⟨equivariantPointedPartitionCoReachPoolGraphListing (subtypeListing vertices data.fst.val)
        (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v)))
        (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
        (rootedSplitPointedPartition permutation data invariant outside)
        (rootedSplitPoolPermutation permutation data invariant) ⟨some ⟨exit, away⟩, by simp⟩⟩ :=
  equivariant_coreach_pointed_pool_count_relabel (subtypeListing vertices data.fst.val)
    (subtypeListing vertices (fun v => ¬ data.fst.val v))
    (subtypeListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) (fun v => v ≠ none))
    (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
    (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
    (someNonrootLabels (AnchorSetoidComplement data.fst)) (LabelIso.identity (PartitionRoot data.snd))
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
    (rootedSplitOutsideHeaderOwner data ⟨exit, away⟩)
    (regionAssemblyHeaderOwner data.snd ⟨some ⟨exit, away⟩, by simp⟩)
    (rooted_split_outside_header_owners_commute data ⟨exit, away⟩)

end ReducibleFlow.Formal

