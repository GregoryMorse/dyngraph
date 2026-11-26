module
public import EquivariantRootedRegionSplit
public import EquivariantRootedSplitPoolCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem equivariant_rooted_split_root_region_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    finiteCardinality ⟨equivariantRootedRootRegionListing vertices permutation fixed
      (joinedEquivariantRootedPartition permutation fixed data invariant outside)⟩ =
      finiteCardinality ⟨equivariantStrongRootedGraphListing (subtypeListing vertices data.fst.val)
        (rootedSplitPoolPermutation permutation data invariant) ⟨h, data.fst.property⟩⟩ :=
  equivariant_region_count_relabel (joinedRootedRootFiberLabels data)
    (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data)))
    (subtypeListing vertices data.fst.val) (joined_rooted_root_fiber_root data)
    (rootedHeaderRootFiberPermutation permutation fixed
      (joinedEquivariantRootedPartition permutation fixed data invariant outside))
    (rootedSplitPoolPermutation permutation data invariant) (fun _ => Subtype.ext rfl)

theorem equivariantRootedSplitBlockInvariant (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedSplitPartition permutation h) :
    ∀ v, data.val.fst.val v ↔ data.val.fst.val (permutation.forward v) :=
  Classical.choose data.property

theorem equivariant_rooted_split_outside_covariance (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedSplitPartition permutation h) :
    ∀ v, ordinaryPointedOwner data.val.snd
      ((rootedSplitComplementPermutation permutation data.val (equivariantRootedSplitBlockInvariant permutation data)).forward v) =
      (rootedSplitComplementPermutation permutation data.val (equivariantRootedSplitBlockInvariant permutation data)).forward
        (ordinaryPointedOwner data.val.snd v) := Classical.choose_spec data.property

noncomputable def equivariantRootedSplitFactorWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : EquivariantRootedSplitPartition permutation h) : Nat :=
  let invariant := equivariantRootedSplitBlockInvariant permutation data
  let outside := equivariant_rooted_split_outside_covariance permutation data
  let partition := joinedEquivariantRootedPartition permutation fixed data.val invariant outside
  finiteCardinality ⟨equivariantStrongRootedGraphListing (subtypeListing vertices data.val.fst.val)
    (rootedSplitPoolPermutation permutation data.val invariant) ⟨h, data.val.fst.property⟩⟩ *
    finiteCardinality ⟨equivariantRootedOtherRegionListing vertices permutation fixed partition⟩ *
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing (subtypeListing vertices data.val.fst.val)
      (subtypeListing vertices (fun v => ¬ data.val.fst.val v))
      (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.val.fst.val v))) data.val.snd)
      (rootedSplitOutsideHeaderOwner data.val)
      (rootedSplitComplementPermutation permutation data.val invariant)
      (rootedSplitOutsideHeadPermutation permutation data.val invariant outside)
      (rootedSplitPoolPermutation permutation data.val invariant)⟩

theorem equivariant_rooted_split_fixed_factor_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : EquivariantRootedSplitPartition permutation h) :
    let partition := (equivariantRootedSplitPartitionLabels permutation h fixed).backward data
    finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
      finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation partition⟩ =
        equivariantRootedSplitFactorWeight vertices permutation fixed data := by
  let invariant := equivariantRootedSplitBlockInvariant permutation data
  let outside := equivariant_rooted_split_outside_covariance permutation data
  let partition := joinedEquivariantRootedPartition permutation fixed data.val invariant outside
  change finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
    finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation partition⟩ = _
  rw [equivariant_rooted_regions_root_factor vertices permutation fixed partition,
    equivariant_rooted_split_root_region_count vertices permutation fixed data.val invariant outside,
    equivariant_rooted_split_header_pool_count vertices permutation fixed data.val invariant outside]
  rfl

/-- Literal fixed R-graphs are counted by invariant root blocks carrying
W-regions, the remaining invariant local regions, and the reached pool
header graphs. The pool consists of every vertex of the root block. -/
theorem actual_rooted_fixed_root_block_pool_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length =
      ((equivariantRootedSplitPartitionListing vertices permutation h).elements.map
        (equivariantRootedSplitFactorWeight vertices permutation fixed)).sum :=
  (actual_rooted_fixed_split_partition_sum vertices permutation h fixed).trans
    (congrArg List.sum (List.map_congr_left (fun data _ =>
      equivariant_rooted_split_fixed_factor_weight vertices permutation fixed data)))

end ReducibleFlow.Formal

