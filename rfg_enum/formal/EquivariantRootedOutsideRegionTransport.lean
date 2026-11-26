module
public import RootedSplitOtherHeaderLabels

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_other_region_value_iff {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderOtherRegions partition)
    {c d : RootComplement (rootedHeaderRoot partition)} (same : c = d)
    (a b : RootedHeaderFiber partition c.val) (first second : RootedHeaderFiber partition d.val)
    (left : a.val = first.val) (right : b.val = second.val) :
    (regions c).val a b ↔ (regions d).val first second := by
  cases same
  have firstEq : a = first := Subtype.ext left
  have secondEq : b = second := Subtype.ext right
  subst first
  subst second
  exact Iff.rfl

noncomputable def rootedSplitOutsideRegionLabels (vertices : FiniteListing V) {h : V}
    (data : RootedHeaderSplitPartition V h) (c : PartitionRoot data.snd) :
    LabelIso
      (StrongRootedGraph (RootedHeaderFiber (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))
        (rootedHeaderFiberRoot (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c)))
      (StrongRootedGraph (PartitionFiber data.snd c) (partitionFiberRoot data.snd c)) where
  forward := transportStrongRootedGraph (joinedRootedOutsideFiberLabels data c)
    (partitionFiberListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd c)
    (joined_rooted_outside_fiber_root data c)
  backward := transportStrongRootedGraph (joinedRootedOutsideFiberLabels data c).symm
    (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))
    (label_iso_backward_root (joinedRootedOutsideFiberLabels data c) (joined_rooted_outside_fiber_root data c))
  left_inverse graph := Subtype.ext (transported_relation_roundtrip (joinedRootedOutsideFiberLabels data c) graph.val)
  right_inverse graph := Subtype.ext (transported_relation_roundtrip (joinedRootedOutsideFiberLabels data c).symm graph.val)

noncomputable def rootedSplitOtherRegionLabels (vertices : FiniteListing V) {h : V}
    (data : RootedHeaderSplitPartition V h) :
    LabelIso (RootedHeaderOtherRegions (joinRootedHeaderPartition data)) (PartitionRegions data.snd) :=
  (dependentPiReindexLabels (joinedRootedOtherHeaderLabels data)
    (fun c => StrongRootedGraph (RootedHeaderFiber (joinRootedHeaderPartition data) c.val)
      (rootedHeaderFiberRoot (joinRootedHeaderPartition data) c.val))).trans
    (dependentPiFiberwiseLabels _ _ (rootedSplitOutsideRegionLabels vertices data))

theorem rooted_split_other_region_invariant_iff (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (regions : RootedHeaderOtherRegions (joinRootedHeaderPartition data)) :
    PointedPartitionRegionsInvariant data.snd
      (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
      (rooted_split_pointed_owner_commutes permutation data invariant outside)
      ((rootedSplitOtherRegionLabels vertices data).forward regions) ↔
      RootedHeaderOtherRegionsInvariant permutation fixed
        (joinedEquivariantRootedPartition permutation fixed data invariant outside) regions := by
  let partition := joinedEquivariantRootedPartition permutation fixed data invariant outside
  let heads := rootedSplitOutsideHeadPermutation permutation data invariant outside
  let labels := joinedRootedOtherHeaderLabels data
  let steps := pointedPartitionFiberStep data.snd
    (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
    (rooted_split_pointed_owner_commutes permutation data invariant outside)
  constructor
  · intro targetInvariant oldHeader a b
    obtain ⟨c, rfl⟩ : ∃ c, labels.forward c = oldHeader :=
      ⟨labels.backward oldHeader, labels.right_inverse oldHeader⟩
    have preserved := targetInvariant c ((joinedRootedOutsideFiberLabels data c).forward a)
      ((joinedRootedOutsideFiberLabels data c).forward b)
    change (regions (labels.forward c)).val
      ((joinedRootedOutsideFiberLabels data c).backward ((joinedRootedOutsideFiberLabels data c).forward a))
      ((joinedRootedOutsideFiberLabels data c).backward ((joinedRootedOutsideFiberLabels data c).forward b)) ↔
      (regions (labels.forward (heads.forward c))).val
        ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward
          ((steps c).forward ((joinedRootedOutsideFiberLabels data c).forward a)))
        ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward
          ((steps c).forward ((joinedRootedOutsideFiberLabels data c).forward b))) at preserved
    rw [(joinedRootedOutsideFiberLabels data c).left_inverse a,
      (joinedRootedOutsideFiberLabels data c).left_inverse b] at preserved
    have leftValues := joined_rooted_outside_fiber_step_backward_value permutation data invariant outside c
      ((joinedRootedOutsideFiberLabels data c).forward a)
    have rightValues := joined_rooted_outside_fiber_step_backward_value permutation data invariant outside c
      ((joinedRootedOutsideFiberLabels data c).forward b)
    rw [(joinedRootedOutsideFiberLabels data c).left_inverse a] at leftValues
    rw [(joinedRootedOutsideFiberLabels data c).left_inverse b] at rightValues
    have aligned := rooted_other_region_value_iff (joinRootedHeaderPartition data) regions
      (joined_rooted_other_headers_permutation_commute permutation fixed data invariant outside c).symm
      ((rootedHeaderFiberStep partition.val permutation partition.property (labels.forward c).val).forward a)
      ((rootedHeaderFiberStep partition.val permutation partition.property (labels.forward c).val).forward b)
      ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward
        ((steps c).forward ((joinedRootedOutsideFiberLabels data c).forward a)))
      ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward
        ((steps c).forward ((joinedRootedOutsideFiberLabels data c).forward b)))
      leftValues.symm rightValues.symm
    exact preserved.trans aligned.symm
  · intro sourceInvariant c a b
    have preserved := sourceInvariant (labels.forward c)
      ((joinedRootedOutsideFiberLabels data c).backward a)
      ((joinedRootedOutsideFiberLabels data c).backward b)
    have aligned := rooted_other_region_value_iff (joinRootedHeaderPartition data) regions
      (joined_rooted_other_headers_permutation_commute permutation fixed data invariant outside c).symm
      ((rootedHeaderFiberStep partition.val permutation partition.property (labels.forward c).val).forward
        ((joinedRootedOutsideFiberLabels data c).backward a))
      ((rootedHeaderFiberStep partition.val permutation partition.property (labels.forward c).val).forward
        ((joinedRootedOutsideFiberLabels data c).backward b))
      ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward ((steps c).forward a))
      ((joinedRootedOutsideFiberLabels data (heads.forward c)).backward ((steps c).forward b))
      (joined_rooted_outside_fiber_step_backward_value permutation data invariant outside c a).symm
      (joined_rooted_outside_fiber_step_backward_value permutation data invariant outside c b).symm
    exact preserved.trans aligned

noncomputable def equivariantRootedOtherRegionLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    LabelIso (EquivariantRootedOtherRegions permutation fixed
      (joinedEquivariantRootedPartition permutation fixed data invariant outside))
      (EquivariantPointedPartitionRegions
        (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
        (rootedSplitPointedPartition permutation data invariant outside)) :=
  markedSubtypeLabels (rootedSplitOtherRegionLabels vertices data) _ _
    (rooted_split_other_region_invariant_iff vertices permutation fixed data invariant outside)

theorem equivariant_rooted_other_region_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    finiteCardinality ⟨equivariantRootedOtherRegionListing vertices permutation fixed
      (joinedEquivariantRootedPartition permutation fixed data invariant outside)⟩ =
      finiteCardinality ⟨equivariantPointedPartitionRegionsListing
        (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v)))
        (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
        (rootedSplitPointedPartition permutation data invariant outside)⟩ := by
  let labels := equivariantRootedOtherRegionLabels vertices permutation fixed data invariant outside
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

