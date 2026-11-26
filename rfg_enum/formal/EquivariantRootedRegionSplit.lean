module
public import EquivariantRootedHeaderBijection
public import SingleMarkedPi

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_region_value_iff {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) {c d : RootedHeader partition} (same : c = d)
    (a b : RootedHeaderFiber partition c) (first second : RootedHeaderFiber partition d)
    (left : a.val = first.val) (right : b.val = second.val) :
    (regions c).val a b ↔ (regions d).val first second := by
  cases same
  have firstEq : a = first := Subtype.ext left
  have secondEq : b = second := Subtype.ext right
  subst first
  subst second
  exact Iff.rfl

theorem rooted_header_permutation_fixes_root {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :
    (rootedHeaderPermutation partition.val permutation partition.property).forward (rootedHeaderRoot partition.val) =
      rootedHeaderRoot partition.val := Subtype.ext fixed

def rootedHeaderRootFiberPermutation {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :
    LabelIso (RootedHeaderFiber partition.val (rootedHeaderRoot partition.val))
      (RootedHeaderFiber partition.val (rootedHeaderRoot partition.val)) :=
  invariantSubsetPermutation permutation
    (rootedHeaderRootInvariantPredicate partition.val permutation fixed partition.property)

abbrev RootedHeaderOtherRegions {h : V} (partition : RootedHeaderPartition V h) :=
  ∀ c : RootComplement (rootedHeaderRoot partition),
    StrongRootedGraph (RootedHeaderFiber partition c.val) (rootedHeaderFiberRoot partition c.val)

def rootedHeaderOtherPermutation {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :
    LabelIso (RootComplement (rootedHeaderRoot partition.val)) (RootComplement (rootedHeaderRoot partition.val)) :=
  fixedRootComplementPermutation (rootedHeaderPermutation partition.val permutation partition.property)
    (rootedHeaderRoot partition.val) (rooted_header_permutation_fixes_root permutation fixed partition)

def RootedHeaderOtherRegionsInvariant {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (regions : RootedHeaderOtherRegions partition.val) : Prop :=
  ∀ c a b, (regions c).val a b ↔
    (regions ((rootedHeaderOtherPermutation permutation fixed partition).forward c)).val
      ((rootedHeaderFiberStep partition.val permutation partition.property c.val).forward a)
      ((rootedHeaderFiberStep partition.val permutation partition.property c.val).forward b)

abbrev EquivariantRootedOtherRegions {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :=
  {regions : RootedHeaderOtherRegions partition.val // RootedHeaderOtherRegionsInvariant permutation fixed partition regions}

noncomputable def rootedHeaderOtherRegionListing {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) : FiniteListing (RootedHeaderOtherRegions partition) :=
  piListing (subtypeListing (rootedHeaderListing vertices partition) (fun c => c ≠ rootedHeaderRoot partition))
    (fun c => strongRootedGraphListing (rootedHeaderFiberListing vertices partition c.val) (rootedHeaderFiberRoot partition c.val))
    (fun c => flatToStrongRootedGraph (starFlatGraph (rootedHeaderFiberListing vertices partition c.val)
      (rootedHeaderFiberRoot partition c.val)))

noncomputable def equivariantRootedOtherRegionListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantRootedHeaderPartition permutation h) :
    FiniteListing (EquivariantRootedOtherRegions permutation fixed partition) :=
  subtypeListing (rootedHeaderOtherRegionListing vertices partition.val) _

abbrev EquivariantRootedRootRegion {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :=
  EquivariantStrongRootedGraph (rootedHeaderRootFiberPermutation permutation fixed partition)
    (rootedHeaderFiberRoot partition.val (rootedHeaderRoot partition.val))

noncomputable def equivariantRootedRootRegionListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantRootedHeaderPartition permutation h) :
    FiniteListing (EquivariantRootedRootRegion permutation fixed partition) :=
  equivariantStrongRootedGraphListing
    (rootedHeaderFiberListing vertices partition.val (rootedHeaderRoot partition.val))
    (rootedHeaderRootFiberPermutation permutation fixed partition)
    (rootedHeaderFiberRoot partition.val (rootedHeaderRoot partition.val))

theorem rooted_header_invariant_root_region {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (regions : EquivariantRootedHeaderRegions permutation partition) :
    PermutationInvariant (rootedHeaderRootFiberPermutation permutation fixed partition)
      (regions.val (rootedHeaderRoot partition.val)).val := by
  intro a b
  exact (regions.property (rootedHeaderRoot partition.val) a b).trans
    (rooted_header_region_value_iff partition.val regions.val
      (rooted_header_permutation_fixes_root permutation fixed partition)
      ((rootedHeaderFiberStep partition.val permutation partition.property (rootedHeaderRoot partition.val)).forward a)
      ((rootedHeaderFiberStep partition.val permutation partition.property (rootedHeaderRoot partition.val)).forward b)
      ((rootedHeaderRootFiberPermutation permutation fixed partition).forward a)
      ((rootedHeaderRootFiberPermutation permutation fixed partition).forward b) rfl rfl)

def splitEquivariantRootedRegions {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (regions : EquivariantRootedHeaderRegions permutation partition) :
    EquivariantRootedRootRegion permutation fixed partition × EquivariantRootedOtherRegions permutation fixed partition :=
  (⟨regions.val (rootedHeaderRoot partition.val), rooted_header_invariant_root_region permutation fixed partition regions⟩,
    ⟨fun c => regions.val c.val, fun c a b => regions.property c.val a b⟩)

theorem joined_rooted_region_invariant {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (root : EquivariantRootedRootRegion permutation fixed partition)
    (rest : EquivariantRootedOtherRegions permutation fixed partition) :
    RootedHeaderRegionsInvariant partition.val permutation partition.property
      (joinPiSlot (rootedHeaderRoot partition.val) root.val rest.val) := by
  intro c a b
  by_cases same : c = rootedHeaderRoot partition.val
  · subst c
    have aligned := rooted_header_region_value_iff partition.val
      (joinPiSlot (rootedHeaderRoot partition.val) root.val rest.val)
      (rooted_header_permutation_fixes_root permutation fixed partition)
      ((rootedHeaderFiberStep partition.val permutation partition.property (rootedHeaderRoot partition.val)).forward a)
      ((rootedHeaderFiberStep partition.val permutation partition.property (rootedHeaderRoot partition.val)).forward b)
      ((rootedHeaderRootFiberPermutation permutation fixed partition).forward a)
      ((rootedHeaderRootFiberPermutation permutation fixed partition).forward b) rfl rfl
    rw [join_pi_slot_at] at aligned
    rw [join_pi_slot_at]
    exact (root.property a b).trans aligned.symm
  · let header : RootComplement (rootedHeaderRoot partition.val) := ⟨c, same⟩
    change ((joinPiSlot (rootedHeaderRoot partition.val) root.val rest.val : RootedHeaderRegions partition.val) header.val).val a b ↔
      ((joinPiSlot (rootedHeaderRoot partition.val) root.val rest.val : RootedHeaderRegions partition.val)
        ((rootedHeaderOtherPermutation permutation fixed partition).forward header).val).val
        ((rootedHeaderFiberStep partition.val permutation partition.property header.val).forward a)
        ((rootedHeaderFiberStep partition.val permutation partition.property header.val).forward b)
    rw [join_pi_slot_other _ _ _ header,
      join_pi_slot_other _ _ _ ((rootedHeaderOtherPermutation permutation fixed partition).forward header)]
    exact rest.property header a b

noncomputable def joinEquivariantRootedRegions {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (data : EquivariantRootedRootRegion permutation fixed partition × EquivariantRootedOtherRegions permutation fixed partition) :
    EquivariantRootedHeaderRegions permutation partition :=
  ⟨joinPiSlot (rootedHeaderRoot partition.val) data.fst.val data.snd.val,
    joined_rooted_region_invariant permutation fixed partition data.fst data.snd⟩

theorem equivariant_rooted_regions_join_split {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (regions : EquivariantRootedHeaderRegions permutation partition) :
    joinEquivariantRootedRegions permutation fixed partition
      (splitEquivariantRootedRegions permutation fixed partition regions) = regions := by
  apply Subtype.ext
  change joinPiSlot (rootedHeaderRoot partition.val)
    (regions.val (rootedHeaderRoot partition.val)) (fun c => regions.val c.val) = regions.val
  funext c
  by_cases same : c = rootedHeaderRoot partition.val
  · subst c
    exact join_pi_slot_at _ _ _
  · exact join_pi_slot_other _ _ _ ⟨c, same⟩

theorem equivariant_rooted_regions_split_join {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h)
    (data : EquivariantRootedRootRegion permutation fixed partition × EquivariantRootedOtherRegions permutation fixed partition) :
    splitEquivariantRootedRegions permutation fixed partition
      (joinEquivariantRootedRegions permutation fixed partition data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    change (joinPiSlot (rootedHeaderRoot partition.val) data.fst.val data.snd.val : RootedHeaderRegions partition.val)
      (rootedHeaderRoot partition.val) = data.fst.val
    exact join_pi_slot_at _ _ _
  · apply Subtype.ext
    change (fun c : RootComplement (rootedHeaderRoot partition.val) =>
      (joinPiSlot (rootedHeaderRoot partition.val) data.fst.val data.snd.val : RootedHeaderRegions partition.val) c.val) = data.snd.val
    funext c
    exact join_pi_slot_other _ _ _ c

noncomputable def equivariantRootedRegionSplitLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :
    LabelIso (EquivariantRootedHeaderRegions permutation partition)
      (EquivariantRootedRootRegion permutation fixed partition × EquivariantRootedOtherRegions permutation fixed partition) :=
  ⟨splitEquivariantRootedRegions permutation fixed partition, joinEquivariantRootedRegions permutation fixed partition,
    equivariant_rooted_regions_join_split permutation fixed partition,
    equivariant_rooted_regions_split_join permutation fixed partition⟩

theorem equivariant_rooted_regions_root_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (partition : EquivariantRootedHeaderPartition permutation h) :
    finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ =
      finiteCardinality ⟨equivariantRootedRootRegionListing vertices permutation fixed partition⟩ *
        finiteCardinality ⟨equivariantRootedOtherRegionListing vertices permutation fixed partition⟩ := by
  let labels := equivariantRootedRegionSplitLabels permutation fixed partition
  exact (cardinality_bijection _
    ⟨productListing (equivariantRootedRootRegionListing vertices permutation fixed partition)
      (equivariantRootedOtherRegionListing vertices permutation fixed partition)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_product _ _ _)

end ReducibleFlow.Formal

