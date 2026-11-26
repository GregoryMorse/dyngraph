module
public import EquivariantRootedFixedRootFactorization
public import DependentPiLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def joinedRootedOtherHeader {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) : RootComplement (rootedHeaderRoot (joinRootedHeaderPartition data)) :=
  ⟨joinedRootedOutsideHeader data c, fun same =>
    joined_rooted_outside_header_not_root data c (congrArg Subtype.val same)⟩

theorem joined_rooted_other_header_surjective {h : V} (data : RootedHeaderSplitPartition V h)
    (c : RootComplement (rootedHeaderRoot (joinRootedHeaderPartition data))) :
    ∃ source, joinedRootedOtherHeader data source = c := by
  have same := (joinedRootedHeaderLabels data).right_inverse c.val
  cases tag : (joinedRootedHeaderLabels data).backward c.val with
  | inl tagValue =>
    cases tagValue
    rw [tag] at same
    exact False.elim (c.property same.symm)
  | inr source =>
    rw [tag] at same
    exact ⟨source, Subtype.ext same⟩

noncomputable def joinedRootedOtherHeaderLabels {h : V} (data : RootedHeaderSplitPartition V h) :
    LabelIso (PartitionRoot data.snd) (RootComplement (rootedHeaderRoot (joinRootedHeaderPartition data))) where
  forward := joinedRootedOtherHeader data
  backward c := Classical.choose (joined_rooted_other_header_surjective data c)
  left_inverse c := by
    have same := congrArg Subtype.val (Classical.choose_spec
      (joined_rooted_other_header_surjective data (joinedRootedOtherHeader data c)))
    exact Sum.inr.inj (label_iso_injective (joinedRootedHeaderLabels data) same)
  right_inverse c := Classical.choose_spec (joined_rooted_other_header_surjective data c)

theorem joined_rooted_other_headers_permutation_commute (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (c : PartitionRoot data.snd) :
    (joinedRootedOtherHeaderLabels data).forward
      ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c) =
      (rootedHeaderOtherPermutation permutation fixed
        (joinedEquivariantRootedPartition permutation fixed data invariant outside)).forward
          ((joinedRootedOtherHeaderLabels data).forward c) := by
  apply Subtype.ext
  exact joined_rooted_split_heads_permutation_commute permutation fixed data invariant outside (.inr c)

theorem protected_option_nonroot_value {W : Type u} (labels : LabelIso W W)
    (value : Option W) (different : value ≠ none)
    (nextDifferent : (protectedOptionLabels labels).forward value ≠ none) :
    optionNonrootValue ((protectedOptionLabels labels).forward value) nextDifferent =
      labels.forward (optionNonrootValue value different) := by
  cases value with
  | none => exact False.elim (different rfl)
  | some vertex => rfl

theorem joined_rooted_outside_fiber_step_backward_value (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (c : PartitionRoot data.snd) (a : PartitionFiber data.snd c) :
    ((joinedRootedOutsideFiberLabels data
      ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c)).backward
        ((pointedPartitionFiberStep data.snd
          (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
          (rooted_split_pointed_owner_commutes permutation data invariant outside) c).forward a)).val =
      permutation.forward ((joinedRootedOutsideFiberLabels data c).backward a).val := by
  exact congrArg (fun vertex : AnchorSetoidComplement data.fst => vertex.val)
    (protected_option_nonroot_value (rootedSplitComplementPermutation permutation data invariant) a.val
      (partition_fiber_ne_root data.snd c a)
      (partition_fiber_ne_root data.snd
        ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c)
        ((pointedPartitionFiberStep data.snd
          (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) rfl
          (rooted_split_pointed_owner_commutes permutation data invariant outside) c).forward a)))

end ReducibleFlow.Formal

