module
public import EquivariantRootedPartitionSplit
public import RootedHeaderPoolCounting
public import EquivariantSourcePoolComponentFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootedSplitPoolPermutation (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v)) :
    LabelIso {v : V // data.fst.val v} {v : V // data.fst.val v} :=
  invariantSubsetPermutation permutation ⟨data.fst.val, invariant⟩

theorem rooted_split_pointed_owner_commutes (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    ∀ v, data.snd.owner ((protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)).forward v) =
      (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)).forward (data.snd.owner v) := by
  intro v
  cases v with
  | none => exact data.snd.root.trans (congrArg (protectedOptionLabels _).forward data.snd.root).symm
  | some v =>
    change data.snd.owner (some ((rootedSplitComplementPermutation permutation data invariant).forward v)) = _
    rw [ordinary_pointed_owner_some, ordinary_pointed_owner_some, outside v]
    rfl

noncomputable def rootedSplitPointedPartition (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    EquivariantPointedPartition (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)) none :=
  ⟨data.snd, rooted_split_pointed_owner_commutes permutation data invariant outside⟩

noncomputable def rootedSplitOutsideHeadPermutation (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v)) :
    LabelIso (PartitionRoot data.snd) (PartitionRoot data.snd) :=
  pointedPartitionRootPermutation data.snd (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant))
    rfl (rooted_split_pointed_owner_commutes permutation data invariant outside)

theorem rooted_split_head_step_value (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (c : PartitionRoot data.snd) :
    optionNonrootValue ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c).val
      ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c).property.1 =
        (rootedSplitComplementPermutation permutation data invariant).forward (optionNonrootValue c.val c.property.1) := by
  apply Option.some.inj
  exact (option_nonroot_value_some
    ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c).val
    ((rootedSplitOutsideHeadPermutation permutation data invariant outside).forward c).property.1).symm.trans
    (congrArg (protectedOptionLabels (rootedSplitComplementPermutation permutation data invariant)).forward
      (option_nonroot_value_some c.val c.property.1))

theorem joined_rooted_split_tails_permutation_commute (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (tail : Sum {v : V // data.fst.val v} (AnchorSetoidComplement data.fst)) :
    (joinedRootedTailLabels data).forward
      (((rootedSplitPoolPermutation permutation data invariant).sum
        (rootedSplitComplementPermutation permutation data invariant)).forward tail) =
      permutation.forward ((joinedRootedTailLabels data).forward tail) := by
  cases tail <;> rfl

theorem joined_rooted_split_heads_permutation_commute (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (head : Sum Unit (PartitionRoot data.snd)) :
    (joinedRootedHeaderLabels data).forward
      ((sourceRootPoolPermutation.sum (rootedSplitOutsideHeadPermutation permutation data invariant outside)).forward head) =
      (rootedHeaderPermutation (joinRootedHeaderPartition data) permutation
        (joined_rooted_header_commutes_of_split permutation fixed data invariant outside)).forward
          ((joinedRootedHeaderLabels data).forward head) := by
  cases head with
  | inl tag =>
    cases tag
    exact Subtype.ext fixed.symm
  | inr c =>
    apply Subtype.ext
    exact congrArg (fun v : AnchorSetoidComplement data.fst => v.val)
      (rooted_split_head_step_value permutation data invariant outside c)

theorem rooted_split_outside_owner_permutation_commutes (permutation : LabelIso V V) {h : V}
    (data : RootedHeaderSplitPartition V h)
    (invariant : ∀ v, data.fst.val v ↔ data.fst.val (permutation.forward v))
    (outside : ∀ v, ordinaryPointedOwner data.snd ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitComplementPermutation permutation data invariant).forward (ordinaryPointedOwner data.snd v))
    (v : AnchorSetoidComplement data.fst) :
    rootedSplitOutsideHeaderOwner data ((rootedSplitComplementPermutation permutation data invariant).forward v) =
      (rootedSplitOutsideHeadPermutation permutation data invariant outside).forward (rootedSplitOutsideHeaderOwner data v) := by
  apply Subtype.ext
  exact congrArg some (outside v)

end ReducibleFlow.Formal

