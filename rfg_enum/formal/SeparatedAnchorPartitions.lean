module
public import UnrootedAnchorPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev SeparatedUnrootedPartition (V : Type u) (a b : V) :=
  {partition : Setoid V // Quotient.mk partition a ≠ Quotient.mk partition b}

abbrev SeparatedAnchorBlock (V : Type u) (a b : V) :=
  {block : UnrootedAnchorBlock V a // ¬ block.val b}

abbrev SeparatedAnchorPartitionData (V : Type u) (a b : V) :=
  Sigma (fun block : SeparatedAnchorBlock V a b => Setoid (AnchorSetoidComplement block.val))

def forgetSeparatedAnchorData {a b : V} (data : SeparatedAnchorPartitionData V a b) :
    UnrootedAnchorPartitionData V a := ⟨data.fst.val, data.snd⟩

def splitSeparatedAnchorPartition (a b : V) (partition : SeparatedUnrootedPartition V a b) :
    SeparatedAnchorPartitionData V a b :=
  ⟨⟨(splitUnrootedAnchorPartition a partition.val).fst, by
      intro related
      exact partition.property (Quotient.sound (partition.val.symm related))⟩,
    (splitUnrootedAnchorPartition a partition.val).snd⟩

def joinSeparatedAnchorPartition {a b : V} (data : SeparatedAnchorPartitionData V a b) :
    SeparatedUnrootedPartition V a b :=
  ⟨joinUnrootedAnchorPartition (forgetSeparatedAnchorData data), by
    intro same
    have related := Quotient.exact same
    exact data.fst.property ((joined_anchor_class (forgetSeparatedAnchorData data) b).mp
      ((joinUnrootedAnchorPartition (forgetSeparatedAnchorData data)).symm related))⟩

theorem forget_split_separated_anchor (a b : V) (partition : SeparatedUnrootedPartition V a b) :
    forgetSeparatedAnchorData (splitSeparatedAnchorPartition a b partition) =
      splitUnrootedAnchorPartition a partition.val := rfl

theorem separated_anchor_data_injective {a b : V}
    (first second : SeparatedAnchorPartitionData V a b)
    (same : forgetSeparatedAnchorData first = forgetSeparatedAnchorData second) : first = second := by
  have blocks : first.fst = second.fst := Subtype.ext (congrArg Sigma.fst same)
  rcases first with ⟨firstBlock, firstRest⟩
  rcases second with ⟨secondBlock, secondRest⟩
  cases blocks
  have rests : firstRest = secondRest := by
    have value : (⟨firstBlock.val, firstRest⟩ : UnrootedAnchorPartitionData V a) =
        ⟨firstBlock.val, secondRest⟩ := same
    exact eq_of_heq (Sigma.mk.inj value).2
  cases rests
  rfl

theorem join_split_separated_anchor (a b : V) (partition : SeparatedUnrootedPartition V a b) :
    joinSeparatedAnchorPartition (splitSeparatedAnchorPartition a b partition) = partition := by
  apply Subtype.ext
  exact join_split_unrooted_anchor a partition.val

theorem split_join_separated_anchor {a b : V} (data : SeparatedAnchorPartitionData V a b) :
    splitSeparatedAnchorPartition a b (joinSeparatedAnchorPartition data) = data := by
  apply separated_anchor_data_injective
  exact split_join_unrooted_anchor (forgetSeparatedAnchorData data)

def separatedAnchorPartitionLabels (V : Type u) (a b : V) :
    LabelIso (SeparatedUnrootedPartition V a b) (SeparatedAnchorPartitionData V a b) :=
  ⟨splitSeparatedAnchorPartition a b, joinSeparatedAnchorPartition,
    join_split_separated_anchor a b, split_join_separated_anchor⟩

noncomputable def separatedPartitionListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (SeparatedUnrootedPartition V a b) :=
  subtypeListing (unrootedPartitionListing vertices) _

noncomputable def separatedAnchorBlockListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (SeparatedAnchorBlock V a b) :=
  subtypeListing (unrootedAnchorBlockListing vertices a) _

noncomputable def separatedAnchorPartitionListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (SeparatedAnchorPartitionData V a b) :=
  sigmaListing (separatedAnchorBlockListing vertices a b)
    (fun block => unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))

theorem separated_partition_anchor_sum (vertices : FiniteListing V) (a b : V)
    (weight : SeparatedUnrootedPartition V a b → Int) :
    ((separatedPartitionListing vertices a b).elements.map weight).sum =
      ((separatedAnchorBlockListing vertices a b).elements.map (fun block =>
        ((unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val.val v))).elements.map
          (fun rest => weight (joinSeparatedAnchorPartition ⟨block, rest⟩))).sum)).sum := by
  have transported := weighted_sum_relabel_integer (separatedPartitionListing vertices a b)
    (separatedAnchorPartitionListing vertices a b) (separatedAnchorPartitionLabels V a b)
    weight (fun data => weight (joinSeparatedAnchorPartition data))
    (fun partition => congrArg weight (join_split_separated_anchor a b partition).symm)
  exact transported.trans (weighted_sigma_sum_integer (separatedAnchorBlockListing vertices a b)
    (fun block => unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (fun data => weight (joinSeparatedAnchorPartition data)))

def separatedComplementMark {a b : V} (block : SeparatedAnchorBlock V a b) :
    AnchorSetoidComplement block.val := ⟨b, block.property⟩

/-- Every separated partition is enumerated exactly once by its two marked blocks and the
remaining ordinary partition. This decomposition does not retain a partition search in the
recursive numerical evaluator. -/
theorem separated_partition_two_anchor_sum (vertices : FiniteListing V) (a b : V)
    (weight : SeparatedUnrootedPartition V a b → Int) :
    ((separatedPartitionListing vertices a b).elements.map weight).sum =
      ((separatedAnchorBlockListing vertices a b).elements.map (fun first =>
        let complement := subtypeListing vertices (fun v => ¬ first.val.val v)
        ((unrootedAnchorBlockListing complement (separatedComplementMark first)).elements.map (fun second =>
          ((unrootedPartitionListing (subtypeListing complement (fun v => ¬ second.val v))).elements.map
            (fun rest => weight (joinSeparatedAnchorPartition
              ⟨first, joinUnrootedAnchorPartition ⟨second, rest⟩⟩))).sum)).sum)).sum := by
  rw [separated_partition_anchor_sum vertices a b weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  exact unrooted_partition_anchor_sum
    (subtypeListing vertices (fun v => ¬ first.val.val v)) (separatedComplementMark first)
    (fun rest => weight (joinSeparatedAnchorPartition ⟨first, rest⟩))

end ReducibleFlow.Formal

