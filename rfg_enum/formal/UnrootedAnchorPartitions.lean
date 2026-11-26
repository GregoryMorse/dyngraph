module
public import PositiveMassRecurrence

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev UnrootedAnchorBlock (V : Type u) (anchor : V) := {block : V → Prop // block anchor}
abbrev AnchorSetoidComplement {anchor : V} (block : UnrootedAnchorBlock V anchor) := {v : V // ¬ block.val v}
abbrev UnrootedAnchorPartitionData (V : Type u) (anchor : V) :=
  Sigma (fun block : UnrootedAnchorBlock V anchor => Setoid (AnchorSetoidComplement block))

def joinedAnchorSetoidRelation {anchor : V} (data : UnrootedAnchorPartitionData V anchor) (a b : V) : Prop :=
  (data.fst.val a ∧ data.fst.val b) ∨
    ∃ (absentA : ¬ data.fst.val a) (absentB : ¬ data.fst.val b),
      data.snd.r ⟨a, absentA⟩ ⟨b, absentB⟩

def joinUnrootedAnchorPartition {anchor : V} (data : UnrootedAnchorPartitionData V anchor) : Setoid V where
  r := joinedAnchorSetoidRelation data
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      by_cases member : data.fst.val a
      · exact Or.inl ⟨member, member⟩
      · exact Or.inr ⟨member, member, data.snd.refl _⟩
    · intro a b related
      rcases related with both | ⟨absentA, absentB, same⟩
      · exact Or.inl ⟨both.2, both.1⟩
      · exact Or.inr ⟨absentB, absentA, data.snd.symm same⟩
    · intro a b c first second
      rcases first with bothFirst | ⟨absentA, absentB, firstRest⟩
      · rcases second with bothSecond | ⟨absentB, _, _⟩
        · exact Or.inl ⟨bothFirst.1, bothSecond.2⟩
        · exact False.elim (absentB bothFirst.2)
      · rcases second with bothSecond | ⟨_, absentC, secondRest⟩
        · exact False.elim (absentB bothSecond.1)
        · exact Or.inr ⟨absentA, absentC, data.snd.trans firstRest secondRest⟩

theorem joined_anchor_class {anchor : V} (data : UnrootedAnchorPartitionData V anchor) (v : V) :
    (joinUnrootedAnchorPartition data).r v anchor ↔ data.fst.val v := by
  constructor
  · intro related
    rcases related with both | ⟨_, absentAnchor, _⟩
    · exact both.1
    · exact False.elim (absentAnchor data.fst.property)
  · intro member
    exact Or.inl ⟨member, data.fst.property⟩

theorem joined_complement_class {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (a b : AnchorSetoidComplement data.fst) :
    (joinUnrootedAnchorPartition data).r a.val b.val ↔ data.snd.r a b := by
  constructor
  · intro related
    rcases related with both | ⟨_, _, same⟩
    · exact False.elim (a.property both.1)
    · exact same
  · intro related
    exact Or.inr ⟨a.property, b.property, related⟩

def splitUnrootedAnchorPartition (anchor : V) (partition : Setoid V) :
    UnrootedAnchorPartitionData V anchor :=
  ⟨⟨fun v => partition.r v anchor, partition.refl anchor⟩,
    ⟨fun a b => partition.r a.val b.val,
      ⟨fun a => partition.refl a.val, fun {_ _} same => partition.symm same,
        fun {_ _ _} first second => partition.trans first second⟩⟩⟩

theorem join_split_unrooted_anchor (anchor : V) (partition : Setoid V) :
    joinUnrootedAnchorPartition (splitUnrootedAnchorPartition anchor partition) = partition := by
  apply partition_ext
  intro a b
  constructor
  · intro related
    rcases related with both | ⟨_, _, same⟩
    · exact partition.trans both.1 (partition.symm both.2)
    · exact same
  · intro related
    by_cases member : partition.r a anchor
    · exact Or.inl ⟨member, partition.trans (partition.symm related) member⟩
    · have absentB : ¬ partition.r b anchor := fun second => member (partition.trans related second)
      exact Or.inr ⟨member, absentB, related⟩

theorem join_unrooted_anchor_injective {anchor : V}
    (first second : UnrootedAnchorPartitionData V anchor)
    (same : joinUnrootedAnchorPartition first = joinUnrootedAnchorPartition second) : first = second := by
  have blocks : first.fst = second.fst := by
    apply Subtype.ext
    funext v
    apply propext
    rw [← joined_anchor_class first v, ← joined_anchor_class second v, same]
  rcases first with ⟨firstBlock, firstRest⟩
  rcases second with ⟨secondBlock, secondRest⟩
  cases blocks
  have rests : firstRest = secondRest := by
    apply partition_ext
    intro a b
    rw [← joined_complement_class ⟨firstBlock, firstRest⟩ a b,
      ← joined_complement_class ⟨firstBlock, secondRest⟩ a b, same]
  cases rests
  rfl

theorem split_join_unrooted_anchor {anchor : V} (data : UnrootedAnchorPartitionData V anchor) :
    splitUnrootedAnchorPartition anchor (joinUnrootedAnchorPartition data) = data :=
  join_unrooted_anchor_injective _ _ (join_split_unrooted_anchor anchor _)

def unrootedAnchorPartitionLabels (V : Type u) (anchor : V) :
    LabelIso (Setoid V) (UnrootedAnchorPartitionData V anchor) :=
  ⟨splitUnrootedAnchorPartition anchor, joinUnrootedAnchorPartition,
    join_split_unrooted_anchor anchor, split_join_unrooted_anchor⟩

noncomputable def unrootedAnchorBlockListing (vertices : FiniteListing V) (anchor : V) :
    FiniteListing (UnrootedAnchorBlock V anchor) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def unrootedAnchorPartitionListing (vertices : FiniteListing V) (anchor : V) :
    FiniteListing (UnrootedAnchorPartitionData V anchor) :=
  sigmaListing (unrootedAnchorBlockListing vertices anchor)
    (fun block => unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v)))

/-- Remove the unique block containing the anchor. This proves the
combinatorial recursion used by anchored numerical block assembly. -/
theorem unrooted_partition_anchor_sum (vertices : FiniteListing V) (anchor : V)
    (weight : Setoid V → Int) :
    ((unrootedPartitionListing vertices).elements.map weight).sum =
      ((unrootedAnchorBlockListing vertices anchor).elements.map (fun block =>
        ((unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v))).elements.map
          (fun rest => weight (joinUnrootedAnchorPartition ⟨block, rest⟩))).sum)).sum := by
  have transported := weighted_sum_relabel_integer (unrootedPartitionListing vertices)
    (unrootedAnchorPartitionListing vertices anchor) (unrootedAnchorPartitionLabels V anchor)
    weight (fun data => weight (joinUnrootedAnchorPartition data))
    (fun partition => congrArg weight (join_split_unrooted_anchor anchor partition).symm)
  exact transported.trans (weighted_sigma_sum_integer (unrootedAnchorBlockListing vertices anchor)
    (fun block => unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v)))
    (fun data => weight (joinUnrootedAnchorPartition data)))

end ReducibleFlow.Formal

