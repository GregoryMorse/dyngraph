module
public import TwoProtectedAssignedKernels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def twoProtectedOrdinaryMassState (vertices : FiniteListing V) (partition : Setoid V)
    (a b : V) (assigned : Quotient partition → Nat) : List Nat :=
  sortedMassList ((ordinaryTwoMarkListing (quotientListing vertices partition)
    (Quotient.mk partition a) (Quotient.mk partition b)).elements.map (fun block => assigned block.val))

noncomputable def anchorTwoOrdinaryQuotientLabels (a b : V) (data : SeparatedAnchorPartitionData V a b) :
    LabelIso (OrdinaryTwoMark (Quotient.mk (joinSeparatedAnchorPartition data).val a)
      (Quotient.mk (joinSeparatedAnchorPartition data).val b))
      (RootComplement (Quotient.mk data.snd (separatedComplementMark data.fst))) := by
  let anchorData : UnrootedAnchorPartitionData V a := ⟨data.fst.val, data.snd⟩
  let labels := anchorOrdinaryQuotientLabels anchorData
  let forward : OrdinaryTwoMark (Quotient.mk (joinUnrootedAnchorPartition anchorData) a)
      (Quotient.mk (joinUnrootedAnchorPartition anchorData) b) →
      RootComplement (Quotient.mk data.snd (separatedComplementMark data.fst)) := fun block =>
    ⟨labels.forward ⟨block.val, block.property.1⟩, by
      intro same
      have back := congrArg Subtype.val (labels.left_inverse ⟨block.val, block.property.1⟩)
      change anchorComplementQuotient anchorData (labels.forward ⟨block.val, block.property.1⟩) = block.val at back
      rw [same] at back
      exact block.property.2 back.symm⟩
  let backward : RootComplement (Quotient.mk data.snd (separatedComplementMark data.fst)) →
      OrdinaryTwoMark (Quotient.mk (joinUnrootedAnchorPartition anchorData) a)
        (Quotient.mk (joinUnrootedAnchorPartition anchorData) b) := fun block =>
    ⟨anchorComplementQuotient anchorData block.val,
      anchor_complement_quotient_not_anchor anchorData block.val, by
        intro same
        exact block.property (anchor_complement_quotient_injective anchorData same)⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro block
    apply Subtype.ext
    have inverse := congrArg (fun coord : RootComplement (Quotient.mk (joinUnrootedAnchorPartition anchorData) a) =>
      coord.val) (labels.left_inverse ⟨block.val, block.property.1⟩)
    exact inverse
  · intro block
    apply Subtype.ext
    exact labels.right_inverse block.val

theorem anchor_two_ordinary_mass_state (vertices : FiniteListing V) (a b : V)
    (data : SeparatedAnchorPartitionData V a b) (t : Nat) (suffix : Quotient data.snd → Nat) :
    twoProtectedOrdinaryMassState vertices (joinSeparatedAnchorPartition data).val a b
      (anchorAssignedMasses (forgetSeparatedAnchorData data) t suffix) =
      singleProtectedOrdinaryMassState (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
        data.snd (separatedComplementMark data.fst) suffix := by
  let anchorData : UnrootedAnchorPartitionData V a := ⟨data.fst.val, data.snd⟩
  let source := ordinaryTwoMarkListing (quotientListing vertices (joinUnrootedAnchorPartition anchorData))
    (Quotient.mk _ a) (Quotient.mk _ b)
  let target := subtypeListing
    (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd)
    (fun block => block ≠ Quotient.mk data.snd (separatedComplementMark data.fst))
  let labels := anchorTwoOrdinaryQuotientLabels a b data
  have perm := (label_iso_listing_permutation source target labels).map (fun block => suffix block.val)
  rw [List.map_map] at perm
  have values : source.elements.map ((fun block => suffix block.val) ∘ labels.forward) =
      source.elements.map (fun block => anchorAssignedMasses anchorData t suffix block.val) := by
    apply List.map_congr_left
    intro block _
    have back := congrArg Subtype.val (labels.left_inverse block)
    change anchorComplementQuotient anchorData (labels.forward block).val = block.val at back
    have factor := congrArg (anchorAssignedMasses anchorData t suffix) back
    rw [anchor_assigned_mass_at_complement] at factor
    exact factor
  exact sorted_mass_permutation_equal ((List.Perm.of_eq values.symm).trans perm)

theorem anchor_two_protected_second_mass (a b : V) (data : SeparatedAnchorPartitionData V a b)
    (t : Nat) (suffix : Quotient data.snd → Nat) :
    anchorAssignedMasses (forgetSeparatedAnchorData data) t suffix
      (Quotient.mk (joinSeparatedAnchorPartition data).val b) =
      suffix (Quotient.mk data.snd (separatedComplementMark data.fst)) :=
  anchor_assigned_mass_at_complement (forgetSeparatedAnchorData data) t suffix
    (Quotient.mk data.snd (separatedComplementMark data.fst))

end ReducibleFlow.Formal

