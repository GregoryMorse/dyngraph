module
public import SubsetFiberMultiplicities

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {C : Type w}

open Classical

def retainedFiberLabels (tag : V → C) (allowed : V → Prop) :
    LabelIso {v : V // allowed v}
      (Sigma (fun c => {v : TagFiber tag c // splitFiberPredicate tag allowed c v})) where
  forward v := ⟨tag v.val, ⟨⟨v.val, rfl⟩, v.property⟩⟩
  backward v := ⟨v.snd.val.val, v.snd.property⟩
  left_inverse _ := rfl
  right_inverse v := by
    rcases v with ⟨c, ⟨⟨v, same⟩, member⟩⟩
    cases same
    rfl

theorem retained_tag_constant_sum (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) (weight : C → Nat) :
    ((subtypeListing vertices allowed).elements.map (fun v => weight (tag v.val))).sum =
      (classes.elements.map (fun c =>
        selectionSize (tagFiberListing vertices tag c).elements (splitFiberPredicate tag allowed c) * weight c)).sum := by
  let fibers := fun c => subtypeListing (tagFiberListing vertices tag c) (splitFiberPredicate tag allowed c)
  have transported := weighted_sum_relabel (subtypeListing vertices allowed) (sigmaListing classes fibers)
    (retainedFiberLabels tag allowed) (fun v => weight (tag v.val)) (fun part => weight part.fst) (fun _ => rfl)
  refine transported.trans ((weighted_sigma_sum classes fibers (fun part => weight part.fst)).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  change ((fibers c).elements.map (fun _ => weight c)).sum = _
  rw [sum_map_constant, selection_size_listing]

noncomputable def histogramSelectionSize (classes : FiniteListing C) (vertices : FiniteListing V)
    (tag : V → C) (counts : FiberSelectionVector vertices tag) : Nat :=
  (classes.elements.map (fun c => (counts c).val)).sum

noncomputable def histogramWeightedSum (classes : FiniteListing C) (vertices : FiniteListing V)
    (tag : V → C) (counts : FiberSelectionVector vertices tag) (weight : C → Nat) : Nat :=
  (classes.elements.map (fun c => (counts c).val * weight c)).sum

theorem retained_histogram_weighted_sum (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) (weight : C → Nat) :
    ((subtypeListing vertices allowed).elements.map (fun v => weight (tag v.val))).sum =
      histogramWeightedSum classes vertices tag (fiberSelectionVector vertices tag allowed) weight :=
  retained_tag_constant_sum vertices classes tag allowed weight

theorem retained_histogram_selection_size (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) :
    selectionSize vertices.elements allowed =
      histogramSelectionSize classes vertices tag (fiberSelectionVector vertices tag allowed) := by
  have sums := retained_tag_constant_sum vertices classes tag allowed (fun _ => 1)
  rw [sum_map_constant, Nat.mul_one, selection_size_listing] at sums
  simpa only [histogramSelectionSize, fiberSelectionVector, Nat.mul_one] using sums

noncomputable def histogramBlockMass (classes : FiniteListing C) (vertices : FiniteListing V)
    (tag : V → C) (counts : FiberSelectionVector vertices tag) (mass : C → Nat) : Nat :=
  histogramWeightedSum classes vertices tag counts mass

noncomputable def histogramBlockUnsignedFactor (classes : FiniteListing C) (vertices : FiniteListing V)
    (tag : V → C) (counts : FiberSelectionVector vertices tag) (mass : C → Nat) : Nat :=
  if vertices.elements.length = 1 then histogramSelectionSize classes vertices tag counts else
    histogramWeightedSum classes vertices tag counts (fun c => 2 ^ mass c - 1) ^
      (vertices.elements.length - 2) *
    histogramWeightedSum classes vertices tag counts (fun c =>
      (2 ^ mass c - 1) * 2 ^ (histogramBlockMass classes vertices tag counts mass - mass c))

noncomputable def histogramBlockSignedFactor (classes : FiniteListing C) (vertices : FiniteListing V)
    (tag : V → C) (counts : FiberSelectionVector vertices tag) (mass : C → Nat) : Int :=
  AlternatingSign (vertices.elements.length - histogramSelectionSize classes vertices tag counts) *
    (histogramBlockUnsignedFactor classes vertices tag counts mass : Int)

theorem retained_block_mass_histogram (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) (mass : C → Nat) :
    retainedBlockTotalMass vertices (fun v => mass (tag v)) allowed =
      histogramBlockMass classes vertices tag (fiberSelectionVector vertices tag allowed) mass :=
  retained_histogram_weighted_sum vertices classes tag allowed mass

theorem block_unsigned_factor_histogram (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) (mass : C → Nat) :
    blockUnsignedMassFactor vertices (fun v => mass (tag v)) allowed =
      histogramBlockUnsignedFactor classes vertices tag (fiberSelectionVector vertices tag allowed) mass := by
  have retained := retained_block_mass_histogram vertices classes tag allowed mass
  have capacity := retained_histogram_weighted_sum vertices classes tag allowed (fun c => 2 ^ mass c - 1)
  have roots := retained_histogram_weighted_sum vertices classes tag allowed (fun c =>
    (2 ^ mass c - 1) * 2 ^ (retainedBlockTotalMass vertices (fun v => mass (tag v)) allowed - mass c))
  unfold blockUnsignedMassFactor histogramBlockUnsignedFactor
  rw [retained_histogram_selection_size vertices classes tag allowed, capacity, roots, retained]

theorem block_signed_factor_histogram (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (allowed : V → Prop) (mass : C → Nat) :
    blockSignedMassFactor vertices (fun v => mass (tag v)) allowed =
      histogramBlockSignedFactor classes vertices tag (fiberSelectionVector vertices tag allowed) mass := by
  unfold blockSignedMassFactor histogramBlockSignedFactor
  rw [retained_histogram_selection_size vertices classes tag allowed,
    block_unsigned_factor_histogram vertices classes tag allowed mass]

/-- The explicit block kernel is exactly the product-binomial multiset
sum. Its popcount, retained mass, capacity sum and root-return sum are
all determined by the repeated-mass selection histogram. -/
theorem block_mass_kernel_histogram (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (t : Nat) :
    blockMassKernel vertices (fun v => mass (tag v)) t =
      ((fiberSelectionVectorListing vertices classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing vertices tag c).elements.length (counts c).val : Int))).prod *
        (if histogramBlockMass classes vertices tag counts mass = t then
          histogramBlockSignedFactor classes vertices tag counts mass else 0))).sum := by
  refine Eq.trans ?_ (subset_fiber_binomial_grouping vertices classes tag (fun counts =>
    if histogramBlockMass classes vertices tag counts mass = t then
      histogramBlockSignedFactor classes vertices tag counts mass else 0))
  unfold blockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [retained_block_mass_histogram vertices classes tag allowed mass,
    block_signed_factor_histogram vertices classes tag allowed mass]

end ReducibleFlow.Formal

