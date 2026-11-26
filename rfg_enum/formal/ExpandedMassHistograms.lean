module
public import RetainedHistogramSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {C : Type w}

open Classical

/-- The repeated-value tuple produced from a multiplicity vector. -/
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

theorem expand_mass_histogram_length (labels : List C) (mass : C → Nat) (counts : C → Nat) :
    (expandMassHistogram labels mass counts).length = (labels.map counts).sum := by
  unfold expandMassHistogram
  rw [List.length_flatMap]
  simp only [List.length_replicate]

theorem flat_map_weight_sum_nat {A : Type u} {B : Type w} (labels : List A)
    (rows : A → List B) (weight : B → Nat) :
    ((labels.flatMap rows).map weight).sum =
      (labels.map (fun a => ((rows a).map weight).sum)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem expand_mass_histogram_weighted_sum (labels : List C) (mass : C → Nat)
    (counts : C → Nat) (weight : Nat → Nat) :
    ((expandMassHistogram labels mass counts).map weight).sum =
      (labels.map (fun c => counts c * weight (mass c))).sum := by
  rw [expandMassHistogram, flat_map_weight_sum_nat]
  simp only [List.map_replicate, List.sum_replicate_nat]

theorem list_count_map_nat_indicator {A : Type u} (labels : List A) (mass : A → Nat) (t : Nat) :
    (labels.map mass).count t = (labels.map (fun a => if mass a = t then 1 else 0)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    by_cases same : mass a = t <;> simp [same, ih, Nat.add_comm]

theorem expand_mass_histogram_count (labels : List C) (mass : C → Nat) (counts : C → Nat) (t : Nat) :
    (expandMassHistogram labels mass counts).count t =
      (labels.map (fun c => if mass c = t then counts c else 0)).sum := by
  rw [expandMassHistogram, List.count_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]

theorem retained_mass_histogram_permutation (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (allowed : V → Prop) :
    (((subtypeListing vertices allowed).elements.map (fun v => mass (tag v.val)))).Perm
      (expandMassHistogram classes.elements mass
        (fun c => (fiberSelectionVector vertices tag allowed c).val)) := by
  apply List.perm_iff_count.mpr
  intro t
  rw [list_count_map_nat_indicator, expand_mass_histogram_count]
  have grouped := retained_tag_constant_sum vertices classes tag allowed (fun c => if mass c = t then 1 else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  by_cases same : mass c = t <;> simp only [same, if_true, if_false, Nat.mul_one, Nat.mul_zero]
  rfl

theorem retained_mass_histogram_sorted (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (allowed : V → Prop) :
    sortedMassList ((subtypeListing vertices allowed).elements.map (fun v => mass (tag v.val))) =
      sortedMassList (expandMassHistogram classes.elements mass
        (fun c => (fiberSelectionVector vertices tag allowed c).val)) :=
  sorted_mass_permutation_equal (retained_mass_histogram_permutation vertices classes tag mass allowed)

theorem fiber_selection_complement (vertices : FiniteListing V) (tag : V → C)
    (allowed : V → Prop) (c : C) :
    (fiberSelectionVector vertices tag (fun v => ¬ allowed v) c).val =
      (tagFiberListing vertices tag c).elements.length - (fiberSelectionVector vertices tag allowed c).val := by
  have split := subset_and_complement_size (tagFiberListing vertices tag c) (splitFiberPredicate tag allowed c)
  rw [selection_size_listing, selection_size_listing] at split
  change selectionSize (tagFiberListing vertices tag c).elements (splitFiberPredicate tag allowed c) +
      selectionSize (tagFiberListing vertices tag c).elements
        (splitFiberPredicate tag (fun v => ¬ allowed v) c) = _ at split
  change selectionSize (tagFiberListing vertices tag c).elements
      (splitFiberPredicate tag (fun v => ¬ allowed v) c) =
    (tagFiberListing vertices tag c).elements.length -
      selectionSize (tagFiberListing vertices tag c).elements (splitFiberPredicate tag allowed c)
  omega

noncomputable def histogramSelectedTuple (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (counts : FiberSelectionVector vertices tag) : List Nat :=
  sortedMassList (expandMassHistogram classes.elements mass (fun c => (counts c).val))

noncomputable def histogramRemainderTuple (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (counts : FiberSelectionVector vertices tag) : List Nat :=
  sortedMassList (expandMassHistogram classes.elements mass
    (fun c => (tagFiberListing vertices tag c).elements.length - (counts c).val))

theorem complement_mass_histogram_sorted (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (allowed : V → Prop) :
    sortedMassList ((subtypeListing vertices (fun v => ¬ allowed v)).elements.map
        (fun v => mass (tag v.val))) =
      histogramRemainderTuple vertices classes tag mass (fiberSelectionVector vertices tag allowed) := by
  rw [retained_mass_histogram_sorted vertices classes tag mass (fun v => ¬ allowed v)]
  unfold histogramRemainderTuple
  apply congrArg (fun counts => sortedMassList (expandMassHistogram classes.elements mass counts))
  funext c
  exact fiber_selection_complement vertices tag allowed c

/-- Selecting and subtracting a multiset is exactly Boolean subset
selection grouped by the per-value multiplicities. Both tuple states
and their product-binomial multiplicity are preserved. -/
theorem selected_remainder_binomial_sum (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (mass : C → Nat) (value : List Nat → List Nat → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      value (sortedMassList ((subtypeListing vertices allowed).elements.map (fun v => mass (tag v.val))))
        (sortedMassList ((subtypeListing vertices (fun v => ¬ allowed v)).elements.map
          (fun v => mass (tag v.val)))))).sum =
      ((fiberSelectionVectorListing vertices classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing vertices tag c).elements.length (counts c).val : Int))).prod *
        value (histogramSelectedTuple vertices classes tag mass counts)
          (histogramRemainderTuple vertices classes tag mass counts))).sum := by
  refine Eq.trans ?_ (subset_fiber_binomial_grouping vertices classes tag (fun counts =>
    value (histogramSelectedTuple vertices classes tag mass counts)
      (histogramRemainderTuple vertices classes tag mass counts)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [retained_mass_histogram_sorted vertices classes tag mass allowed,
    complement_mass_histogram_sorted vertices classes tag mass allowed]
  rfl

end ReducibleFlow.Formal

