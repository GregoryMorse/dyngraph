module
public import CycleLengthHistogramInventories

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w} {A : Type u}

theorem cycle_profile_sum_map_pointwise_le (labels : List A) (whole part : A → Nat)
    (bounded : ∀ a, part a ≤ whole a) :
    (labels.map part).sum ≤ (labels.map whole).sum := by
  induction labels with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bounded a) ih

theorem cycle_profile_sum_map_sub (labels : List A) (whole part : A → Nat)
    (bounded : ∀ a, part a ≤ whole a) :
    (labels.map (fun a => whole a - part a)).sum =
      (labels.map whole).sum - (labels.map part).sum := by
  induction labels with
  | nil => rfl
  | cons a rest ih =>
    have head := bounded a
    have tail := cycle_profile_sum_map_pointwise_le rest whole part bounded
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem cycle_length_inventory_total (cycles : FiniteListing I) (sizes : I → Nat) :
    ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
      CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c))).sum =
        cycles.elements.length := by
  have values := congrArg List.sum (List.map_congr_left
    (l := (cycleLengthClassListing cycles sizes).elements) (fun c _ =>
      (cycle_length_class_fiber_inventory cycles sizes c).symm))
  exact values.trans (tag_fiber_size_sum cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes))

theorem cycle_length_selection_bounded (cycles : FiniteListing I) (sizes : I → Nat)
    (counts : FiberSelectionVector cycles (cycleLengthTag sizes)) (c : CycleLengthClass sizes) :
    (counts c).val ≤ CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c) := by
  rw [← cycle_length_class_fiber_inventory cycles sizes c]
  exact Nat.le_of_lt_succ (counts c).isLt

theorem cycle_length_remainder_profile_total (cycles : FiniteListing I) (sizes : I → Nat)
    (counts : FiberSelectionVector cycles (cycleLengthTag sizes)) :
    ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
      CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c) - (counts c).val)).sum =
        cycles.elements.length -
          ((cycleLengthClassListing cycles sizes).elements.map (fun c => (counts c).val)).sum := by
  have total := cycle_profile_sum_map_sub (cycleLengthClassListing cycles sizes).elements
    (fun c => CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c))
    (fun c => (counts c).val) (cycle_length_selection_bounded cycles sizes counts)
  rw [cycle_length_inventory_total cycles sizes] at total
  exact total

/-- The fixed-header count in the actual permutation's cycle-profile coordinates.
The binomial factors use its numeric cycle inventory, and the free-return
exponent is the total multiplicity of the unmarked remainder profile. -/
theorem actual_fixed_header_cycle_profile_formula (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (ActualFixedHeaderRegionNumber vertices permutation : Int) =
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map
        (fun counts => ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (PermutationOrbitInventory vertices permutation (cycleClassLength sizes c)) (counts c).val : Int))).prod *
            (2 ^ ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
              PermutationOrbitInventory vertices permutation (cycleClassLength sizes c) - (counts c).val)).sum : Nat) *
              fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) counts)).sum := by
  rw [permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas]
  apply (actual_fixed_header_cycle_length_histogram_formula vertices cycles permutation sizes positive atlas).trans
  exact congrArg List.sum (List.map_congr_left (fun counts _ => by
    have factors :
        ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length (counts c).val : Int))).prod =
        ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c)) (counts c).val : Int))).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro c _
      exact congrArg (fun length => (Binomial length (counts c).val : Int))
        (cycle_length_class_fiber_inventory cycles sizes c)
    rw [factors, cycle_length_remainder_profile_total cycles sizes counts]))

end ReducibleFlow.Formal

