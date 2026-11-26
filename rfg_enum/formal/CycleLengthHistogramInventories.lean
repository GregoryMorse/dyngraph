module
public import EquivariantFixedHeaderHistogramFormula
public import FinitePermutationCycleAtlas

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

def cycleClassLength (sizes : I → Nat) : CycleLengthClass sizes → Nat :=
  Quotient.lift sizes (fun _ _ same => same)

theorem cycle_length_tag_eq_iff (sizes : I → Nat) (i : I) (c : CycleLengthClass sizes) :
    cycleLengthTag sizes i = c ↔ sizes i = cycleClassLength sizes c := by
  induction c using Quotient.inductionOn with
  | h j =>
    constructor
    · intro same
      exact Quotient.exact same
    · intro same
      exact Quotient.sound same

noncomputable def CycleIndexLengthInventory (cycles : FiniteListing I) (sizes : I → Nat) : Nat → Nat :=
  fun length => (cycles.elements.map (fun i => if sizes i = length then 1 else 0)).sum

theorem permutation_orbit_length_atlas (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (orbit : PermutationOrbit permutation) :
    PermutationOrbitLength vertices permutation orbit = sizes ((cycleAtlasOrbitIndexLabels atlas).forward orbit) := by
  let representative := permutationOrbitRepresentative permutation orbit
  have period := exact_permutation_period_unique permutation representative
    (finiteOrbitPeriod vertices permutation orbit) (sizes (atlas.labels.forward representative).fst)
    (finite_orbit_period_exact vertices permutation orbit) (cycle_atlas_exact_period atlas representative)
  have indices := congrArg (cycleAtlasOrbitIndexLabels atlas).forward
    (permutation_orbit_representative_member permutation orbit)
  change (atlas.labels.forward representative).fst = (cycleAtlasOrbitIndexLabels atlas).forward orbit at indices
  rw [finite_orbit_length_eq_period, period, indices]

theorem permutation_orbit_inventory_atlas (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    PermutationOrbitInventory vertices permutation = CycleIndexLengthInventory cycles sizes := by
  funext length
  apply weighted_sum_relabel (permutationOrbitListing vertices permutation) cycles (cycleAtlasOrbitIndexLabels atlas)
  intro orbit
  rw [permutation_orbit_length_atlas vertices permutation sizes positive atlas orbit]

theorem cycle_length_class_fiber_inventory (cycles : FiniteListing I) (sizes : I → Nat)
    (c : CycleLengthClass sizes) :
    (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length =
      CycleIndexLengthInventory cycles sizes (cycleClassLength sizes c) := by
  classical
  have indicator := sum_map_indicator_filter cycles.elements sizes (cycleClassLength sizes c) 1
  rw [Nat.mul_one] at indicator
  have filtered : (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length =
      (cycles.elements.filter (fun i => decide (sizes i = cycleClassLength sizes c))).length := by
    change (subtypeListing cycles (fun i => cycleLengthTag sizes i = c)).elements.length = _
    rw [subtypeListing_length]
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact cycle_length_tag_eq_iff sizes i c
  exact filtered.trans indicator.symm

theorem cycle_index_inventory_zero (cycles : FiniteListing I) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) : CycleIndexLengthInventory cycles sizes 0 = 0 := by
  unfold CycleIndexLengthInventory
  have entries :
      cycles.elements.map (fun i => if sizes i = 0 then (1 : Nat) else 0) =
        cycles.elements.map (fun _ => 0) :=
    List.map_congr_left (fun i _ => if_neg (Nat.ne_of_gt (positive i)))
  exact (congrArg List.sum entries).trans (sum_map_zero_weights cycles.elements)

theorem cycle_atlas_cycle_size_bound (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (i : I) : sizes i ≤ vertices.elements.length := by
  let labels := cycleAtlasOrbitIndexLabels atlas
  have bound := finite_permutation_orbit_length_bounded vertices permutation (labels.backward i)
  rw [permutation_orbit_length_atlas vertices permutation sizes positive atlas, labels.right_inverse i] at bound
  exact bound

theorem cycle_index_inventory_above_size (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (above : vertices.elements.length < length) : CycleIndexLengthInventory cycles sizes length = 0 := by
  unfold CycleIndexLengthInventory
  have entries :
      cycles.elements.map (fun i => if sizes i = length then (1 : Nat) else 0) =
        cycles.elements.map (fun _ => 0) :=
    List.map_congr_left (fun i _ => if_neg (show sizes i ≠ length from by
      have bound := cycle_atlas_cycle_size_bound vertices permutation sizes positive atlas i
      omega))
  exact (congrArg List.sum entries).trans (sum_map_zero_weights cycles.elements)

end ReducibleFlow.Formal

