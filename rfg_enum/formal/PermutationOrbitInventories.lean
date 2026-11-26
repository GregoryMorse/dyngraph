module
public import SumPermutationOrbits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)

/-- A multiplicity function, so repeated cycle lengths are retained and
the arbitrary order of an orbit listing is not part of an inventory. -/
noncomputable def PermutationOrbitInventory (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat → Nat :=
  fun length => ((permutationOrbitListing vertices permutation).elements.map
    (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)).sum

theorem permutation_orbit_inventory_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    PermutationOrbitInventory source first = PermutationOrbitInventory target second := by
  funext length
  exact weighted_sum_relabel (permutationOrbitListing source first) (permutationOrbitListing target second)
    (equivariantOrbitLabels labels first second commutes)
    (fun orbit => if PermutationOrbitLength source first orbit = length then 1 else 0)
    (fun orbit => if PermutationOrbitLength target second orbit = length then 1 else 0) (fun orbit => by
      rw [equivariant_orbit_length_preserved source target first second labels.forward
        (label_iso_injective labels) commutes orbit]
      rfl)

theorem sum_permutation_orbit_inventory (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (length : Nat) :
    PermutationOrbitInventory (sumListing source target) (first.sum second) length =
      PermutationOrbitInventory source first length + PermutationOrbitInventory target second length := by
  let sourceOrbits := permutationOrbitListing source first
  let targetOrbits := permutationOrbitListing target second
  let weight : Sum (PermutationOrbit first) (PermutationOrbit second) → Nat := fun orbit => match orbit with
    | .inl orbit => if PermutationOrbitLength source first orbit = length then 1 else 0
    | .inr orbit => if PermutationOrbitLength target second orbit = length then 1 else 0
  have counted := weighted_sum_relabel (sumListing sourceOrbits targetOrbits)
    (permutationOrbitListing (sumListing source target) (first.sum second))
    (sumPermutationOrbitLabels first second) weight
    (fun orbit => if PermutationOrbitLength (sumListing source target) (first.sum second) orbit = length then 1 else 0)
    (fun orbit => by
      cases orbit with
      | inl orbit =>
        change (if PermutationOrbitLength source first orbit = length then 1 else 0) = _
        rw [sum_permutation_left_orbit_length source target first second orbit]
      | inr orbit =>
        change (if PermutationOrbitLength target second orbit = length then 1 else 0) = _
        rw [sum_permutation_right_orbit_length source target first second orbit])
  exact counted.symm.trans (by
    change ((sourceOrbits.elements.map Sum.inl ++ targetOrbits.elements.map Sum.inr).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map]
    rfl)

theorem permutation_orbit_inventory_zero (vertices : FiniteListing V) (permutation : LabelIso V V) :
    PermutationOrbitInventory vertices permutation 0 = 0 := by
  unfold PermutationOrbitInventory
  have entries : ((permutationOrbitListing vertices permutation).elements.map
      (fun orbit => if PermutationOrbitLength vertices permutation orbit = 0 then 1 else 0)) =
    (permutationOrbitListing vertices permutation).elements.map (fun _ => 0) := by
    apply List.map_congr_left
    intro orbit _
    exact if_neg (Nat.ne_of_gt (permutation_orbit_length_positive vertices permutation orbit))
  rw [entries, sum_map_constant, Nat.mul_zero]

end ReducibleFlow.Formal

