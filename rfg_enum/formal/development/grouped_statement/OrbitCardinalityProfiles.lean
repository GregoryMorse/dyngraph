module
public import CycleFunctionalPackages

/-! A shared mathematical profile avoids retaining cycle-atlas construction
code merely to express a permutation's cycle inventory. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] gammaOrbitFinite

/-- Multiplicity of a cycle length, counted directly in the orbit quotient. -/
def orbitMultiplicity {V : Type} (action : LabelIso V V) (d : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action // gammaPeriod action orbit = d}

theorem orbit_multiplicity_native {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (d : Nat) :
    orbitMultiplicity action d = PermutationOrbitInventory vertices action d := by
  let cycles := permutationOrbitListing vertices action
  have lengths (orbit : PermutationOrbit action) :
      gammaPeriod action orbit = PermutationOrbitLength vertices action orbit := by
    unfold gammaPeriod PermutationOrbitLength
    exact (native_card_eq_nat_card _).symm
  unfold orbitMultiplicity PermutationOrbitInventory
  rw [listing_nat_card (subtypeListing cycles (fun orbit => gammaPeriod action orbit = d)),
    subtypeListing_length]
  have counted := sum_map_indicator_filter cycles.elements (PermutationOrbitLength vertices action) d 1
  rw [Nat.mul_one] at counted
  apply Eq.trans ?_ counted.symm
  apply congrArg List.length
  apply List.filter_congr
  intro orbit _
  rw [lengths]

theorem orbit_multiplicity_zero {V : Type} [Finite V] (action : LabelIso V V) :
    orbitMultiplicity action 0 = 0 := by
  rw [orbit_multiplicity_native (ordinaryListing V)]
  exact permutation_orbit_inventory_zero _ _

theorem orbit_multiplicity_outside {V : Type} [Finite V] (action : LabelIso V V)
    (d : Nat) (above : Nat.card V < d) : orbitMultiplicity action d = 0 := by
  rw [orbit_multiplicity_native (ordinaryListing V)]
  apply (actualPermutationNumericProfile (ordinaryListing V) action).outside
  change (ordinaryListing V).elements.length < d
  rw [← listing_nat_card]
  exact above

/-- The complete finite cycle profile. Its support bound is the actual
carrier cardinality; both remaining fields certify only support facts. -/
def orbitProfile {V : Type} [Finite V] (action : LabelIso V V) : NumericCycleProfile where
  bound := Nat.card V
  multiplicity := orbitMultiplicity action
  zero := orbit_multiplicity_zero action
  outside := orbit_multiplicity_outside action

theorem orbit_profile_native {V : Type} [Finite V] (vertices : FiniteListing V) (action : LabelIso V V) :
    orbitProfile action = actualPermutationNumericProfile vertices action := by
  have bound : (orbitProfile action).bound = (actualPermutationNumericProfile vertices action).bound :=
    listing_nat_card vertices
  have counts : (orbitProfile action).multiplicity =
      (actualPermutationNumericProfile vertices action).multiplicity :=
    funext (orbit_multiplicity_native vertices action)
  cases first : orbitProfile action
  cases second : actualPermutationNumericProfile vertices action
  simp only [first, second] at bound counts
  congr 1 <;> assumption

end ReducibleFlow.Statement
