module
public import OrbitPhaseCounting
public import EquivariantRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Count the normalized phase choices and literal invariant W-region
decorations. The bijection to unlabelled single-orbit configurations is
a separate obligation; this parameter-space count does not assume it. -/
theorem orbit_region_parameter_count (length slots : Nat) (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) :
    finiteCardinality ⟨productListing (cyclePhaseOrbitListing length slots)
      (pointedEquivariantRegionListing vertices permutation)⟩ =
        (length + 1) ^ slots * (permutationFixedPointListing vertices permutation).elements.length *
          finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ := by
  rw [cardinality_product ⟨cyclePhaseOrbitListing length slots⟩
    ⟨pointedEquivariantRegionListing vertices permutation⟩,
    cycle_phase_rotation_count, pointed_equivariant_region_count vertices permutation fixed]
  exact (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

