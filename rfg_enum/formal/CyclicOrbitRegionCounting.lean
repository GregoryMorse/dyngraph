module
public import ReturnCycleFixedPoints

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def assignmentZeroRegionListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : FiniteListing (AssignmentZeroRegion assignment) :=
  subtypeListing (orbitCycleVertexListing length sizes) _

/-- Canonical data on actual vertices: an anchored equivariant region
assignment and a literal invariant strong rooted graph on its zero
region. Reconstructing the entire orbit of decorated regions is separate. -/
def CyclicOrbitRegionData {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  Sigma (fun assignment : CyclicOrbitAssignment length sizes =>
    PointedEquivariantRegion (assignmentReturnPermutation assignment))

noncomputable def cyclicOrbitRegionDataListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (CyclicOrbitRegionData length sizes) :=
  sigmaListing (cyclicOrbitAssignmentListing length sizes)
    (fun assignment => pointedEquivariantRegionListing (assignmentZeroRegionListing assignment)
      (assignmentReturnPermutation assignment))

theorem assignment_invariant_region_count {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    finiteCardinality ⟨pointedEquivariantRegionListing (assignmentZeroRegionListing assignment)
      (assignmentReturnPermutation assignment)⟩ =
        finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
          (returnCyclePermutation sizes)⟩ :=
  (pointed_equivariant_region_count_relabel (assignmentBlockLabels assignment)
    (returnCycleVertexListing sizes) (assignmentZeroRegionListing assignment)
    (returnCyclePermutation sizes) (assignmentReturnPermutation assignment)
    (assignment_block_return_commutes assignment)).symm

theorem cyclic_orbit_region_data_count {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    finiteCardinality ⟨cyclicOrbitRegionDataListing length sizes⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  have count := cardinality_sigma (cyclicOrbitAssignmentListing length sizes)
    (fun assignment => ⟨pointedEquivariantRegionListing (assignmentZeroRegionListing assignment)
      (assignmentReturnPermutation assignment)⟩) ⟨cyclicOrbitRegionDataListing length sizes⟩
  have grouped := count.trans ((congrArg List.sum (List.map_congr_left (fun assignment _ =>
    assignment_invariant_region_count assignment))).trans (sum_map_constant _ _))
  have size := (cardinality_from_listing ⟨cyclicOrbitAssignmentListing length sizes⟩
    (cyclicOrbitAssignmentListing length sizes)).symm.trans
    (cyclic_orbit_assignment_count length sizes)
  exact grouped.trans (congrArg (· * _) size)

theorem cyclic_orbit_region_data_fixed_header_count {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h = h) :
    finiteCardinality ⟨cyclicOrbitRegionDataListing length sizes⟩ =
      (length + 1) ^ slots * (returnFixedCycleListing sizes).elements.length *
        finiteCardinality ⟨equivariantStrongRootedGraphListing (returnCycleVertexListing sizes)
          (returnCyclePermutation sizes) h⟩ := by
  rw [cyclic_orbit_region_data_count, pointed_equivariant_region_count _ _ fixed,
    return_cycle_fixed_point_count]
  exact (Nat.mul_assoc _ _ _).symm

theorem cyclic_orbit_region_data_no_fixed_header {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (noFixed : ∀ i, sizes i ≠ 0) : finiteCardinality ⟨cyclicOrbitRegionDataListing length sizes⟩ = 0 := by
  rw [cyclic_orbit_region_data_count,
    pointed_equivariant_region_no_fixed_points (returnCycleVertexListing sizes)
      (returnCyclePermutation sizes) (fun h same => noFixed h.fst ((return_cycle_fixed_iff sizes h).mp same)),
    Nat.mul_zero]

end ReducibleFlow.Formal

