module
public import OrbitRegionRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def cycleAtlasAssignmentLabels {slots : Nat} (permutation : LabelIso V V) (length : Nat)
    (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    LabelIso (OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
      (CyclicOrbitAssignment length sizes) :=
  orbitAssignmentLabels atlas.labels permutation (orbitCyclePermutation length sizes) atlas.commutes length
    (atlas.labels.right_inverse (orbitCycleOrigin length sizes 0))

noncomputable def cyclicDecoratedRegionFamilyListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : FiniteListing (CyclicDecoratedRegionFamily assignment) :=
  listingViaLabels (cyclicRegionFamilyLabels assignment)
    (pointedEquivariantRegionListing (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment))

theorem cyclic_decorated_region_family_count {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    finiteCardinality ⟨cyclicDecoratedRegionFamilyListing assignment⟩ =
      finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  let labels := cyclicRegionFamilyLabels assignment
  exact (cardinality_bijection _
    ⟨pointedEquivariantRegionListing (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (assignment_invariant_region_count assignment)

noncomputable def cycleAtlasRegionFamilyLabels {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    LabelIso (EquivariantOrbitRegionFamily vertices assignment)
      (CyclicDecoratedRegionFamily ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)) :=
  orbitRegionFamilyLabels atlas.labels vertices (orbitCycleVertexListing length sizes) atlas.commutes assignment
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)
    (fun v => congrArg assignment.val (atlas.labels.left_inverse v))

noncomputable def cycleAtlasAssignmentListing {slots : Nat} (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    FiniteListing (OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  listingViaLabels (cycleAtlasAssignmentLabels permutation length sizes atlas) (cyclicOrbitAssignmentListing length sizes)

noncomputable def cycleAtlasRegionFamilyListing {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    FiniteListing (EquivariantOrbitRegionFamily vertices assignment) :=
  listingViaLabels (cycleAtlasRegionFamilyLabels vertices permutation length sizes atlas assignment)
    (cyclicDecoratedRegionFamilyListing ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment))

noncomputable def cycleAtlasOrbitConfigurationListing {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    FiniteListing (EquivariantOrbitRegionConfiguration vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  sigmaListing (cycleAtlasAssignmentListing permutation length sizes atlas)
    (cycleAtlasRegionFamilyListing vertices permutation length sizes atlas)

theorem cycle_atlas_assignment_count {slots : Nat} (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨cycleAtlasAssignmentListing permutation length sizes atlas⟩ = (length + 1) ^ slots := by
  let labels := cycleAtlasAssignmentLabels permutation length sizes atlas
  exact (cardinality_bijection _ ⟨cyclicOrbitAssignmentListing length sizes⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cyclic_orbit_assignment_count length sizes)

theorem cycle_atlas_region_family_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    finiteCardinality ⟨cycleAtlasRegionFamilyListing vertices permutation length sizes atlas assignment⟩ =
      finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  let labels := cycleAtlasRegionFamilyLabels vertices permutation length sizes atlas assignment
  exact (cardinality_bijection _
    ⟨cyclicDecoratedRegionFamilyListing ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cyclic_decorated_region_family_count _)

theorem cycle_atlas_orbit_configuration_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨cycleAtlasOrbitConfigurationListing vertices permutation length sizes atlas⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  have count := cardinality_sigma (cycleAtlasAssignmentListing permutation length sizes atlas)
    (fun assignment => ⟨cycleAtlasRegionFamilyListing vertices permutation length sizes atlas assignment⟩)
    ⟨cycleAtlasOrbitConfigurationListing vertices permutation length sizes atlas⟩
  have grouped := count.trans ((congrArg List.sum (List.map_congr_left (fun assignment _ =>
    cycle_atlas_region_family_count vertices permutation length sizes atlas assignment))).trans (sum_map_constant _ _))
  have size := (cardinality_from_listing ⟨cycleAtlasAssignmentListing permutation length sizes atlas⟩
    (cycleAtlasAssignmentListing permutation length sizes atlas)).symm.trans
      (cycle_atlas_assignment_count permutation length sizes atlas)
  exact grouped.trans (congrArg (· * _) size)

theorem cycle_atlas_orbit_fixed_header_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h = h) :
    finiteCardinality ⟨cycleAtlasOrbitConfigurationListing vertices permutation length sizes atlas⟩ =
      (length + 1) ^ slots * (returnFixedCycleListing sizes).elements.length *
        finiteCardinality ⟨equivariantStrongRootedGraphListing (returnCycleVertexListing sizes)
          (returnCyclePermutation sizes) h⟩ := by
  rw [cycle_atlas_orbit_configuration_count, pointed_equivariant_region_count _ _ fixed,
    return_cycle_fixed_point_count]
  exact (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

