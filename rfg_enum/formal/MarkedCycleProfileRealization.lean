module
public import GraphInvariantInventoryClasses
public import ActualPermutationNumericProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def cycleProfileCoordinates (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) :
    LabelIso V (NumericCycleProfileVertex profile) :=
  equalSizeLabelIso vertices (numericCycleProfileVertexListing profile)
    (size.symm.trans (numeric_cycle_profile_vertex_weight profile).symm)

noncomputable def realizeCycleProfile (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) : LabelIso V V :=
  (cycleProfileCoordinates vertices profile size).trans
    ((numericCycleProfilePermutation profile).trans (cycleProfileCoordinates vertices profile size).symm)

theorem realized_cycle_profile_commutes (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) (vertex : V) :
    (cycleProfileCoordinates vertices profile size).forward
        ((realizeCycleProfile vertices profile size).forward vertex) =
      (numericCycleProfilePermutation profile).forward
        ((cycleProfileCoordinates vertices profile size).forward vertex) := by
  change (cycleProfileCoordinates vertices profile size).forward
      ((cycleProfileCoordinates vertices profile size).backward
        ((numericCycleProfilePermutation profile).forward
          ((cycleProfileCoordinates vertices profile size).forward vertex))) = _
  exact (cycleProfileCoordinates vertices profile size).right_inverse _

theorem realized_cycle_profile_inventory (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) :
    PermutationOrbitInventory vertices (realizeCycleProfile vertices profile size) = profile.multiplicity :=
  (permutation_orbit_inventory_relabel vertices (numericCycleProfileVertexListing profile)
    (cycleProfileCoordinates vertices profile size) (realizeCycleProfile vertices profile size)
    (numericCycleProfilePermutation profile) (realized_cycle_profile_commutes vertices profile size)).trans
      (numeric_cycle_profile_permutation_inventory profile)

theorem extended_marked_complement_inventory (vertices : FiniteListing V) (marked : V → Prop)
    (permutation : LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex}) :
    markedPermutationInventory vertices marked (extendMarkedComplementLabels marked permutation)
        (extended_marked_label_fixed marked permutation) =
      PermutationOrbitInventory (markedComplementListing vertices marked) permutation := by
  classical
  apply permutation_orbit_inventory_relabel (markedComplementListing vertices marked)
    (markedComplementListing vertices marked) (LabelIso.identity _)
    (markedComplementPermutation (extendMarkedComplementLabels marked permutation) marked
      (extended_marked_label_fixed marked permutation)) permutation
  intro vertex
  apply Subtype.ext
  change (extendMarkedComplementLabels marked permutation).forward vertex.val = (permutation.forward vertex).val
  simp only [extendMarkedComplementLabels, dif_neg vertex.property]

noncomputable def realizeMarkedCycleProfile (vertices : FiniteListing V) (marked : V → Prop)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices marked).elements.length) :
    LabelIso V V :=
  extendMarkedComplementLabels marked (realizeCycleProfile (markedComplementListing vertices marked) profile size)

theorem realized_marked_cycle_profile_fixed (vertices : FiniteListing V) (marked : V → Prop)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices marked).elements.length) :
    ∀ vertex, marked vertex → (realizeMarkedCycleProfile vertices marked profile size).forward vertex = vertex :=
  extended_marked_label_fixed marked _

theorem realized_marked_cycle_profile_inventory (vertices : FiniteListing V) (marked : V → Prop)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices marked).elements.length) :
    markedPermutationInventory vertices marked (realizeMarkedCycleProfile vertices marked profile size)
        (realized_marked_cycle_profile_fixed vertices marked profile size) = profile.multiplicity :=
  (extended_marked_complement_inventory vertices marked _).trans
    (realized_cycle_profile_inventory (markedComplementListing vertices marked) profile size)

noncomputable def realizeRootFixingCycleProfile (vertices : FiniteListing V) (root : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) :
    RootFixingLabelIso root :=
  ⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root) profile size root rfl⟩

theorem realized_root_fixing_cycle_profile_inventory (vertices : FiniteListing V) (root : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) :
    rootFixingCycleInventory vertices root (realizeRootFixingCycleProfile vertices root profile size) = profile.multiplicity :=
  realized_marked_cycle_profile_inventory vertices (fun vertex => vertex = root) profile size

noncomputable def realizeRootExitFixingCycleProfile (vertices : FiniteListing V) (root exit : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile =
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) :
    RootExitFixingLabelIso root exit :=
  ⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root ∨ vertex = exit) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size root (Or.inl rfl),
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size exit (Or.inr rfl)⟩

theorem realized_root_exit_fixing_cycle_profile_inventory (vertices : FiniteListing V) (root exit : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile =
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) :
    rootExitFixingCycleInventory vertices root exit
        (realizeRootExitFixingCycleProfile vertices root exit profile size) = profile.multiplicity :=
  realized_marked_cycle_profile_inventory vertices (fun vertex => vertex = root ∨ vertex = exit) profile size

end ReducibleFlow.Formal

