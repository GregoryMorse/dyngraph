module
public import ShiftCiActualInverseBridge

@[expose] public section

/-! ACTUAL source/sink/isolated factor sums on their numeric cycle
inventories. Mandatory physical root removal is profileRemoveUnit, twice
for distinct ordered isolated roles and once for coincidence. E/F are
their already proved WHOLE graph counts, not supplied model hypotheses. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
  (frame : EndpointRegionFrame permutation entry exit) (vertices : FiniteListing V)
local notation "isolatedPerm" => invariantSubsetPermutation permutation frame.isolated
local notation "isolatedVertices" => subtypeListing vertices frame.isolated.val
local notation "restPerm" => invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
local notation "restSource" => endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
local notation "restSink" => endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
local notation "sourcePerm" => invariantSubsetPermutation restPerm restSource
local notation "sourceVertices" => subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v)) (Subtype.val restSource)
local notation "afterSourcePerm" => invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm restSource)
local notation "afterSourceSink" => endpointSinkInSourceComplement restPerm restSource restSink
local notation "sinkPerm" => invariantSubsetPermutation afterSourcePerm afterSourceSink
local notation "sinkVertices" => subtypeListing
  (subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v)) (fun v => ¬ (Subtype.val restSource) v)) (Subtype.val afterSourceSink)

theorem degree_endpoint_source_absent_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory sourceVertices sourcePerm = profile.multiplicity)
    (absent : ¬ frame.sourceOnly.val entry) :
    degreeEndpointSourceFactorSum (loops := loops) frame vertices = sccSourceProfileFixedSigned loops profile :=
  (degree_endpoint_source_factor_absent frame vertices absent).trans
    (scc_source_profile_fixed_signed_count sourceVertices sourcePerm loops profile inventory)

theorem degree_endpoint_sink_absent_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory sinkVertices sinkPerm = profile.multiplicity)
    (absent : ¬ frame.sinkOnly.val exit) :
    degreeEndpointSinkFactorSum (loops := loops) frame vertices = sccSourceProfileFixedSigned loops profile :=
  (degree_endpoint_sink_factor_absent frame vertices absent).trans
    (scc_source_profile_fixed_signed_count sinkVertices sinkPerm loops profile inventory)

theorem degree_endpoint_source_mandatory_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory sourceVertices sourcePerm = profile.multiplicity)
    (inside : frame.sourceOnly.val entry) (fixed : permutation.forward entry = entry) :
    degreeEndpointSourceFactorSum (loops := loops) frame vertices =
      -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile) := by
  rw [degree_endpoint_source_factor_mandatory frame vertices inside fixed]
  exact congrArg Int.neg (scc_source_profile_fixed_signed_count _ _ loops (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile sourceVertices sourcePerm profile inventory
      ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩ (Subtype.ext (Subtype.ext fixed))))

theorem degree_endpoint_sink_mandatory_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory sinkVertices sinkPerm = profile.multiplicity)
    (inside : frame.sinkOnly.val exit) (fixed : permutation.forward exit = exit) :
    degreeEndpointSinkFactorSum (loops := loops) frame vertices =
      -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile) := by
  rw [degree_endpoint_sink_factor_mandatory frame vertices inside fixed]
  exact congrArg Int.neg (scc_source_profile_fixed_signed_count _ _ loops (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile sinkVertices sinkPerm profile inventory
      ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩, fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩
      (Subtype.ext (Subtype.ext (Subtype.ext fixed)))))

theorem degree_endpoint_isolated_zero_atoms_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory isolatedVertices isolatedPerm = profile.multiplicity)
    (entryAbsent : ¬ frame.isolated.val entry) (exitAbsent : ¬ frame.isolated.val exit) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices = (endpointPositiveStrongSetProfileCount loops profile : Nat) :=
  (degree_endpoint_isolated_factor_no_atoms frame vertices entryAbsent exitAbsent).trans
    (congrArg (fun n : Nat => (n : Int)) (endpoint_positive_strong_set_profile_count isolatedVertices isolatedPerm loops profile inventory))

theorem degree_endpoint_isolated_entry_atom_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory isolatedVertices isolatedPerm = profile.multiplicity)
    (inside : frame.isolated.val entry) (exitAbsent : ¬ frame.isolated.val exit) (fixed : permutation.forward entry = entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profile) : Nat) := by
  rw [degree_endpoint_isolated_factor_entry_atom frame vertices inside exitAbsent fixed]
  exact congrArg (fun n : Nat => (n : Int)) (endpoint_positive_strong_set_profile_count _ _ loops (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile isolatedVertices isolatedPerm profile inventory ⟨entry, inside⟩ (Subtype.ext fixed)))

theorem degree_endpoint_isolated_exit_atom_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory isolatedVertices isolatedPerm = profile.multiplicity)
    (inside : frame.isolated.val exit) (entryAbsent : ¬ frame.isolated.val entry) (fixed : permutation.forward exit = exit) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profile) : Nat) := by
  rw [degree_endpoint_isolated_factor_exit_atom frame vertices inside entryAbsent fixed]
  exact congrArg (fun n : Nat => (n : Int)) (endpoint_positive_strong_set_profile_count _ _ loops (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile isolatedVertices isolatedPerm profile inventory ⟨exit, inside⟩ (Subtype.ext fixed)))

theorem degree_endpoint_isolated_two_ordered_atoms_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory isolatedVertices isolatedPerm = profile.multiplicity)
    (entryInside : frame.isolated.val entry) (exitInside : frame.isolated.val exit)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) (different : exit ≠ entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profile)) : Nat) := by
  let first : {v // frame.isolated.val v} := ⟨entry, entryInside⟩
  let last : {v // frame.isolated.val v} := ⟨exit, exitInside⟩
  have apart : last ≠ first := fun same => different (congrArg Subtype.val same)
  have firstInventory := numeric_unit_cycle_removal_complement_profile isolatedVertices isolatedPerm profile inventory first (Subtype.ext entryFixed)
  have lastInventory := numeric_unit_cycle_removal_complement_profile
    (subtypeListing isolatedVertices (fun v => v ≠ first))
    (fixedRootComplementPermutation isolatedPerm first (Subtype.ext entryFixed))
    (numericCycleProfileRemoveUnit profile) firstInventory ⟨last, apart⟩ (Subtype.ext (Subtype.ext exitFixed))
  exact (degree_endpoint_isolated_factor_two_ordered_atoms frame vertices entryInside exitInside entryFixed exitFixed different).trans
    (congrArg (fun n : Nat => (n : Int)) (endpoint_positive_strong_set_profile_count _ _ loops
      (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profile)) lastInventory))

theorem degree_endpoint_isolated_coincident_atom_profile (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory isolatedVertices isolatedPerm = profile.multiplicity)
    (inside : frame.isolated.val entry) (same : exit = entry) (fixed : permutation.forward entry = entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profile) : Nat) := by
  rw [degree_endpoint_isolated_factor_coincident_atom frame vertices inside same fixed]
  exact congrArg (fun n : Nat => (n : Int)) (endpoint_positive_strong_set_profile_count _ _ loops (numericCycleProfileRemoveUnit profile)
    (numeric_unit_cycle_removal_complement_profile isolatedVertices isolatedPerm profile inventory ⟨entry, inside⟩ (Subtype.ext fixed)))

end ReducibleFlow.Formal

