module
public import OrbitCardinalityProfiles

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] gamma_label_iso_finite

/-- Source-elections and Burnside in a shared enumeration-independent
cycle vocabulary. Both modes and both loop policies are quantified. -/
structure CompactElectionSpecification : Prop where
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V) (mode : ElectionMode),
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  burnside : ∀ n mode, populationSum (fun action : LabelIso (Fin n) (Fin n) =>
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action))) =
      ((Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)) * n.factorial : Nat) : Int)
  classes : ∀ n mode loops, electionFunctionalNumerator mode loops n =
    ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int)

theorem compact_election_package : CompactElectionSpecification := by
  constructor
  · intro V finite action mode
    rw [orbit_profile_native (ordinaryListing V)]
    exact election_functional_fixed_count _ _ _
  · intro n mode
    have same : (fun action : LabelIso (Fin n) (Fin n) =>
        electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action))) =
      (fun action : LabelIso (Fin n) (Fin n) => electionPhysicalFixed mode
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile (finListing n) action))) := by
      funext action
      rw [orbit_profile_native (finListing n)]
    rw [same]
    exact election_functional_burnside n mode
  · exact election_functional_class_numerator

/-- The all-valid cycle-index producer in the same orbit-cardinality
vocabulary. No cycle-atlas construction is part of the mathematical claim. -/
structure CompactCycleSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    (orbitProfile action).multiplicity = profile.multiplicity → ∀ bound,
    cRootedCoefficient bound profile = if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last profile, numericCycleProfileWeight profile ≤ first →
    numericCycleProfileWeight profile ≤ last →
    cRootedCoefficient first profile = cRootedCoefficient last profile

theorem compact_cycle_package : CompactCycleSpecification := by
  refine ⟨cycle_functional_equations, ?_, cycle_functional_compatible⟩
  intro V finite action profile same bound
  apply cycle_functional_normalization (ordinaryListing V) action profile _ bound
  rw [orbit_profile_native (ordinaryListing V)] at same
  exact same

#print axioms compact_election_package
#print axioms compact_cycle_package
end ReducibleFlow.Statement
