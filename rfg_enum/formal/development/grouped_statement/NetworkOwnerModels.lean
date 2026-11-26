module
public import NetworkRingModels

/-! One finite ownership operation for ordered products and rings. Private
vertices are assigned equivariantly to factor positions. The actual returned
permutation determines every Gamma profile; no histogram realization oracle
or chosen graph-count function is an input. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All equivariant maps between two finite permutation populations form
a finite population, including the empty-source cases. -/
theorem network_owners_finite {U I : Type} (vertices : FiniteListing U)
    (indices : FiniteListing I) (source : LabelIso U U) (slots : LabelIso I I) :
    Finite (ElectionSPActualEquivariantFunction source slots) := by
  classical
  let listing := electionRMTAllPhaseEquivariantOwnerListing vertices indices source slots
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- The actual return on one owner fiber is the source permutation raised
to the complete slot-orbit period. Its cycle profile includes empty fibers. -/
def networkOwnerProfile {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots) : NumericCycleProfile :=
  electionSPActualFunctionFiberReturnProfile vertices source slots owner
    (permutationOrbitRepresentative slots orbit) (finiteOrbitPeriod indices slots orbit)
    (finite_orbit_period_exact indices slots orbit)

/-- The complete coefficient of a single ownership map. The gate is an
explicit predicate on the whole expanded state family; it is not a weight
or count callback. Every returned state assignment and factor is retained. -/
def networkOwnerWeight (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (gate : (I → machine.State) → Prop) (owner : ElectionSPActualEquivariantFunction source slots) : Nat :=
  letI := network_state_finite machine
  letI := network_orbits_finite indices slots
  populationSum (fun codes : {codes : PermutationOrbit slots → machine.State //
      gate (networkReturnedExpansion machine indices slots exchange codes)} =>
    populationProduct (fun orbit => gamma (networkOwnerProfile vertices indices source slots owner orbit)
      (networkSlotParity slots exchange (finiteOrbitPeriod indices slots orbit)
        (permutationOrbitRepresentative slots orbit)) (codes.val orbit)))

/-- Sum over all equivariant ownership maps, not merely one representative
of each histogram. The physical phase/multinomial multiplicities are thus
counted literally, before any proved histogram regrouping. -/
def networkOwnerSum (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (gate : (I → machine.State) → Prop) : Nat :=
  letI := network_owners_finite vertices indices source slots
  populationSum (networkOwnerWeight machine gamma vertices indices source slots exchange gate)

/-- The ring coefficient is the common ownership sum with the full closed
word gate and the actual closing-position pole gauge. -/
def networkDirectRingCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2) × Bool) : Nat :=
  networkOwnerSum machine gamma (numericCycleProfileVertexListing profile) (finListing (n+2))
    (numericCycleProfilePermutation profile)
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd)
    (electionRMTFiniteOwnerPoleMode n phase) (NetworkClosedAccepted machine)

/-- All signed boundary phases, now using only literal equivariant owners
and the already closed uniform Gamma program. -/
def networkDirectRingNumerator (machine : NetworkRecognizer) (profile : NumericCycleProfile) (n : Nat) : Nat :=
  populationSum (fun phase : Fin (n+2) × Bool =>
    electionRMTNumericBoundaryProfileFactor profile n phase *
      networkDirectRingCoefficient machine (networkGammaEvaluator machine)
        (electionRMTNumericBoundaryRemovalProfile profile n phase) n phase)

/-- Exact original-degree normalization; degrees below three give zero. -/
def networkDirectRingDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  if 3 ≤ degree then networkDirectRingNumerator machine profile (degree-2) / (2*degree) else 0

/-- Every original degree is included in the direct ownership R program. -/
def networkDirectRingCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  populationSum (fun degree : Fin (numericCycleProfileWeight profile+1) =>
    networkDirectRingDegree machine profile degree.val)

end ReducibleFlow.Statement
