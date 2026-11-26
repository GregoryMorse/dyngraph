module
public import GammaPhysicalModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_period_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (orbit : PermutationOrbit action) :
    gammaPeriod action orbit = finiteOrbitPeriod vertices action orbit := by
  rw [← finite_orbit_length_eq_period]
  unfold gammaPeriod PermutationOrbitLength
  exact (listing_nat_card (orbitVertexFiberListing vertices action orbit)).trans
    (cardinality_from_listing _ _).symm

theorem gamma_crossing_factor_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat)
    (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) :
    gammaCrossingFactor action gamma graph orbit =
      electionT2RootedGammaCrossingOrbitFactor vertices action gamma graph orbit := by
  unfold gammaCrossingFactor electionT2RootedGammaCrossingOrbitFactor
  rw [election_t2_actual_ROOTED_orbit_ENTIRE_invariant_observation_IS_actual_representative_value,
    election_t2_actual_ROOTED_orbit_ENTIRE_invariant_observation_IS_actual_representative_value,
    election_t2_actual_ROOTED_pair_ENTIRE_first_ORBIT_IS_exact_representative_first_ORBIT]
  simp only [electionT2DiagonalPairPredicate, electionT2RootedPairEdgePredicate]
  rw [gamma_period_bridge (productListing vertices vertices), gamma_period_bridge vertices]
  rfl

theorem gamma_physical_census_bridge {V : Type} [Finite V] (vertices : FiniteListing V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCensus action gamma = electionT2RootedGammaSomeCensus vertices action gamma := by
  unfold gammaPhysicalCensus electionT2RootedGammaSomeCensus
  rw [listing_sum (electionT2EqOriginalFixedSomeStrongListing vertices action)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  congr 1
  unfold electionT2RootedGammaCrossingKernel
  rw [listing_product (permutationOrbitListing (productListing vertices vertices) (action.product action))]
  exact congrArg List.prod (List.map_congr_left (fun orbit _ =>
    gamma_crossing_factor_bridge vertices action gamma graph orbit))

theorem gamma_numeric_census_bridge (word : List GammaNode) :
    gammaNumericCensus word = electionT2NumericReturnedGammaSomeCensus word := by
  unfold gammaNumericCensus electionT2NumericReturnedGammaSomeCensus
  split
  · rename_i positive
    unfold electionT2CycleProfileGammaSomeCensus
    rw [gamma_physical_census_bridge (sigmaListing (finListing word.length)
      (fun i => finListing (word[i.val]).fst))]
  · rfl

theorem gamma_physical_cycle_bridge {V : Type} [Finite V]
    (vertices : FiniteListing V) (action : LabelIso V V) (base : V)
    (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCycle action base gamma = gammaCycleTerm vertices action base gamma := by
  unfold gammaPhysicalCycle gammaCycleTerm
  simp only [gamma_period_bridge vertices,
    listing_product (permutationOrbitListing vertices action)]

#print axioms gamma_physical_census_bridge
#print axioms gamma_numeric_census_bridge
#print axioms gamma_physical_cycle_bridge
end ReducibleFlow.Statement
