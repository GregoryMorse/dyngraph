module
public import GammaPhysicalBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_physical_package : GammaPhysicalSpecification := by
  constructor
  · intro V finite vertices base action large gamma payloads
    have nodes : (fun orbit => (gammaPeriod action orbit, gamma orbit)) =
        (fun orbit => (finiteOrbitPeriod vertices action orbit, gamma orbit)) := by
      funext orbit
      rw [gamma_period_bridge vertices]
    have numeric : gammaNumericCensus = electionT2NumericReturnedGammaSomeCensus :=
      funext gamma_numeric_census_bridge
    rw [gamma_physical_census_bridge vertices action gamma,
      gamma_physical_cycle_bridge vertices action base gamma, nodes, numeric]
    exact gamma_inverse_package V vertices base action large gamma payloads
  · intro I finite cycles nodes partition different choices
    exact gamma_partition_word_strictly_shorter cycles nodes partition different choices

#print axioms gamma_physical_package
end ReducibleFlow.Statement
