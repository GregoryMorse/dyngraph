module
public import RationalPartitionIndexModels

/-! Signed R/M/RM block assembly using one ordinary integer-partition
operator. The three component evaluators below are closed finite numeric
programs from the supporting library, not supplied graph-count functions.
Their remaining finite-state program definitions are not hidden imports
in an independent Challenge. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- A bidirected bare block has one fixed realization for either two-label
cycle type and none at another mass. -/
def cBareBlockCount (profile : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight profile = 2 then 1 else 0

/-- The signed block index: bare edge plus R plus M minus RM incidence.
All four terms use exactly the same complete partition/centralizer operator. -/
def cPartitionRMTBlock (bound : Nat) : CycleFunctional :=
  cAdd bound [cCountIndex bound cBareBlockCount,
    cCountIndex bound electionRMTNumericGlobalOriginalRCount,
    cCountIndex bound electionRMTGlobalMExplicitPoleProfileCount,
    cScale bound (-1) (cCountIndex bound electionRMTNumericGlobalOriginalRMCount)]

end ReducibleFlow.Statement
