module
public import ProfilePackages
public import NumericFixedHeaderProfileTransition

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Addresses of the six simultaneous equivariant profile tables.
The two marked tables have the combined mass of their two private colours. -/
inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)

/-- Mass is the primary recursion parameter; stage breaks same-mass calls. -/
def cycleRank : CycleAddress → Nat
  | .block p _ => 6*cycleMass p
  | .acyclic p _ => 6*cycleMass p+1
  | .marked p q _ => 6*(cycleMass p+cycleMass q)+2
  | .reachable _ p _ => 6*cycleMass p+3
  | .markedReachable p q _ => 6*(cycleMass p+cycleMass q)+4
  | .header p => 6*cycleMass p+5

/-- One simultaneous arithmetic update. All six cells are finite sums over
integer inventories and bounded cycle selections; no graph population is
read by this operator. The independent statement expands their bodies. -/
def cycleTransition (values : CycleAddress → Int) : CycleAddress → Int
  | .block p o => blockProfileTransitionCell
      (fun q => (values (.header q)).toNat) (fun q r => (values (.block q r)).toNat) p o
  | .acyclic p o => acyclicProfileTransitionCell
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p o
  | .marked p q o => markedAcyclicProfileTransitionCell
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p q o
  | .reachable a p o => reachableProfileTransitionCell
      (fun q r => (values (.acyclic q r)).toNat) (fun a q r => (values (.reachable a q r)).toNat) a p o
  | .markedReachable p q o => markedReachableProfileTransitionCell
      (fun p q r => values (.marked p q r)) (fun p q r => values (.markedReachable p q r)) p q o
  | .header p => fixedHeaderProfileTransitionCell (fun p q r => values (.markedReachable p q r)) p

/-- Literal zero-seeded evaluation. A rank-plus-one number of rounds suffices;
the iteration is an ordinary finite reference algorithm, not a solver. -/
def cycleRun : Nat → CycleAddress → Int
  | 0,_ => 0
  | n+1,address => cycleTransition (cycleRun n) address

/-- Graph-defined interpretation used only in proofs, not by cycleRun. -/
def cycleInterpretation : CycleAddress → Int
  | .block p o => numericEquivariantBlockTable p o.multiplicity
  | .acyclic p o => numericEquivariantAcyclicTable p o.multiplicity
  | .marked p q o => numericEquivariantMarkedAcyclicTable p q o.multiplicity
  | .reachable a p o => numericEquivariantReachableTable a p o.multiplicity
  | .markedReachable p q o => numericEquivariantMarkedReachableTable p q o.multiplicity
  | .header p => numericFixedHeaderTable p

theorem cycle_interpretation_fixed (address : CycleAddress) :
    cycleTransition cycleInterpretation address=cycleInterpretation address := by
  cases address with
  | block p o => exact congrArg (fun n : Nat => (n : Int)) (block_profile_transition_cell_model p o)
  | acyclic p o => exact congrArg (fun n : Nat => (n : Int)) (acyclic_profile_transition_cell_model p o)
  | marked p q o => exact marked_acyclic_profile_transition_cell_model p q o
  | reachable a p o => exact congrArg (fun n : Nat => (n : Int)) (reachable_profile_transition_cell_model a p o)
  | markedReachable p q o => exact marked_reachable_profile_transition_cell_model p q o
  | header p => exact congrArg (fun n : Nat => (n : Int)) (fixed_header_profile_transition_cell_model p)

end ReducibleFlow.Statement
