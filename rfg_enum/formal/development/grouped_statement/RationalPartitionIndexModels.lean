module
public import CompactElectionPackages

/-! Cycle indices as ordinary sums over integer partitions. Source cleanup,
complete-key enumeration and dictionary accumulation are absent from this
mathematical operator; arbitrary component counts remain explicit inputs. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- The complete finite cycle index of one integer-valued component family.
Every partition of every degree through the bound occurs once, with its
full cycle centralizer denominator. The argument is not a lookup oracle in
the final producer: that producer supplies its three literal R/M/RM formulas. -/
def cCountIndex (bound : Nat) (count : NumericCycleProfile → Nat) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size =>
      let profile := cyclePartitionNumericProfile size parts
      mkRat (count profile : Int) (numericCycleCentralizerFactor profile) *
        observe (unrestrictedCycleProfileWord profile)))).sum

end ReducibleFlow.Statement
