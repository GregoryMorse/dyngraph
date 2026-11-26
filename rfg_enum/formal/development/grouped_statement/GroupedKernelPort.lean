module
public import RecurrenceProducerPorts

/-! The grouped kernel is specified by its complete retained-position sum.
The right side is the explicit signed tree-factor formula, not a supplied
graph count, histogram table or coefficient oracle. -/
@[expose] public section
namespace ReducibleFlow.Statement

def RetainedKernelOutput (candidate : List Nat → Nat → Int) : Prop :=
  ∀ weights total, candidate weights total = retainedSubsetKernel weights total

theorem retained_kernel_output_native : RetainedKernelOutput groupedMassKernel :=
  grouped_mass_kernel_subsets

theorem retained_kernel_output_unique (candidate : List Nat → Nat → Int)
    (specified : RetainedKernelOutput candidate) : candidate = groupedMassKernel := by
  funext weights total
  exact (specified weights total).trans (grouped_mass_kernel_subsets weights total).symm

end ReducibleFlow.Statement
