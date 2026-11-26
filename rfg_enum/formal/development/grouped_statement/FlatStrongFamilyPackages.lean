module
public import FlatStrongFamilyModels

@[expose] public section
namespace ReducibleFlow.Statement

theorem flat_strong_family_package : FlatStrongNumberOutput flatStrongNumber := by
  intro n
  change (flatStrongFormula n).toNat = flatStrongCount n
  rw [← dag_coverage_package.flat n]
  exact Int.toNat_natCast _

theorem flat_strong_number_output_unique (candidate : Nat → Nat)
    (specified : FlatStrongNumberOutput candidate) : candidate = flatStrongNumber := by
  funext n
  exact (specified n).trans (flat_strong_family_package n).symm

end ReducibleFlow.Statement
