module
public import DagCoveragePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The argument counts labels besides the distinguished vertex `none`.
Thus argument n gives the (n+1)-vertex flat-strong family. -/
def FlatStrongNumberOutput (candidate : Nat → Nat) : Prop :=
  ∀ n, candidate n = Nat.card {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}

def flatStrongNumber (n : Nat) : Nat := (flatStrongFormula n).toNat

end ReducibleFlow.Statement
