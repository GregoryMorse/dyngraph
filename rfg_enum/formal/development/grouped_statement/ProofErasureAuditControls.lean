module
public meta import ProofErasedStatementAudit
public meta import StatementDependencyAudit

/-! All declarations are proved. These controls distinguish predicate meaning,
runtime data and proof-only implementation dependencies of a constructor. -/
@[expose] public section
namespace ReducibleFlow.Statement

def erasureControlAux (n : Nat) : Nat := n + 1

theorem erasureControlWitness (n : Nat) : erasureControlAux n = n + 1 := rfl

def erasureControlData (n : Nat) : Fin (n + 2) :=
  ⟨n + 1, by
    have witness := erasureControlWitness n
    exact Nat.lt_succ_self (n + 1)⟩

def erasureControlPredicate (n : Nat) : Prop := n % 2 = 0

def erasureControlBranch (n : Nat) : Nat :=
  if n % 2 = 0 then n + 7 else n + 11

theorem erasureControlResult (n : Nat) :
    (erasureControlData n).val = n + 1 ∧
    (erasureControlPredicate n ↔ n % 2 = 0) ∧
    erasureControlBranch n = if n % 2 = 0 then n + 7 else n + 11 :=
  ⟨rfl, Iff.rfl, rfl⟩

#audit_statement [ReducibleFlow.Statement.erasureControlResult] to "proof_erasure_control_original.json"
#audit_proof_erased [ReducibleFlow.Statement.erasureControlResult] to "proof_erasure_control_erased.json"

end ReducibleFlow.Statement
