module
public import UnifiedRecurrencePackages

/-! Literal proper-region self-cores. The hierarchy is the recursive SCC
deletion hierarchy, not the class of arbitrary single-entry induced sets. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def SelfcoreGraph (V : Type) (first second : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧
    T1T2Collapse E first ∧ T1T2Collapse E second ∧
    ∀ T entry, HierarchyDescent E (fun _ => True) first T entry →
      ¬T first → ¬T second → ∃ vertex, T = fun other => other = vertex}

def SelfcoreOutput (candidate : Nat → Nat) : Prop :=
  ∀ n, candidate n = if domain : 2 ≤ n then
    Nat.card (SelfcoreGraph (Fin n)
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) domain⟩
      ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) domain⟩) else 0

def selfcoreCount (n : Nat) : Nat :=
  if 2 ≤ n then (OeisLabeledSelfcoreNative n).toNat else 0

structure SelfcoreFamilySpecification : Prop where
  total : SelfcoreOutput selfcoreCount
  allLabels : ∀ (V : Type) [Finite V] (first second : V), second ≠ first →
    selfcoreCount (Nat.card V) = Nat.card (SelfcoreGraph V first second)

end ReducibleFlow.Statement
