module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

end

section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


abbrev DAGraph (V : Type u) := {E : V → V → Prop // Acyclic E}

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

end

section
universe u w
variable {V : Type u} {W : Type w}
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

end

section
universe u
variable {V : Type u}
abbrev FixedSingleSourceDAG (V : Type u) :=
  {graph : DAGraph (Sum Unit V) // ∀ v, Source graph.val v ↔ v = .inl ()}

end

section
universe u w
variable {V : Type u} {A : Type u} {B : Type w}
def OnlyOutputNeighbor (E : V → V → Prop) (r a : V) : Prop :=
  E a r ∧ ∀ b, E a b → b = r

end

section
universe u
variable {V : Type u}
abbrev FixedSourceMarkedSinkDAG (V : Type u) (r : V) :=
  {graph : FixedSingleSourceDAG V // Sink graph.val.val (.inr r)}

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

def coverageRows (rows free mandatory : Nat) : Int :=
  ∑ z ∈ Finset.range (rows+1), (-1 : Int)^(rows-z) * (rows.choose z : Int) *
    (2^(z*free) : Nat) * ((2^z-1)^mandatory : Nat)


def flatStrongCount (n : Nat) : Nat :=
  Nat.card {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}


def dagPopulation (n sources sinks : Nat) :=
  {graph : DAGraph (Fin n) // Nat.card {v // Source graph.val v} = sources ∧
    Nat.card {v // Sink graph.val v} = sinks}


def coverageCount (rows free mandatory : Nat) : Nat :=
  Nat.card {E : Fin rows → Sum (Fin free) (Fin mandatory) → Prop //
    (∀ row, ∃ column, E row column) ∧ ∀ column, ∃ row, E row (.inr column)}


def coverageTargets (rows mandatory free : Nat) : Int :=
  ∑ v ∈ Finset.range (mandatory+1), (-1 : Int)^(mandatory-v) *
    (mandatory.choose v : Int) * ((2^(v+free)-1)^rows : Nat)


def dagTable : Nat → Nat → Nat → Int
  | 0, sources, sinks => if sources=0 ∧ sinks=0 then 1 else 0
  | n+1, sources, sinks => if sources=0 ∨ n+1<sources ∨ n+1<sinks then 0 else
      ((n+1).choose sources : Int) *
      ∑ isolated ∈ Finset.range (sources+1),
      ∑ lowerSources ∈ Finset.range (n+1-sources+1),
      ∑ lowerSinks ∈ Finset.range (n+1-sources+1),
        dagTable (n+1-sources) lowerSources lowerSinks *
          ((sources.choose isolated : Int) *
            coverageTargets (sources-isolated) lowerSources (n+1-sources-lowerSources) *
            (if isolated+lowerSinks=sinks then 1 else 0))
termination_by n => n
decreasing_by all_goals omega


def flatStrongFormula (n : Nat) : Int :=
  ∑ sources ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    dagTable n sources sinks * (2^(n-sources) : Nat) * (2^(n-sinks) : Nat)


structure DagCoverageSpecification : Prop where
  rows : ∀ rows free mandatory, (coverageCount rows free mandatory : Int) =
    coverageRows rows free mandatory
  targets : ∀ rows mandatory free, (coverageCount rows free mandatory : Int) =
    coverageTargets rows mandatory free
  dag : ∀ n sources sinks, dagTable n sources sinks = (Nat.card (dagPopulation n sources sinks) : Int)
  nonnegative : ∀ n sources sinks, 0 ≤ dagTable n sources sinks
  flat : ∀ n, (flatStrongCount n : Int) = flatStrongFormula n

def markedShot (rows mandatory free hits only : Nat) : Int :=
  (rows.choose hits : Int) * (hits.choose only : Int) * coverageTargets (rows-only) mandatory free

def markedDagTable : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 0
  | n+1, sources, sinks, degree, only =>
      if sources=0 ∨ sinks=0 ∨ n+1<sources ∨ n+1<sinks ∨ n+1<degree ∨ n+1<only ∨ degree<only then 0 else
      if degree=0 then dagTable n (sources-1) (sinks-1) else
      if n+1≤sources then 0 else ((n.choose sources : Nat) : Int) *
        ∑ lowerSources ∈ Finset.range (n+1-sources+1),
        ∑ lowerSinks ∈ Finset.range (n+1-sources+1),
        ∑ lowerDegree ∈ Finset.range (n+1-sources+1),
        ∑ lowerOnly ∈ Finset.range (n+1-sources+1),
          markedDagTable (n+1-sources) lowerSources lowerSinks lowerDegree lowerOnly *
          ∑ isolated ∈ Finset.range (sources+1), (sources.choose isolated : Int) *
          ∑ hits ∈ Finset.range (sources+1), ∑ monopolies ∈ Finset.range (sources+1),
            (if lowerDegree=0 → 0<hits then markedShot (sources-isolated)
              (lowerSources-(if lowerDegree=0 then 1 else 0))
              ((n+1-sources-1)-(lowerSources-(if lowerDegree=0 then 1 else 0))) hits monopolies else 0) *
            (if isolated+lowerSinks=sinks ∧ hits+lowerDegree=degree ∧ monopolies+lowerOnly=only then 1 else 0)
termination_by n => n
decreasing_by all_goals omega


def markedSourceChoice (n sources indegree degree : Nat) (hit only : Bool) : Nat :=
  if only = (hit && decide (degree=1)) ∧ (indegree=0 → hit=true) ∧
      hit.toNat + (sources-(if indegree=0 then 1 else 0)) ≤ degree then
    ((n-1)-(sources-(if indegree=0 then 1 else 0))).choose
      ((degree-hit.toNat)-(sources-(if indegree=0 then 1 else 0))) else 0


def markedSourceTable (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior 0 (fun m =>
    ∑ sources ∈ Finset.range (m+2), markedDagTable (m+1) sources sinks indegree only *
      (markedSourceChoice (m+1) sources indegree degree hit sole : Int)))


def sinkCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Sink E v}

def singleSourcePopulation (n degree sinks : Nat) :=
  {graph : FixedSingleSourceDAG (Fin n) //
    Nat.card {v // graph.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val = sinks}

def monopolyCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // OnlyOutputNeighbor E r v}


def sourceCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Source E v}

def incomingCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // E v r}

def markedDagPopulation (n sources sinks degree only : Nat) :=
  {graph : {graph : DAGraph (Option (Fin n)) // Sink graph.val none} //
    sourceCard graph.val.val = sources ∧ sinkCard graph.val.val = sinks ∧
    incomingCard graph.val.val none = degree ∧ monopolyCard graph.val.val none = only}

def sourceDegreeChoice (n sources degree : Nat) : Nat :=
  if sources ≤ degree then (n-sources).choose (degree-sources) else 0

def singleSourceTable (n degree sinks : Nat) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior
    (if degree=0 ∧ sinks=1 then 1 else 0) (fun m =>
      ∑ sources ∈ Finset.range (m+2), dagTable (m+1) sources sinks *
        (sourceDegreeChoice (m+1) sources degree : Int)))


def markedSourcePopulation (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) :=
  {graph : FixedSourceMarkedSinkDAG (Option (Fin n)) none //
    Nat.card {v // graph.val.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val.val = sinks ∧
    incomingCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = indegree ∧
    decide (graph.val.val.val (.inl ()) (.inr none)) = hit ∧
    monopolyCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = only ∧
    decide (OnlyOutputNeighbor graph.val.val.val (.inr none) (.inl ())) = sole}


structure RefinedDagSpecification : Prop where
  single : ∀ n degree sinks, singleSourceTable (n+1) degree sinks =
    (Nat.card (singleSourcePopulation n degree sinks) : Int)
  marked : ∀ n sources sinks degree only, markedDagTable (n+1) sources sinks degree only =
    (Nat.card (markedDagPopulation n sources sinks degree only) : Int)
  combined : ∀ n degree sinks indegree hit only sole,
    markedSourceTable (n+2) degree sinks indegree hit only sole =
      (Nat.card (markedSourcePopulation n degree sinks indegree hit only sole) : Int)
  empty : ∀ degree sinks indegree hit only sole,
    singleSourceTable 0 degree sinks = 0 ∧ markedSourceTable 0 degree sinks indegree hit only sole = 0 ∧
      markedSourceTable 1 degree sinks indegree hit only sole = 0
  nonnegative : ∀ n sources sinks degree indegree hit only sole,
    0 ≤ singleSourceTable n degree sinks ∧ 0 ≤ markedDagTable n sources sinks degree only ∧
      0 ≤ markedSourceTable n degree sinks indegree hit only sole

theorem all_refined_dag_package : DagCoverageSpecification ∧ RefinedDagSpecification := by sorry

end

end ReducibleFlow.Statement
