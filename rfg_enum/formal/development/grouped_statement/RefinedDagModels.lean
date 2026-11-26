module
public import DagCoverageModels

/-! The other three refined DAG tables use the same coverage kernel and
unmarked DAG producer. All coordinates are literal graph statistics. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
open Classical

/-- Choose an outgoing neighborhood covering every source of the old DAG. -/
def sourceDegreeChoice (n sources degree : Nat) : Nat :=
  if sources ≤ degree then (n-sources).choose (degree-sources) else 0
/-- The three marked shooting statistics: selected rows, mark hits and monopolies. -/
def markedShot (rows mandatory free hits only : Nat) : Int :=
  (rows.choose hits : Int) * (hits.choose only : Int) * coverageTargets (rows-only) mandatory free
/-- A source cover with its mark-hit and sole-neighbor flags. -/
def markedSourceChoice (n sources indegree degree : Nat) (hit only : Bool) : Nat :=
  if only = (hit && decide (degree=1)) ∧ (indegree=0 → hit=true) ∧
      hit.toNat + (sources-(if indegree=0 then 1 else 0)) ≤ degree then
    ((n-1)-(sources-(if indegree=0 then 1 else 0))).choose
      ((degree-hit.toNat)-(sources-(if indegree=0 then 1 else 0))) else 0

/-- The table with a prescribed unique source, including singleton and empty cases. -/
def singleSourceTable (n degree sinks : Nat) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior
    (if degree=0 ∧ sinks=1 then 1 else 0) (fun m =>
      ∑ sources ∈ Finset.range (m+2), dagTable (m+1) sources sinks *
        (sourceDegreeChoice (m+1) sources degree : Int)))

/-- A prescribed sink with its indegree and number of monopoly predecessors. -/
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

/-- Combine the prescribed source with a prescribed distinct marked sink.
Orders zero and one contain no such graph. -/
def markedSourceTable (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior 0 (fun m =>
    ∑ sources ∈ Finset.range (m+2), markedDagTable (m+1) sources sinks indegree only *
      (markedSourceChoice (m+1) sources indegree degree hit sole : Int)))

/-- Source and sink vertex-set cardinalities; these also make sense on empty carriers. -/
def sourceCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Source E v}
/-- Number of sinks. -/
def sinkCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Sink E v}
/-- Incoming neighbors of the mark and vertices whose only outgoing neighbor is the mark. -/
def incomingCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // E v r}
/-- Number of vertices whose only outgoing neighbor is r. -/
def monopolyCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // OnlyOutputNeighbor E r v}

/-- The unique source is the added left-hand singleton; n counts the other labels. -/
def singleSourcePopulation (n degree sinks : Nat) :=
  {graph : FixedSingleSourceDAG (Fin n) //
    Nat.card {v // graph.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val = sinks}
/-- The distinguished sink is none; n counts the remaining labels. -/
def markedDagPopulation (n sources sinks degree only : Nat) :=
  {graph : {graph : DAGraph (Option (Fin n)) // Sink graph.val none} //
    sourceCard graph.val.val = sources ∧ sinkCard graph.val.val = sinks ∧
    incomingCard graph.val.val none = degree ∧ monopolyCard graph.val.val none = only}
/-- All six statistics of the prescribed-source/marked-sink population.
The last incoming/monopoly statistics exclude the added source. -/
def markedSourcePopulation (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) :=
  {graph : FixedSourceMarkedSinkDAG (Option (Fin n)) none //
    Nat.card {v // graph.val.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val.val = sinks ∧
    incomingCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = indegree ∧
    decide (graph.val.val.val (.inl ()) (.inr none)) = hit ∧
    monopolyCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = only ∧
    decide (OnlyOutputNeighbor graph.val.val.val (.inr none) (.inl ())) = sole}

/-- Complete graph interpretations for the three additional table families. -/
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

end ReducibleFlow.Statement
