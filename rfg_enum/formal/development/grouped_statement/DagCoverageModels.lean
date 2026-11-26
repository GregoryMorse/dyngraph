module
public import CompactElectionPackages

/-! Ordinary finite-sum interfaces for coverage and source/sink-refined
acyclic graphs. These definitions contain no cache or graph-count oracle. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

/-- Matrices using every row and every mandatory column; free columns
are unrestricted. Zero rows or columns retain their usual empty conventions. -/
def coverageCount (rows free mandatory : Nat) : Nat :=
  Nat.card {E : Fin rows → Sum (Fin free) (Fin mandatory) → Prop //
    (∀ row, ∃ column, E row column) ∧ ∀ column, ∃ row, E row (.inr column)}

/-- Inclusion-exclusion on the rows. -/
def coverageRows (rows free mandatory : Nat) : Int :=
  ∑ z ∈ Finset.range (rows+1), (-1 : Int)^(rows-z) * (rows.choose z : Int) *
    (2^(z*free) : Nat) * ((2^z-1)^mandatory : Nat)

/-- Inclusion-exclusion on mandatory target columns. -/
def coverageTargets (rows mandatory free : Nat) : Int :=
  ∑ v ∈ Finset.range (mandatory+1), (-1 : Int)^(mandatory-v) *
    (mandatory.choose v : Int) * ((2^(v+free)-1)^rows : Nat)

/-- Exact source/sink-refined DAG table. The first-source layer is removed
before every recursive call; all zero and out-of-range cells are explicit. -/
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

/-- Literal DAG populations, with sources and sinks counted as vertex sets. -/
def dagPopulation (n sources sinks : Nat) :=
  {graph : DAGraph (Fin n) // Nat.card {v // Source graph.val v} = sources ∧
    Nat.card {v // Sink graph.val v} = sinks}

/-- Strong graphs whose deletion of the distinguished label is acyclic.
The argument counts private labels, so zero means a singleton whole graph. -/
def flatStrongCount (n : Nat) : Nat :=
  Nat.card {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}

/-- Closed flat-strong count, using the same explicitly generated DAG table. -/
def flatStrongFormula (n : Nat) : Int :=
  ∑ sources ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    dagTable n sources sinks * (2^(n-sources) : Nat) * (2^(n-sinks) : Nat)

/-- Both coverage sieves, every DAG coefficient, and the distinguished-
vertex flat-strong count, all including order zero. -/
structure DagCoverageSpecification : Prop where
  rows : ∀ rows free mandatory, (coverageCount rows free mandatory : Int) =
    coverageRows rows free mandatory
  targets : ∀ rows mandatory free, (coverageCount rows free mandatory : Int) =
    coverageTargets rows mandatory free
  dag : ∀ n sources sinks, dagTable n sources sinks = (Nat.card (dagPopulation n sources sinks) : Int)
  nonnegative : ∀ n sources sinks, 0 ≤ dagTable n sources sinks
  flat : ∀ n, (flatStrongCount n : Int) = flatStrongFormula n

end ReducibleFlow.Statement
