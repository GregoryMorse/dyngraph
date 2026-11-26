module

import LNF.CostSums
import LNF.Reducible.DepthCosts
public import LNF.Reducible.SeedScanCostWitness

public section

/-!
Corrected weighted seed-scan bounds for the ACTUAL two-phase candidate
sequence. Each phase is duplicate-free; their concatenation can repeat keys.
The complete current registry and computed phase uniqueness derive 2m.
No accepted result, reducibility assumption or desired cost certificate is used.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem degreeWork_le_edges_of_nodup (I : CollapseInputs V) (nodes : List V)
    (unique : nodes.Nodup) (contained : nodes ⊆ I.vertices) :
    degreeWork I nodes ≤ edgeCount I := by
  exact vertexWeightSum_le_of_nodup_subset (inDegree I) unique contained

theorem degreeWork_le_of_sublist (I : CollapseInputs V) {first second : List V}
    (sublist : first.Sublist second) : degreeWork I first ≤ degreeWork I second :=
  vertexWeightSum_le_of_sublist (inDegree I) sublist

variable [DecidableEq V]

theorem recomputeCandidates_degree_le_edges (I : CollapseInputs V) (J : Jungle V)
    (vertices moved affected : List V) (unique : vertices.Nodup)
    (registered : ∀ node, node ∈ I.vertices) :
    degreeWork I (recomputeCandidates J vertices moved affected) ≤ edgeCount I :=
  degreeWork_le_edges_of_nodup I _ (recomputeCandidates_nodup J vertices moved affected unique)
    (fun node _ => registered node)

theorem reattachmentCandidates_degree_le_edges (I : CollapseInputs V) (J : Jungle V)
    (vertices moved : List V) (registered : ∀ node, node ∈ I.vertices) :
    degreeWork I (reattachmentCandidates J vertices moved) ≤ edgeCount I :=
  degreeWork_le_edges_of_nodup I _ (reattachmentCandidates_nodup J vertices moved)
    (fun node _ => registered node)

/-- The corrected GENERAL 2m bound counts every repeated phase-b seed scan. -/
theorem repairCandidates_degree_le_twice_edges (I : CollapseInputs V) (old : Jungle V)
    (headers : V → Option V) (strict : StrictHeaders old headers) (types : V → LoopType)
    (vertices moved : List V) (unique : vertices.Nodup) (registered : ∀ node, node ∈ I.vertices) :
    degreeWork I (repairCandidates old I.jungle headers strict types vertices moved) ≤ 2 * edgeCount I := by
  rw [repairCandidates, degreeWork_append]
  have first := recomputeCandidates_degree_le_edges I I.jungle vertices moved
    (affectedSet old I.jungle headers strict types vertices moved) unique registered
  have second := reattachmentCandidates_degree_le_edges I I.jungle vertices moved registered
  omega

/-- Instantiate the actual maintained rehang caller's computed candidates.
Old R1 supplies the strict OLD headers; the graph weights are CURRENT. -/
theorem rehangCandidates_degree_le_twice_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V)
    (forest : ForestExact old state) (moved : List V) :
    degreeWork current (repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest)
      state.types old.vertices moved) ≤ 2 * edgeCount current :=
  repairCandidates_degree_le_twice_edges current old.jungle _ _ _ _ _ oldUnique registered

/-- Every actual chronological subsequence inherits the same bound,
including a prefix that stops at a rejection. Repetitions are retained. -/
theorem repairCandidateSubsequence_degree_le_twice_edges (I : CollapseInputs V) (old : Jungle V)
    (headers : V → Option V) (strict : StrictHeaders old headers) (types : V → LoopType)
    (vertices moved : List V) (unique : vertices.Nodup) (registered : ∀ node, node ∈ I.vertices)
    (visited : List V)
    (order : visited.Sublist (repairCandidates old I.jungle headers strict types vertices moved)) :
    degreeWork I visited ≤ 2 * edgeCount I :=
  Nat.le_trans (degreeWork_le_of_sublist I order)
    (repairCandidates_degree_le_twice_edges I old headers strict types vertices moved unique registered)

omit [DecidableEq V] in
/-- The preserved counterexample also refutes an OLD-edge-count interpretation. -/
theorem costWitness_old_edgeCount : edgeCount CostWitness.oldInputs = 6 := by decide

omit [DecidableEq V] in
theorem costWitness_seed_degree_exceeds_old_edges :
    ¬ degreeWork CostWitness.currentInputs CostWitness.candidates ≤ edgeCount CostWitness.oldInputs := by
  rw [CostWitness.candidateSeedDegree, costWitness_old_edgeCount]
  decide

end LNF.Reducible
