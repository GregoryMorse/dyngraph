module

public import LNF.Reducible.SeedScanCostWitnessData
public import LNF.Reducible.FiniteRepairExecution
public import LNF.Reducible.DeletionReportedDriver

public section

/-!
Exact operational counterexample to the coarse claim that the candidate
SEQUENCE K has at most n entries and total seed-scan in-degree at most m.
Both candidate phases are internally duplicate-free, but phase b restarts
its visited set and c is scanned again. All graph, DFS, deletion, old/current
static runs, affected set and actual K facts are proved, not assumed.
-/

set_option autoImplicit false
namespace LNF.Reducible.CostWitness
open LNF ReducibleFlow.Formal
attribute [local instance] vertexForall vertexExists optionForall

private theorem order_eq (I : CollapseInputs Vertex) (order : List Vertex)
    (permutation : order.Perm I.vertices)
    (sorted : order.Pairwise (fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))) :
    reversePreorder I = order := by
  apply List.Perm.eq_of_pairwise (le := fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))
  · intro lhs rhs _ _ forward backward
    exact Option.some.inj (I.jungle.pre_injective _ _ (Nat.le_antisymm backward forward))
  · exact reversePreorder_order I
  · exact sorted
  · exact (List.mergeSort_perm I.vertices _).trans permutation.symm

theorem oldOrder : reversePreorder oldInputs = [.z, .b, .c, .a, .u] :=
  order_eq oldInputs _ (by decide) (by decide)

theorem currentOrder : reversePreorder currentInputs = [.b, .z, .c, .a, .u] :=
  order_eq currentInputs _ (by decide) (by decide)

@[expose] def oldOutput : CollapseState Vertex :=
  (collapseStagesFuel oldInputs [.z, .b, .c, .a, .u] initialState).getD initialState

def currentOutput : CollapseState Vertex :=
  (collapseStagesFuel currentInputs [.b, .z, .c, .a, .u] initialState).getD initialState

private theorem option_eq_getD {α : Type} (value : Option α) (fallback : α)
    (hasValue : value.isSome = true) : value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some result => rfl

theorem oldRun : collapse oldInputs = some oldOutput := by
  rw [collapse, collapseStages_eq_fuel, oldOrder]
  exact option_eq_getD _ _ (by decide)

theorem currentRun : collapse currentInputs = some currentOutput := by
  rw [collapse, collapseStages_eq_fuel, currentOrder]
  exact option_eq_getD _ _ (by decide)

/-- Old c heads the loop {b,z}; the surviving z->b edge stays INSIDE it. -/
theorem oldHeaders : ∀ node, oldOutput.headers node =
    if node = .b ∨ node = .z then some .c else none := by decide

theorem oldTypes : ∀ node, oldOutput.types node =
    if node = .c then .reducible else .nonheader := by decide

theorem currentHeaders : ∀ node, currentOutput.headers node =
    if node = .b ∨ node = .z then some .c else none := by decide

theorem currentTypes : ∀ node, currentOutput.types node =
    if node = .c then .reducible else .nonheader := by decide

theorem oldStrict : StrictHeaders oldJungle oldOutput.headers :=
  collapse_strict_headers oldInputs registered unique oldRun

/-- Full primitive D1--D3 report interface for exactly this TREE deletion. -/
theorem deletionReport : DeletionReportContract oldInputs currentInputs .c .b (some moved) := by
  refine ⟨rfl, singleDeletion, ?_, ?_⟩
  · intro impossible
    contradiction
  · intro nodes report
    have same := Option.some.inj report
    subst nodes
    exact ⟨oldTree, movedExactlyOldSubtree, outsideParents⟩

theorem oldHU : HUreducible (collapseGraph oldInputs) none :=
  collapse_success_augmented_hu oldInputs oldValid registered unique oldRun

theorem currentHU : HUreducible (collapseGraph currentInputs) none :=
  collapse_success_augmented_hu currentInputs currentValid registered unique currentRun

/-- The ACTUAL old-header affected computation, not a supplied A. -/
theorem actualAffected :
    affectedSet oldJungle currentJungle oldOutput.headers oldStrict oldOutput.types vertices moved = [.c] := by
  rw [affectedSet_eq_fuel]
  decide

theorem recomputePhase :
    recomputeCandidates currentJungle vertices moved [.c] = [.b, .c] := by
  unfold recomputeCandidates
  exact order_eq _ _ (by decide) (by decide)

theorem rootPhase : reattachmentCandidates currentJungle vertices moved = [.z, .c, .a, .u] := by
  unfold reattachmentCandidates
  rw [sharedAncestorWalks_eq_fuel]
  decide

@[expose] def candidates : List Vertex :=
  repairCandidates oldJungle currentJungle oldOutput.headers oldStrict oldOutput.types vertices moved

/-- c occurs in BOTH phases. This literal sequence is the paper's K. -/
theorem actualCandidates : candidates = [.b, .c, .z, .c, .a, .u] := by
  unfold candidates
  rw [repairCandidates, actualAffected, recomputePhase, rootPhase]
  rfl

theorem repeatedHeader : candidates.count .c = 2 := by
  rw [actualCandidates]
  decide

theorem candidateCount : candidates.length = 6 := by rw [actualCandidates]; rfl
theorem vertexCount : vertices.length = 5 := rfl

/-- All five surviving REAL edges are counted once in m. -/
theorem currentEdgeCount : edgeCount currentInputs = 5 := by decide

/-- Seven raw predecessor records are scanned across the SIX queries. -/
theorem candidateSeedDegree : degreeWork currentInputs candidates = 7 := by
  rw [actualCandidates]
  decide

theorem candidateCountBoundFalse : ¬ candidates.length ≤ vertices.length := by
  rw [candidateCount, vertexCount]
  decide

theorem candidateDegreeBoundFalse : ¬ degreeWork currentInputs candidates ≤ edgeCount currentInputs := by
  rw [candidateSeedDegree, currentEdgeCount]
  decide

/-- BOTH first numerical clauses of the original coarse corollary fail
on a valid, reachable, accepted TREE deletion with exact D1--D3 report.
No candidate sequence, degree total, affected set or accepted run is a premise. -/
theorem coarseCostCounterexample :
    ValidInput oldInputs ∧ ValidInput currentInputs ∧
    oldInputs.edge .c .b = true ∧
    DeletionReportContract oldInputs currentInputs .c .b (some moved) ∧
    collapse oldInputs = some oldOutput ∧ collapse currentInputs = some currentOutput ∧
    HUreducible (collapseGraph oldInputs) none ∧ HUreducible (collapseGraph currentInputs) none ∧
    candidates = [.b, .c, .z, .c, .a, .u] ∧
    ¬ candidates.length ≤ vertices.length ∧
    ¬ degreeWork currentInputs candidates ≤ edgeCount currentInputs := by
  exact ⟨oldValid, currentValid, by decide, deletionReport, oldRun, currentRun,
    oldHU, currentHU, actualCandidates, candidateCountBoundFalse, candidateDegreeBoundFalse⟩

end LNF.Reducible.CostWitness
