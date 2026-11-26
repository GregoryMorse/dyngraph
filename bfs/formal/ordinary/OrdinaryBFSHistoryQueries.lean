module
public import OrdinaryBFSPathQuery
public import OrdinaryBFSFiniteHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:34. The reachability and shortest-path queries read the actual
linked certificate returned by every prefix of an admitted mixed
history. Splitting the checked execution keeps both parts of that trace. -/
namespace DynamicLexBFS.OrdinaryBFSHistoryQueries
open OrdinaryBFSPathQuery OrdinaryBFSMixedStep OrdinaryBFSMixedHistory
open OrdinaryBFSInitializedHistory OrdinaryBFSFiniteHistory
open Completion (Reachable Closed)
variable {α : Type} [DecidableEq α]

def reachQuery (tree : VirtualTree.State α) (v : α) : Bool × Nat :=
  ((tree.level v).isSome,2)

def QueryReady (E : α → α → Bool) (r : α) (s : Certificate α) : Prop :=
  ∀ v, ((reachQuery s.tree v).1 = true ↔ Reachable E r v) ∧ (reachQuery s.tree v).2 = 2 ∧
    (Reachable E r v → ∃ xs, query r s.tree v = some ⟨some xs,6*xs.length+4⟩ ∧
      xs.Nodup ∧ Route E r v (s.view.level v) xs ∧
      (∀ k, Metric.Walk E r v k → s.view.level v ≤ k)) ∧
    (¬Reachable E r v → query r s.tree v = some ⟨none,4⟩)

theorem certified_queries (E : α → α → Bool) (r : α) (s : Certificate α) (valid : ValidCertificate E r s) :
    QueryReady E r s := by
  intro v
  have label := congrFun valid.linked.levels v
  have membership := valid.view.view.bfs.2.2.1 v
  refine ⟨?_,rfl,query_found E r v s.view valid.view s.tree valid.linked,
    query_missing E r v s.view valid.view s.tree valid.linked⟩
  by_cases seen : v ∈ s.view.order
  · simp [reachQuery,label,OrdinaryBFSState.guardState,seen,membership]
  · simp [reachQuery,label,OrdinaryBFSState.guardState,seen,membership]

theorem before_valid (r : α) (vertices : List α) (E : α → α → Bool) (start final : Certificate α)
    (ops : List (Update α)) (run : CheckedExecution r vertices E start ops final) : ValidCertificate E r start := by
  cases run with
  | nil _ _ valid => exact valid
  | cons _ _ _ _ _ _ valid _ _ => exact valid

theorem after_valid (r : α) (vertices : List α) (E : α → α → Bool) (start final : Certificate α)
    (ops : List (Update α)) (run : CheckedExecution r vertices E start ops final) :
    ValidCertificate (graphAfterHistory E ops) r final := by
  induction run with
  | nil _ _ valid => exact valid
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

theorem split_checked (r : α) (vertices : List α) (E : α → α → Bool) (start final : Certificate α)
    (passed pending : List (Update α)) (run : CheckedExecution r vertices E start (passed ++ pending) final) :
    ∃ middle, CheckedExecution r vertices E start passed middle ∧
      CheckedExecution r vertices (graphAfterHistory E passed) middle pending final := by
  induction passed generalizing E start with
  | nil => exact ⟨start,.nil E start (before_valid r vertices E start final pending run),run⟩
  | cons op rest ih =>
    cases run with
    | cons _ _ first _ _ _ valid step tail =>
      obtain ⟨middle,head,wait⟩ := ih (graphAfter E op) first tail
      exact ⟨middle,.cons E start first middle op rest valid step head,wait⟩

theorem queries_at_cut (r : α) (vertices : List α) (E : α → α → Bool) (start final : Certificate α)
    (passed pending : List (Update α)) (run : CheckedExecution r vertices E start (passed ++ pending) final) :
    ∃ middle, CheckedExecution r vertices E start passed middle ∧
      CheckedExecution r vertices (graphAfterHistory E passed) middle pending final ∧
      QueryReady (graphAfterHistory E passed) r middle := by
  obtain ⟨middle,head,tail⟩ := split_checked r vertices E start final passed pending run
  exact ⟨middle,head,tail,certified_queries _ r middle (after_valid r vertices E start middle passed head)⟩

theorem finite_history_queries (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (ops : List (Update α)) (input : GoodInputs vertices E ops) :
    ∃ start final, initializeCertificate succ r vertices = some start ∧
      CheckedExecution r vertices E start ops final ∧
      ∀ passed pending, ops = passed ++ pending →
        ∃ middle, CheckedExecution r vertices E start passed middle ∧
          CheckedExecution r vertices (graphAfterHistory E passed) middle pending final ∧
          QueryReady (graphAfterHistory E passed) r middle := by
  obtain ⟨start,final,ran,trace,_⟩ := finite_history_total E succ r vertices root closed rows ops input
  refine ⟨start,final,ran,trace,?_⟩
  intro passed pending split
  exact queries_at_cut r vertices E start final passed pending (split ▸ trace)

end DynamicLexBFS.OrdinaryBFSHistoryQueries
