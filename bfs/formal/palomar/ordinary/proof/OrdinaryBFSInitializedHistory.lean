module
public import OrdinaryBFSMixedHistory
public import OrdinaryBFSLinkedInit
public import OrdinaryBFSInitialBoundaries

@[expose] public section

set_option autoImplicit false

/-! BFS:14,18–20,37 and S06.histories. Initialize the logical and linked
representations from the graph, then preserve the same certificate at
every step of a finite history of the executable updates. -/
namespace DynamicLexBFS.OrdinaryBFSInitializedHistory
open OrdinaryBFSState OrdinaryBFSInitialize OrdinaryBFSLinkedInit OrdinaryBFSInitialBoundaries
open OrdinaryBFSMixedStep OrdinaryBFSMixedHistory ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def initializeCertificate (succ : α → List α) (r : α) (vertices : List α) : Option (Certificate α) := do
  let result := initializeBFS succ r vertices
  let linked ← linkOrder r result.state
  return ⟨result.state,linked.tree,linked.sizes,boundaryArray result.state⟩

theorem initialize_certificate_correct (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) :
    ∃ state, initializeCertificate succ r vertices = some state ∧ ValidCertificate E r state ∧
      state.view.order ⊆ vertices ∧ state.ends.size ≤ state.view.order.length := by
  let result := initializeBFS succ r vertices
  obtain ⟨valid,_,included,_⟩ := initialize_correct E succ r vertices root closed rows
  obtain ⟨linked,ran,physical,sizes⟩ := link_order_correct E r result.state valid
  obtain ⟨ends,budget⟩ := boundary_array_correct E r result.state valid
  refine ⟨⟨result.state,linked.tree,linked.sizes,boundaryArray result.state⟩,?_,
    ⟨valid,physical,sizes,ends⟩,included,budget⟩
  simp [initializeCertificate,result,ran]

theorem initialized_mixed_total (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Closed E vertices) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (ops : List (Update α)) (input : Admitted r vertices E ops) :
    ∃ initial final, initializeCertificate succ r vertices = some initial ∧
      CheckedExecution r vertices E initial ops final ∧ ValidCertificate (graphAfterHistory E ops) r final := by
  obtain ⟨initial,ran,valid,_,_⟩ := initialize_certificate_correct E succ r vertices root closed rows
  obtain ⟨final,trace,checked⟩ := mixed_total r vertices E initial valid ops input
  exact ⟨initial,final,ran,trace,checked⟩

end DynamicLexBFS.OrdinaryBFSInitializedHistory
