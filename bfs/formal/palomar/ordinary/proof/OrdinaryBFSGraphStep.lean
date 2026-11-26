module
public import OrdinaryBFSGraphEdit
public import OrdinaryBFSMixedLinkStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Use adjacency rows read from the actual
edited index as the input to the same checked BFS certificate transition. -/
namespace DynamicLexBFS.OrdinaryBFSGraphStep
open OrdinaryBFSGraphEdit OrdinaryBFSIndexedCandidateRows OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSMixedStep OrdinaryBFSMixedLinkStorage
variable {α : Type} [DecidableEq α]

def rowsOf (table : Index α) (v : α) : List α :=
  ((read table v).map Prod.fst).getD []

def operation (insert : Bool) (graph : GraphIndex α) (x y : α) : Update α :=
  if insert then .add x y (rowsOf graph.successor) else .remove x y (rowsOf graph.predecessor)

theorem rows_exact (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) :
    rowsOf s.successor = succ ∧ rowsOf s.predecessor = pred := by
  constructor
  · funext v
    simp [rowsOf,(table_read E s succ pred h v).1]
  · funext v
    simp [rowsOf,(table_read E s succ pred h v).2]

theorem updated_input (insert : Bool) (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) (r x y : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    let result := (OrdinaryBFSGraphEdit.edit insert s x y).1
    Inputs E r vertices (operation insert result x y) ∧
      graphAfter E (operation insert result x y) = Dynamic.update insert E x y := by
  let G := Dynamic.update insert E x y
  let after := (OrdinaryBFSGraphEdit.edit insert s x y).1
  have stored := (edit_correct insert E s succ pred h x y).1
  have rows := rows_exact G after _ _ stored
  change Inputs E r vertices (operation insert after x y) ∧ graphAfter E (operation insert after x y) = G
  cases insert
  · exact ⟨by simpa only [operation,Bool.false_eq_true,ite_false,Inputs,rows.2] using
      (fun v p => stored.predecessor p v),rfl⟩
  · refine ⟨?_,rfl⟩
    simp only [operation,ite_true,Inputs,rows.1]
    exact ⟨stored.successor,fun v _ => allVertices v⟩

theorem graph_and_certificate_step (insert : Bool) (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) (r x y : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (before : Certificate α) (valid : ValidCertificate E r before) (sparse : TreeSupport r before.tree) :
    let result := (OrdinaryBFSGraphEdit.edit insert s x y).1
    let op := operation insert result x y
    ∃ after, Evaluates r (vertices.length+1) op before after ∧
      ValidCertificate (Dynamic.update insert E x y) r after ∧ TreeSupport r after.tree := by
  let result := (OrdinaryBFSGraphEdit.edit insert s x y).1
  let op := operation insert result x y
  obtain ⟨input,updated⟩ := updated_input insert E s succ pred h r x y vertices allVertices
  have ready : Inputs E r vertices op := input
  obtain ⟨after,executed,certified⟩ := step_total E r vertices before valid op ready
  rw [show graphAfter E op = Dynamic.update insert E x y from updated] at certified
  exact ⟨after,executed,certified,evaluates_supported E r vertices _ op before after valid ready executed sparse⟩

end DynamicLexBFS.OrdinaryBFSGraphStep
