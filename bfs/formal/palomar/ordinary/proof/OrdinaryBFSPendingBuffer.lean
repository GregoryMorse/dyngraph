module
public import OrdinaryBFSIndexedInsertionQueues

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The indexed pending-row read returns a
duplicate-free buffer. Its actual length, together with the insertion
queue journal, is bounded linearly at a represented queue state. The
other live components of the update are counted separately. -/
namespace DynamicLexBFS.OrdinaryBFSPendingBuffer
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSInsertionQueues
open OrdinaryBFSInsertionRowIndex (row_lookup)
open OwnedChildLists (member)
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem indexed_rows_distinct (table : Index α) (rows : α → List α) (rep : Represents table rows)
    (p : α) : (rows p).Nodup :=
  List.Pairwise.of_map (member p) (fun _ _ diff same => diff (congrArg (member p) same))
    (List.nodup_cons.mp (rep.rows_linked p).1).2

theorem pending_buffer (s : Indexed α) (q : Queues α) (rep : Refines s q) (owner : α)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    ∃ row, read s.here.table owner = some (row,row.length+2) ∧ row.Nodup ∧
      row.length ≤ vertices.length ∧ journalTotal s + row.length ≤ 10*vertices.length := by
  let row := bucket q.here owner
  have distinct : row.Nodup := indexed_rows_distinct s.here.table (bucket q.here) rep.here.linked owner
  have size := distinct.length_le_of_subset (fun v _ => allVertices v)
  have journal := journal_on_universe s q rep vertices allVertices
  exact ⟨row,row_lookup s.here q.here owner rep.here,distinct,size,by omega⟩

end DynamicLexBFS.OrdinaryBFSPendingBuffer
