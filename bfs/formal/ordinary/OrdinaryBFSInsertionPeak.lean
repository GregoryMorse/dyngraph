module
public import OrdinaryBFSInsertionSuffixSpace
public import OrdinaryBFSDeletionRepairSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Count the indexed insertion's simultaneous records. The two
adjacency indexes are resident during a certificate repair. A link
record holds two pointers. Dense tree metadata, cached child counts,
and both adjacency row-size maps each reserve one slot per vertex. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionPeak
open OrdinaryBFSGraphEdit OrdinaryBFSDeletionRepairSpace
open OrdinaryBFSInsertionScanSpace OrdinaryBFSInsertionQueueSpace OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSIndexedInsertionScan OrdinaryBFSIndexedEmission OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSNumberingSweep OrdinaryBFSIndexedInsertionQueues OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

def RecordBound (graph : GraphIndex α) (treeChild treeRoot : OwnedChildLists.Heap α)
    (numbering : Numbering α) (queued : Indexed α) (ends : Array Nat)
    (n m pending adjacency : Nat) : Prop :=
  ∃ (forward backward : Keys α) (children roots : List (OwnedChildLists.Address α)),
    Covers graph.successor forward ∧ Covers graph.predecessor backward ∧
    DefaultOutside treeChild children ∧ DefaultOutside treeRoot roots ∧ QueueFits queued n ∧
    forward.size+backward.size+children.length+roots.length+numbering.indexSize+numbering.readSize+
      ends.size+liveJournalSize queued+sparseTableSlots queued+pending+adjacency+7*n ≤ 36*n+4*m+1

omit [DecidableEq α] in
theorem records_fit (graph : GraphIndex α) (treeChild treeRoot : OwnedChildLists.Heap α)
    (numbering : Numbering α) (queued : Indexed α) (ends : Array Nat)
    (n m pending adjacency : Nat)
    (direct : TableFits graph.successor n m) (reverse : TableFits graph.predecessor n m)
    (links : Fits treeChild treeRoot (4*n+1))
    (forward : numbering.indexSize ≤ n) (backward : numbering.readSize ≤ n)
    (queues : QueueFits queued n) (endsFit : ends.size ≤ n) (pendingFit : pending ≤ n) (adjacencyFit : adjacency ≤ n) :
    RecordBound graph treeChild treeRoot numbering queued ends n m pending adjacency := by
  obtain ⟨f,fp,fLinks,fPairs,fSize,fPSize⟩ := direct
  obtain ⟨b,bp,bLinks,bPairs,bSize,bPSize⟩ := reverse
  obtain ⟨c,r,cLinks,rLinks,cSize⟩ := links
  have journal := queues.combined
  exact ⟨⟨f,fp⟩,⟨b,bp⟩,c,r,⟨fLinks,fPairs⟩,⟨bLinks,bPairs⟩,cLinks,rLinks,queues,by
    simp only [Keys.size]; omega⟩

omit [DecidableEq α] in
theorem stable_records_fit (graph : GraphIndex α) (s : IndexedBody α) (queued : Indexed α) (ends : Array Nat)
    (n m pending adjacency : Nat)
    (direct : TableFits graph.successor n m) (reverse : TableFits graph.predecessor n m)
    (resident : BodyFits n s) (queues : QueueFits queued n)
    (endsFit : ends.size ≤ n) (pendingFit : pending ≤ n) (adjacencyFit : adjacency ≤ n) :
    RecordBound graph s.tree.children s.tree.roots s.numbering queued ends n m pending adjacency := by
  obtain ⟨c,r,cs,rs,slots⟩ := resident.links
  exact records_fit graph _ _ s.numbering queued ends n m pending adjacency direct reverse
    ⟨c,r,cs,rs,by omega⟩ resident.forward resident.reverse queues endsFit pendingFit adjacencyFit

theorem scan_records_fit (succ : α → List α) (r owner v : α) (lvl n m pending : Nat)
    (s : IndexedBody α) (out : IndexedEmission α) (visited rest : List α) (shape : succ v = visited ++ rest)
    (active : (s.queues.here.table.seen (owner,v) || s.queues.monitor v) = true)
    (resident : EmissionFits succ r owner v lvl n s out)
    (graph : GraphIndex α) (ends : Array Nat) (endsFit : ends.size ≤ n) (pendingFit : pending ≤ n)
    (direct : TableFits graph.successor n m) (reverse : TableFits graph.predecessor n m)
    (mid : MeteredRow α)
    (ran : scanIndexed out.body.numbering out.body.tree.level out.body.tree.parent
      owner v lvl s.queues visited = some mid) :
    RecordBound graph out.body.tree.children out.body.tree.roots out.body.numbering mid.queues ends n m pending (succ v).length := by
  obtain ⟨trace,rowFit⟩ := resident.scan active
  rw [shape] at trace
  have fitted := scan_prefix_fits out.body.numbering out.body.tree.level out.body.tree.parent owner v lvl n
    s.queues visited rest trace mid ran
  exact stable_records_fit graph out.body mid.queues ends n m pending (succ v).length direct reverse
    resident.returned fitted endsFit pendingFit rowFit

theorem temporary_attachment_records (succ : α → List α) (r owner v p : α) (lvl n m pending : Nat)
    (s : IndexedBody α) (out : IndexedEmission α)
    (resident : EmissionFits succ r owner v lvl n s out)
    (monitored : s.queues.monitor v = false) (promoted : s.queues.here.table.seen (owner,v) = true)
    (moves : s.tree.parent v ≠ some owner ∨ s.tree.parent v = some r)
    (previous : s.tree.parent v = some p) (notRoot : p ≠ r)
    (graph : GraphIndex α) (ends : Array Nat) (endsFit : ends.size ≤ n) (pendingFit : pending ≤ n)
    (direct : TableFits graph.successor n m) (reverse : TableFits graph.predecessor n m) :
    RecordBound graph (OwnedChildLists.append s.tree.children r v).1 s.tree.roots s.numbering
      s.queues ends n m pending 0 := by
  have doubled := (resident.move monitored promoted moves).2.2.2.1 p previous notRoot
  exact records_fit graph _ _ _ _ ends n m pending 0 direct reverse doubled
    resident.entry.forward resident.entry.reverse resident.entry.queue endsFit pendingFit (Nat.zero_le _)

end DynamicLexBFS.OrdinaryBFSInsertionPeak
