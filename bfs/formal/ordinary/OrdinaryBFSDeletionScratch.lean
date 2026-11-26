module
public import OrdinaryBFSFrontierCapacity
public import OrdinaryBFSGraphStep
public import OrdinaryBFSCertificateCounts
public import OrdinaryBFSPendingBuffer
public import OrdinaryBFSMeteredOwner

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Account for the candidates and reverse
log that coexist with the graph and certificate after the deletion prescan.
Count the two row buffers and written list of the actual owner dispatch. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionScratch
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyEdit OrdinaryBFSAdjacencyStorage
open OrdinaryBFSPrescanStorage OrdinaryBFSCertificateCounts OrdinaryBFSMixedStep OrdinaryBFSFrontierCapacity
open OrdinaryBFSChildFamilyStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionScan OrdinaryBFSMeteredOwner OrdinaryBFSMeteredPrescan
open OrdinaryBFSIndexedDispatch OrdinaryBFSRowCounts OrdinaryBFSPendingBuffer
variable {α : Type} [DecidableEq α]

theorem owner_buffers (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (table : Index α) (model : Represents table scan.candidates) (valid : TreeReady r s)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (out : (Result α × RowWork) × Nat)
    (executed : meter r owner level scan.monitor table s = some out) :
    ∃ childRow queuedRow,
      OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner (s.sizes owner)
        (OwnedChildLists.sentinel owner) = some (childRow,childRow.length+1) ∧
      read table owner = some (queuedRow,queuedRow.length+2) ∧
      childRow.length+queuedRow.length ≤ 2*vertices.length ∧
      childRow.length+queuedRow.length+out.1.1.written.length ≤ 4*vertices.length := by
  obtain ⟨childRow,physical,size⟩ := valid.counts owner
  let queuedRow := scan.candidates owner
  have linked := read_row r s.tree owner s.sizes childRow physical size
  have meteredRead := read_links_refines (childHeap r s.tree owner) owner (s.sizes owner) (OwnedChildLists.sentinel owner)
  change _ = (readRow r s.tree s.sizes owner).map _ at meteredRead
  rw [linked,size] at meteredRead
  have childRead : OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner
      (s.sizes owner) (OwnedChildLists.sentinel owner) = some (childRow,childRow.length+1) := by
    simpa only [size,Option.map_some] using meteredRead
  have queuedRead : read table owner = some (queuedRow,queuedRow.length+2) :=
    read_correct_cost table scan.candidates owner model
  have childCap := (row_spec r s.tree valid.model owner childRow physical).1.length_le_of_subset
    (fun v _ => allVertices v)
  have queuedCap := (indexed_rows_distinct table scan.candidates model owner).length_le_of_subset
    (fun v _ => allVertices v)
  change queuedRow.length ≤ vertices.length at queuedCap
  have readCounts : out.1.2.childVisits = childRow.length ∧ out.1.2.candidateVisits = queuedRow.length := by
    simp only [meter,childRead,queuedRead] at executed
    have same := Option.some.inj executed
    rw [←same]
    simp
  have written := ((owner_meter_refines r owner level scan table s model).2 out executed).2
  rw [readCounts.1,readCounts.2] at written
  exact ⟨childRow,queuedRow,childRead,queuedRead,by omega,by omega⟩

theorem prepared_prescan_bound (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree) (cut : c.view.parent y = some x)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (OrdinaryBFSGraphEdit.edit false graph x y).1
    let successors := rowsOf edited.successor
    let predecessors := rowsOf edited.predecessor
    let n := vertices.length
    let m := (outgoing vertices successors).length
    ∃ (scan : MeteredScan α) (candidates : α → List α)
      (children roots scratch : List (OwnedChildLists.Address α)),
      linkedMetered c.view r c.tree c.sizes c.view.order.length x y predecessors = some scan ∧
      Represents scan.data.1.table candidates ∧
      DefaultOutside c.tree.children children ∧ DefaultOutside c.tree.roots roots ∧
      DefaultOutside scan.data.1.table.links scratch ∧
      (∀ p v, (p,v) ∉ outgoing vertices candidates → scan.data.1.table.seen (p,v) = false) ∧
      scan.visits ≤ n ∧
      BoundedFrontiers r c.tree c.sizes n c.view.order.length [(x,y)] ∧
      children.length+roots.length+c.view.order.length+c.ends.size+
        (outgoing vertices successors).length+(incoming vertices predecessors).length+
        scratch.length+(outgoing vertices candidates).length+scan.data.1.reverseLog.length ≤ 8*n+4*m := by
  let edited := (OrdinaryBFSGraphEdit.edit false graph x y).1
  have model := (edit_correct false E graph succ pred stored x y).1
  obtain ⟨forward,reverse⟩ := rows_exact (Dynamic.update false E x y) edited _ _ model
  dsimp only
  rw [show rowsOf (OrdinaryBFSGraphEdit.edit false graph x y).1.successor = editRows false succ x y from forward,
    show rowsOf (OrdinaryBFSGraphEdit.edit false graph x y).1.predecessor = editRows false pred y x from reverse]
  let S := editRows false succ x y
  let P := editRows false pred y x
  have distinctOut := OwnedChildMove.row_nodup _ S model.forward.rows_linked
  have distinctIn := OwnedChildMove.row_nodup _ P model.reverse.rows_linked
  have graphCount := (adjacency_entries _ vertices S P all distinct model.successor model.predecessor
    distinctOut distinctIn).2.2.2
  obtain ⟨scan,candidates,keys,actual,represented,support,membership,counted,capacity,visits,log⟩ :=
    metered_table_bound E r x y c.view valid.view c.tree valid.linked c.sizes valid.cached cut S P
      model.successor (fun v p => model.predecessor p v) vertices all distinct
  obtain ⟨children,roots,childKeys,rootKeys,certificate⟩ :=
    certificate_link_and_array_bound E r c valid vertices all sparse
  have frontiers := deletion_frontier_capacity E r x y c.view valid.view c.tree valid.linked c.sizes
    valid.cached vertices all P scan actual
  refine ⟨scan,candidates,children,roots,keys,actual,represented,childKeys,rootKeys,support,membership,visits,frontiers,?_⟩
  change children.length+roots.length+c.view.order.length+c.ends.size+
    (outgoing vertices S).length+(incoming vertices P).length+
    keys.length+(outgoing vertices candidates).length+scan.data.1.reverseLog.length ≤
      8*vertices.length+4*(outgoing vertices S).length
  omega

end DynamicLexBFS.OrdinaryBFSDeletionScratch
