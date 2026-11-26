module
public import OrdinaryBFSPaperHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:08, BFS:14 and S07.space_queries. The counted initializer,
stored certificate and candidate index use the actual publication history.
The index is bounded by surviving arcs, with one membership record per key. -/
namespace DynamicLexBFS.OrdinaryBFSPaperSpace
open OrdinaryBFSPaperHistory OrdinaryBFSGraphHistory OrdinaryBFSGraphEdit OrdinaryBFSGraphStep
open OrdinaryBFSAdjacencyStorage OrdinaryBFSIndexedCandidateRows OrdinaryBFSMixedStepRecords
open OrdinaryBFSPersistentRecords OrdinaryBFSHistoryRecords OrdinaryBFSInitializationCost
open OrdinaryBFSInitializationLifetime OrdinaryBFSIndexedInitializationSpace OrdinaryBFSFifoRecords
open OrdinaryBFSDeletionCost OrdinaryBFSDeletionLifetimeRecords OrdinaryBFSPrescanPhaseSpace
open OrdinaryBFSMeteredPrescan OrdinaryBFSNumberingSweep OrdinaryBFSHistoryQueries
open OrdinaryBFSInsertionLayerRecords OrdinaryBFSInsertionPeak OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSIndexedLevelExit OrdinaryBFSDeletionJointRecords OrdinaryBFSDeletionRepairSpace
open OrdinaryBFSInsertionQueueSpace OrdinaryBFSVirtualTreeStorage OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSPublishedLocality OrdinaryBFSPathQuery OrdinaryBFSChildFamilyStorage Completion
variable {α : Type} [DecidableEq α]

def CandidateEntries (table : Index α) (m : Nat) : Prop :=
  ∃ keys : List (α × α), keys.length ≤ m ∧ ∀ a b, table.seen (a,b) = true → (a,b) ∈ keys

omit [DecidableEq α] in
theorem candidate_entries (table : Index α) (n m : Nat) (fit : TableFits table n m) : CandidateEntries table m := by
  obtain ⟨_,keys,_,outside,_,bound⟩ := fit
  refine ⟨keys,bound,?_⟩
  intro a b seen
  classical
  by_cases present : (a,b) ∈ keys
  · exact present
  · rw [outside a b present] at seen
    cases seen

theorem metered_candidate_entries (E : α → α → Bool) (r x y : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (s t : Snapshot α) (old : Maintains E r s)
    (counts : Work) (units : Nat) (step : StepRecords r vertices E s t false x y counts units)
    (cut : s.cert.view.parent y = some x) :
    let n := vertices.length
    let m := arcsAt vertices t
    let k := fromState s.cert.view 1
    let pred := rowsOf t.graph.predecessor
    ∃ out scan sweep entry seed,
      deleteMetered s.cert.view r s.cert.tree s.cert.sizes s.cert.ends k x y pred = some out ∧
      OrdinaryBFSDeletionPublication.Published r s.cert t.cert out.value ∧
      prepareMetered s.cert.view r s.cert.tree s.cert.sizes s.cert.ends k x y pred = some (.repair scan sweep entry) ∧
      PrescanPhases s.cert.view r s.cert.tree s.cert.sizes y pred n m s.cert.view.order.length seed [(x,y)] ∧
      CandidateEntries scan.data.1.table m := by
  have exact := step.phases
  obtain ⟨out,ran,published,_,_,caseProof⟩ := exact
  have repaired : TreeDeletionPhases r x y s vertices out := by
    rcases caseProof with ⟨other,_⟩ | ⟨_,active⟩
    · exact False.elim (other cut)
    · exact active
  obtain ⟨scan,sweep,entry,_,_,_,prepared,_,_,_,_,_,_,resident,_⟩ := repaired
  obtain ⟨seed,_,phases⟩ := graph_prescan_phases E r x y s.cert old.valid cut s.graph _ _ old.graph vertices all unique
  have slots := candidate_entries scan.data.1.table _ _ resident.candidates
  simp only [arcsAt,step.graph]
  exact ⟨out,scan,sweep,entry,seed,ran,published,prepared,phases,slots⟩

theorem initialized_storage_and_history (E : α → α → Bool) (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (unique : vertices.Nodup) (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true)
    (distinct : ∀ u, (succ u).Nodup) (ops : List (ArcEdit α)) :
    let n := vertices.length
    let arcs := outgoing vertices succ
    ∃ start final initTime time volume linked linkUnits,
      start.graph = (buildInto arcs indexedEmpty).1 ∧ BuildSpace n arcs.length indexedEmpty arcs ∧
      FifoRecordTrace vertices succ n 0 (OrdinaryBFSQueue.seed r) ∧
      initializeMetered succ r vertices = some (start.cert,initTime) ∧
      linkMetered r start.cert.view start.cert.view.order.tail (OrdinaryBFSLinkedInit.seed r) = some (linked,linkUnits) ∧
      LinkStages r start.cert.view n start.cert.view.order.tail (OrdinaryBFSLinkedInit.seed r) linked ∧ linked.tree = start.cert.tree ∧
      Maintains E r start ∧ CutRecords vertices start ∧ PaperHistory r vertices E start ops final time volume ∧
      Maintains (graphAfterEdits E ops) r final ∧ CutRecords vertices final ∧
      (buildInto arcs indexedEmpty).2+initTime+time ≤ 120*(1+n+arcs.length)+4116*volume := by
  obtain ⟨start,final,i,t,v,linked,linkUnits,graph,build,fifo,_,meter,linkRan,linkTrace,tree,holds,atStart,trace,_,last,fit,spent⟩ :=
    initialized_history_records E r vertices all unique succ rows distinct ops
  have added := (build_from_rows E vertices all succ rows).2
  exact ⟨start,final,i,t,v,linked,linkUnits,graph,build,fifo,meter,linkRan,linkTrace,tree,holds,atStart,
    framed_execution r vertices all E start final ops t v holds trace,last,fit,by omega⟩

omit [DecidableEq α] in
theorem insertion_boundary_overlap (graph : GraphIndex α) (ends : Array Nat) (newNode : Bool) (depth n m : Nat)
    (out : Layer α) (bounded : BoundaryRecords graph ends newNode depth n m out) :
    let s := out.run.body
    let updated := (writeIndexed ends newNode (depth+1) (s.numbering.next-1)).1
    ∃ (forward backward : Keys α) (children roots : List (OwnedChildLists.Address α)),
      Covers graph.successor forward ∧ Covers graph.predecessor backward ∧
      DefaultOutside s.tree.children children ∧ DefaultOutside s.tree.roots roots ∧ QueueFits s.queues n ∧
      forward.size+backward.size+children.length+roots.length+s.numbering.indexSize+s.numbering.readSize+
        ends.size+updated.size+liveJournalSize s.queues+sparseTableSlots s.queues+7*n ≤ 38*n+4*m+1 := by
  obtain ⟨old,_,_,_,both⟩ := bounded
  obtain ⟨forward,backward,children,roots,f,b,c,r,q,count⟩ := old
  exact ⟨forward,backward,children,roots,f,b,c,r,q,by omega⟩

omit [DecidableEq α] in
theorem deletion_boundary_overlap (graph : GraphIndex α) (table : Index α) (n m : Nat)
    (children roots : OwnedChildLists.Heap α) (numbering : Numbering α) (first second : Array Nat)
    (log buffers : Nat) (records : DeletionRecords graph table n m children roots numbering first log buffers)
    (arrays : first.size+second.size ≤ 2*n) :
    ∃ (forward backward pending : Keys α) (child root : List (OwnedChildLists.Address α)),
      Covers graph.successor forward ∧ Covers graph.predecessor backward ∧ Covers table pending ∧
      DefaultOutside children child ∧ DefaultOutside roots root ∧
      forward.size+backward.size+pending.size+child.length+root.length+numbering.indexSize+numbering.readSize+
        first.size+second.size+log+buffers+vertexTableSlots n ≤ 37*n+6*m+1 := by
  obtain ⟨forward,backward,pending,child,root,f,b,p,c,r,count⟩ := records
  exact ⟨forward,backward,pending,child,root,f,b,p,c,r,by omega⟩

theorem output_at_cut (r : α) (vertices : List α) (E : α → α → Bool) (start final : Snapshot α)
    (passed pending : List (ArcEdit α)) (time volume : Nat) (old : Maintains E r start)
    (history : HistoryRecords r vertices E start (passed ++ pending) final time volume) :
    ∃ cut leftTime rightTime leftVolume rightVolume,
      HistoryRecords r vertices E start passed cut leftTime leftVolume ∧
      HistoryRecords r vertices (graphAfterEdits E passed) cut pending final rightTime rightVolume ∧
      CertificateRecords cut vertices.length ∧
      (∀ v, let G := graphAfterEdits E passed
        ((reachQuery cut.cert.tree v).1 = true ↔ Reachable G r v) ∧ (reachQuery cut.cert.tree v).2 = 2 ∧
        (Reachable G r v → ∃ path,
          Route G r v (cut.cert.view.level v) path ∧ path.length = cut.cert.view.level v+1 ∧
          query r cut.cert.tree v = some ⟨some path,6*(cut.cert.view.level v)+10⟩ ∧
          ∀ k, Metric.Walk G r v k → cut.cert.view.level v ≤ k) ∧
        (¬Reachable G r v → query r cut.cert.tree v = some ⟨none,4⟩)) := by
  obtain ⟨cut,lt,lv,rt,rv,left,right,ready,stored⟩ :=
    query_at_recorded_cut r vertices E start final passed pending time volume old history
  refine ⟨cut,lt,rt,lv,rv,left,right,stored.1,?_⟩
  intro v
  obtain ⟨can,cost,reached,missing⟩ := ready v
  refine ⟨can,cost,?_,missing⟩
  intro existsPath
  obtain ⟨path,ran,_,route,shortest⟩ := reached existsPath
  have outputSize := vertices_count _ r v _ path route
  refine ⟨path,route,outputSize,?_,shortest⟩
  rw [ran,outputSize]
  congr 2

end DynamicLexBFS.OrdinaryBFSPaperSpace
