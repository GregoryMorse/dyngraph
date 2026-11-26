module
public import OrdinaryBFSCandidateStorage
public import OrdinaryBFSMeteredPrescan
public import OrdinaryBFSDeletionReverseLog

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Carry the candidate support from the
empty table through the actual metered deletion prescan. Its exact
candidate arc set bounds both the membership and row link storage. -/
namespace DynamicLexBFS.OrdinaryBFSPrescanStorage
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSCandidateStorage
open OrdinaryBFSAdjacencyStorage OrdinaryBFSChildFamilyStorage OrdinaryBFSOwnedLinkFrame
open OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionScan
open OrdinaryBFSIndexedPrescan OrdinaryBFSMeteredPrescan OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSDeletionReverseLog OrdinaryBFSDeletionVisitOrder
variable {α : Type} [DecidableEq α]

theorem visit_supported (old : State α) (top : α) (pred : α → List α) (s : Buffer α) (pair : α × α)
    (rows : α → List α) (rep : Represents s.table rows) (before : MemberSupport s.table.links rows) :
    MemberSupport (visitIndexed old old.order.length top pred s pair).1.table.links
      (visit old top pred (project s rows) pair).candidates := by
  let scanned := OrdinaryBFSIndexedIncoming.incoming old old.order.length top pair.2 s (pred pair.2)
  let ready := visitIncoming old top pair.2 (project s rows) (pred pair.2)
  have sparse := incoming_supported old top pair.2 s (pred pair.2) rows rep before
  change MemberSupport scanned.1.table.links ready.candidates at sparse
  obtain ⟨_,fields,_,_⟩ := incoming_refines old old.order.length top pair.2 s (pred pair.2) rows rep rfl
  change project scanned.1 ready.candidates = ready at fields
  have logical : visit old top pred (project s rows) pair =
      if !ready.monitor pair.1 && !ready.monitor pair.2 then
        {ready with unreachable := mark ready.unreachable pair.2, reverseLog := pair.2 :: ready.reverseLog}
      else ready := rfl
  rw [logical,←fields]
  by_cases logged : (!scanned.1.monitor pair.1 && !scanned.1.monitor pair.2) = true
  · dsimp only [scanned] at logged
    simpa [visitIndexed,scanned,project,logged] using sparse
  · dsimp only [scanned] at logged
    simpa [visitIndexed,scanned,project,logged] using sparse

theorem run_supported (old : State α) (top : α) (pred : α → List α) (s : Buffer α)
    (pairs : List (α × α)) (rows : α → List α) (rep : Represents s.table rows)
    (before : MemberSupport s.table.links rows) :
    MemberSupport (runIndexed old old.order.length top pred s pairs).1.table.links
      (run old top pred (project s rows) pairs).candidates := by
  induction pairs generalizing s rows with
  | nil => exact before
  | cons p rest ih =>
    let first := visitIndexed old old.order.length top pred s p
    let logical := visit old top pred (project s rows) p
    obtain ⟨exactRows,exactFields,_,_⟩ := visit_refines old old.order.length top pred s p rows rep rfl
    have sparse := visit_supported old top pred s p rows rep before
    have kept := ih first.1 logical.candidates exactRows sparse
    simp only [runIndexed,run]
    rw [←exactFields]
    exact kept

theorem metered_table_bound (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (cut : old.parent y = some x)
    (succ pred : α → List α)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update false E x y p v = true)
    (predecessors : ∀ v p, p ∈ pred v ↔ Dynamic.update false E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    ∃ (out : MeteredScan α) (rows : α → List α) (keys : List (OwnedChildLists.Address α)),
      linkedMetered old r tree sizes old.order.length x y pred = some out ∧
      Represents out.data.1.table rows ∧ DefaultOutside out.data.1.table.links keys ∧
      (∀ p v, (p,v) ∉ outgoing vertices rows → out.data.1.table.seen (p,v) = false) ∧
      (outgoing vertices rows).length ≤ (outgoing vertices succ).length ∧
      keys.length ≤ vertices.length+(outgoing vertices succ).length ∧
      out.visits ≤ vertices.length ∧ out.data.1.reverseLog.length ≤ vertices.length := by
  obtain ⟨pairs,index,traced,walked,_,indexed,plain,rep,projected,_,_⟩ :=
    tree_prescan_touches E r x y old valid tree linked sizes counts cut pred
  obtain ⟨out,actual,same,visits,_⟩ := linked_meter_of_walk old r tree linked sizes counts x y pred pairs walked
  have countsMatch : index = out.data := Option.some.inj (indexed.symm.trans same)
  obtain ⟨logical,plainRun,entries,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts cut pred predecessors
  have logicalMatch : logical = traced := Option.some.inj (plainRun.symm.trans plain)
  subst logical
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  let replay := runIndexed old old.order.length y pred seed pairs
  have replayed : linkedIndexed old r tree sizes old.order.length x y pred = some replay := by
    rw [linkedIndexed,run_layers_trace]
    change (linkedWalk r tree sizes x y old.order.length).map _ = _
    rw [walked]
    rfl
  have indexReplay : replay = index := Option.some.inj (replayed.symm.trans indexed)
  have specReplay : run old y pred OrdinaryBFSDeletionScan.empty pairs = traced := by
    have repl := plain
    rw [linked_scan_trace,walked] at repl
    exact Option.some.inj repl
  have supported := run_supported old y pred seed pairs (fun _ => [])
    OrdinaryBFSIndexedCandidateRows.empty_represents empty_support
  change MemberSupport replay.1.table.links (run old y pred OrdinaryBFSDeletionScan.empty pairs).candidates at supported
  rw [indexReplay,specReplay,countsMatch] at supported
  have represented : Represents out.data.1.table traced.candidates := countsMatch ▸ rep
  have graph (p v : α) (found : v ∈ traced.candidates p) : Dynamic.update false E x y p v = true :=
    (predecessors v p).mp ((entries p v).mp found).2.1
  obtain ⟨keys,links,membership,candidates,capacity⟩ := table_bound out.data.1.table traced.candidates
    represented supported _ graph succ successors vertices allVertices distinct
  have visitNodes := linked_visits_unique E r old valid tree linked sizes counts x y pairs walked
  have visitBound := visitNodes.length_le_of_subset (fun v _ => allVertices v)
  rw [List.length_map,←visits] at visitBound
  have exactLog : out.data.1.reverseLog = traced.reverseLog := by
    rw [←countsMatch]
    exact congrArg Scan.reverseLog projected
  have logUnique := (linked_reverse_log E r x y old valid tree linked sizes counts pred cut traced plain).1
  have logBound := logUnique.length_le_of_subset (fun v _ => allVertices v)
  rw [←exactLog] at logBound
  exact ⟨out,traced.candidates,keys,actual,represented,links,membership,candidates,capacity,visitBound,logBound⟩

end DynamicLexBFS.OrdinaryBFSPrescanStorage
