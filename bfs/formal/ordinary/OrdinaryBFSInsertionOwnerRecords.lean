module
public import OrdinaryBFSInsertionPeak

@[expose] public section

set_option autoImplicit false

/-! BFS:14. A resident graph and boundary bound lets each exact owner
trace certify a simultaneous numerical peak throughout its child lists,
materialized successor rows, and ordered tree-edit substeps. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionOwnerRecords
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage OrdinaryBFSGraphEdit
open OrdinaryBFSInsertionPeak OrdinaryBFSInsertionEmissionSpace OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSInsertionChildSpace OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionScan OrdinaryBFSIndexedInsertionRuns
open OrdinaryBFSIndexedInsertionParent (indexedFast parentIndexed)
variable {α : Type} [DecidableEq α]

structure Resident (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) : Prop where
  forward : TableFits graph.successor n m
  backward : TableFits graph.predecessor n m
  boundary : ends.size ≤ n

def AtBody (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat) (s : IndexedBody α) : Prop :=
  RecordBound graph s.tree.children s.tree.roots s.numbering s.queues ends n m pending 0

omit [DecidableEq α] in
theorem body_records (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat)
    (resident : Resident graph ends n m) (within : pending ≤ n) (s : IndexedBody α) (fit : BodyFits n s) :
    AtBody graph ends n m pending s :=
  stable_records_fit graph s s.queues ends n m pending 0 resident.forward resident.backward
    fit fit.queue resident.boundary within (Nat.zero_le _)

def AtTree (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat) (s : IndexedBody α)
    (children roots : OwnedChildLists.Heap α) : Prop :=
  RecordBound graph children roots s.numbering s.queues ends n m pending 0

structure EmissionRecords (succ : α → List α) (r owner v : α) (lvl : Nat)
    (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat) (s : IndexedBody α) (out : IndexedEmission α) : Prop where
  before : AtBody graph ends n m pending s
  after : AtBody graph ends n m pending out.body
  scan : (s.queues.here.table.seen (owner,v) || s.queues.monitor v) = true →
    ∀ visited rest : List α, succ v = visited ++ rest → ∀ mid : MeteredRow α,
      scanIndexed out.body.numbering out.body.tree.level out.body.tree.parent owner v lvl s.queues visited = some mid →
      RecordBound graph out.body.tree.children out.body.tree.roots out.body.numbering mid.queues ends n m pending (succ v).length
  move : s.queues.monitor v = false → s.queues.here.table.seen (owner,v) = true →
    (s.tree.parent v ≠ some owner ∨ s.tree.parent v = some r) →
    let prepared := (VirtualPrepare.prepare r s.tree v).1
    let attached := (VirtualEdges.addEdge r prepared owner v).1
    let final := (VirtualReparent.reparent r s.tree owner v).1
    AtTree graph ends n m pending s prepared.children prepared.roots ∧
    AtTree graph ends n m pending s attached.children attached.roots ∧
    AtTree graph ends n m pending s final.children final.roots ∧
    (∀ p, s.tree.parent v = some p → p ≠ r →
      AtTree graph ends n m pending s (OwnedChildLists.append s.tree.children r v).1 s.tree.roots) ∧
    (owner ≠ r → AtTree graph ends n m pending s (OwnedChildRelease.remove prepared.children r v).1 prepared.roots)

theorem emission_records (succ : α → List α) (r owner v : α) (lvl : Nat)
    (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat) (resident : Resident graph ends n m)
    (within : pending ≤ n) (s : IndexedBody α) (out : IndexedEmission α)
    (fit : EmissionFits succ r owner v lvl n s out) : EmissionRecords succ r owner v lvl graph ends n m pending s out := by
  refine ⟨body_records graph ends n m pending resident within s fit.entry,
    body_records graph ends n m pending resident within out.body fit.returned,?_,?_⟩
  · intro active visited rest row mid ran
    exact scan_records_fit succ r owner v lvl n m pending s out visited rest row active fit graph ends resident.boundary
      within resident.forward resident.backward mid ran
  · intro quiet offered relocate
    have small (child roots : OwnedChildLists.Heap α) (links : Fits child roots (4*n)) :
        AtTree graph ends n m pending s child roots := by
      obtain ⟨c,b,dc,db,bound⟩ := links
      exact records_fit graph child roots s.numbering s.queues ends n m pending 0 resident.forward resident.backward
        ⟨c,b,dc,db,by omega⟩ fit.entry.forward fit.entry.reverse fit.entry.queue resident.boundary within (Nat.zero_le _)
    obtain ⟨prepare,attach,finish,_,beforeAttach⟩ := fit.move quiet offered relocate
    exact ⟨small _ _ prepare,small _ _ attach,small _ _ finish,fun p prior away =>
      temporary_attachment_records succ r owner v p lvl n m pending s out fit quiet offered relocate prior away
        graph ends resident.boundary within resident.forward resident.backward,
      fun nonroot => small _ _ (beforeAttach nonroot)⟩

inductive ChildRecords (succ : α → List α) (r owner : α) (lvl : Nat)
    (graph : GraphIndex α) (ends : Array Nat) (n m pending : Nat) : IndexedBody α → List α → IndexedBody α → Prop where
  | stop {s} (fit : AtBody graph ends n m pending s) : ChildRecords succ r owner lvl graph ends n m pending s [] s
  | visit {s v rest first last}
      (emits : emitIndexed succ r owner v lvl s = some first)
      (fit : EmissionRecords succ r owner v lvl graph ends n m pending s first)
      (tail : ChildRecords succ r owner lvl graph ends n m pending first.body rest last) :
      ChildRecords succ r owner lvl graph ends n m pending s (v::rest) last

theorem child_records (succ : α → List α) (r owner : α) (lvl : Nat) (graph : GraphIndex α) (ends : Array Nat)
    (n m pending : Nat) (resident : Resident graph ends n m) (within : pending ≤ n) (ordinary : Bool)
    (s : IndexedBody α) (row : List α) (out : IndexedBody α)
    (trace : ChildStates succ r owner lvl n ordinary s row out) :
    ChildRecords succ r owner lvl graph ends n m pending s row out := by
  induction trace with
  | stop fit => exact .stop (body_records graph ends n m pending resident within _ fit)
  | visit ran fit _ _ ih => exact .visit ran (emission_records succ r owner _ lvl graph ends n m pending resident within _ _ fit) ih

def OwnerRecords (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) (s : IndexedBody α) (sizes : α → Nat) (out : Run α) : Prop :=
  AtBody graph ends n m 0 s ∧ AtBody graph ends n m 0 out.body ∧
    (indexedFast r s owner (sizes owner) ∨ ∃ ordinary pending first last,
      OrdinaryBFSIndexedCandidateRows.read s.queues.here.table owner = some (pending,pending.length+2) ∧
      walkIndexed succ r owner lvl sizes (sizes owner) s (OwnedChildLists.sentinel owner) = some first ∧
      ChildRecords succ r owner lvl graph ends n m 0 s ordinary first.body ∧
      pendingIndexed succ r owner lvl track first.body sizes pending = some last ∧
      ChildRecords succ r owner lvl graph ends n m pending.length first.body pending last.body ∧ last.body = out.body)

theorem owner_records (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) (resident : Resident graph ends n m)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α) (fit : OwnerFits succ r owner lvl n track s sizes out) :
    OwnerRecords succ r owner lvl track graph ends n m s sizes out := by
  refine ⟨body_records graph ends n m 0 resident (Nat.zero_le _) s fit.1,
    body_records graph ends n m 0 resident (Nat.zero_le _) out.body fit.2.1,?_⟩
  rcases fit.2.2 with fast | ⟨ordinary,pending,first,last,_,_,walk,children,reading,bound,finish,queued,equal⟩
  · exact .inl fast
  · exact .inr ⟨ordinary,pending,first,last,reading,walk,
      child_records succ r owner lvl graph ends n m 0 resident (Nat.zero_le _) true _ _ _ children,
      finish,child_records succ r owner lvl graph ends n m pending.length resident bound false _ _ _ queued,equal⟩

inductive RangeRecords (succ : α → List α) (r : α) (lvl : Nat) (track : Bool)
    (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) : Nat → Nat → IndexedBody α → (α → Nat) → IndexedBody α → Prop where
  | stop {i s sizes} (fit : AtBody graph ends n m 0 s) : RangeRecords succ r lvl track graph ends n m 0 i s sizes s
  | visit {fuel i s sizes owner run out}
      (read : s.numbering.read (i+1) = some owner)
      (ran : parentIndexed succ r owner (lvl+1) track s sizes (sizes owner) = some run)
      (fit : OwnerRecords succ r owner (lvl+1) track graph ends n m s sizes run)
      (tail : RangeRecords succ r lvl track graph ends n m fuel (i+1) run.body run.sizes out) :
      RangeRecords succ r lvl track graph ends n m (fuel+1) i s sizes out

theorem range_records (succ : α → List α) (r : α) (lvl : Nat) (track : Bool)
    (graph : GraphIndex α) (ends : Array Nat) (n m fuel i : Nat) (resident : Resident graph ends n m)
    (s : IndexedBody α) (sizes : α → Nat) (out : IndexedBody α)
    (trace : RangeStates succ r lvl n track fuel i s sizes out) :
    RangeRecords succ r lvl track graph ends n m fuel i s sizes out := by
  induction trace with
  | stop fit => exact .stop (body_records graph ends n m 0 resident (Nat.zero_le _) _ fit)
  | visit read ran fit _ ih => exact .visit read ran (owner_records succ r _ (lvl+1) track graph ends n m resident _ _ _ fit) ih

theorem range_body_records (succ : α → List α) (r : α) (lvl : Nat) (track : Bool)
    (graph : GraphIndex α) (ends : Array Nat) (n m fuel i : Nat) (s : IndexedBody α) (sizes : α → Nat)
    (out : IndexedBody α) (trace : RangeRecords succ r lvl track graph ends n m fuel i s sizes out) :
    AtBody graph ends n m 0 s ∧ AtBody graph ends n m 0 out := by
  induction trace with
  | stop fit => exact ⟨fit,fit⟩
  | visit _ _ fit _ ih => exact ⟨fit.1,ih.2⟩

theorem range_last_fits (succ : α → List α) (r : α) (lvl n : Nat) (track : Bool)
    (fuel i : Nat) (s : IndexedBody α) (sizes : α → Nat) (out : IndexedBody α)
    (trace : RangeStates succ r lvl n track fuel i s sizes out) : BodyFits n out := by
  induction trace with
  | stop fit => exact fit
  | visit _ _ _ _ ih => exact ih

end DynamicLexBFS.OrdinaryBFSInsertionOwnerRecords
