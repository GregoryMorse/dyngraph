module
public import OrdinaryBFSInsertionFootprint

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25 and BFS:37. Recover the owner indices and selected graph
rows from the executed insertion loops. The trace is a proof witness for
the reads already charged by the program. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionReadTrace
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionScan OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSInsertionChildSpace OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSNumberingSweep
open OrdinaryBFSLiveChildChain OrdinaryBFSIndexedInsertionRange
open OrdinaryBFSCountedChildren (countEmission)
variable {α : Type} [DecidableEq α]

theorem indexed_scan_reads (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q : α) (lvl : Nat) (s : Indexed α) (row : List α) (out : MeteredRow α)
    (ran : scanIndexed n depth parent owner q lvl s row = some out) : out.inspected = row.length := by
  induction row generalizing s out with
  | nil =>
    simp only [scanIndexed,Option.some.injEq] at ran
    rw [←ran]
    rfl
  | cons v rest ih =>
    cases offered : offerIndexed s n depth parent owner q v lvl with
    | none => simp [scanIndexed,offered] at ran
    | some first =>
      cases visited : scanIndexed n depth parent owner q lvl first.1 rest with
      | none => simp [scanIndexed,offered,visited] at ran
      | some tail =>
        simp [scanIndexed,offered,visited] at ran
        rw [←ran]
        change tail.inspected+1 = rest.length+1
        rw [ih _ _ visited]

def successorReads (succ : α → List α) (owner v : α) (s : IndexedBody α) : List (α × α) :=
  if s.queues.here.table.seen (owner,v) || s.queues.monitor v then (succ v).map (fun z => (v,z)) else []

theorem emission_reads (succ : α → List α) (r owner v : α) (level : Nat) (s : IndexedBody α)
    (out : IndexedEmission α) (ran : emitIndexed succ r owner v level s = some out) :
    (successorReads succ owner v s).length = out.adjacency := by
  let promote := s.queues.here.table.seen (owner,v)
  let watched := s.queues.monitor v
  let next := (OrdinaryBFSChildEdit.edit r s.tree owner v level promote watched).1
  let numbered := place s.numbering v
  by_cases reads : (promote || watched) = true
  · cases row : scanIndexed numbered next.level next.parent owner v level s.queues (succ v) with
    | none =>
      change (if (promote || watched) = true then (scanIndexed numbered next.level next.parent owner v level s.queues
        (succ v)).map _ else _) = _ at ran
      simp [reads,row] at ran
    | some result =>
      change (if (promote || watched) = true then (scanIndexed numbered next.level next.parent owner v level s.queues
        (succ v)).map _ else _) = _ at ran
      simp only [ite_eq_left reads,row,Option.map_some,Option.some.injEq] at ran
      rw [←ran]
      have count := indexed_scan_reads numbered next.level next.parent owner v level s.queues (succ v) result row
      simpa [successorReads,promote,watched,reads] using count.symm
  · have noScan : ¬ (s.queues.here.table.seen (owner,v) || s.queues.monitor v) = true := reads
    simp [emitIndexed,noScan] at ran
    rw [←ran]
    simp [successorReads,noScan]

inductive ChildReads (succ : α → List α) (r owner : α) (lvl : Nat) :
    IndexedBody α → List α → IndexedBody α → List (α × α) → Prop where
  | nil (s : IndexedBody α) : ChildReads succ r owner lvl s [] s []
  | cons {s v rest first last tail}
      (emits : emitIndexed succ r owner v lvl s = some first)
      (reads : ChildReads succ r owner lvl first.body rest last tail) :
      ChildReads succ r owner lvl s (v::rest) last (successorReads succ owner v s ++ tail)

theorem pending_reads (succ : α → List α) (r owner : α) (lvl n : Nat) (track : Bool)
    (s : IndexedBody α) (row : List α) (out : Run α) (sizes : α → Nat)
    (trace : ChildStates succ r owner lvl n false s row out.body)
    (ran : pendingIndexed succ r owner lvl track s sizes row = some out) :
    ∃ arcs, ChildReads succ r owner lvl s row out.body arcs ∧ arcs.length = out.adjacency := by
  generalize tied : out.body = finish at trace
  induction trace generalizing sizes out with
  | stop =>
    cases Option.some.inj ran
    exact ⟨[],.nil _,rfl⟩
  | @visit s v tail first last emits _ _ later ih =>
    let changed := countEmission track r v s.tree first.body.tree sizes
    obtain ⟨next,rest,body⟩ := pending_of_trace succ r owner lvl n track false first.body tail last later changed.1
    have shape : prepend first next (8+changed.2) = out := by
      simpa [pendingIndexed,emits,changed,rest] using ran
    obtain ⟨more,reads,count⟩ := ih next changed.1 rest body
    refine ⟨successorReads succ owner v s ++ more,?_,?_⟩
    · exact .cons emits reads
    · rw [←shape]
      simp [prepend,count,emission_reads succ r owner v lvl s first emits]

theorem walk_reads (succ : α → List α) (r owner : α) (lvl n : Nat)
    (s : IndexedBody α) (row : List α) (out : Run α) (sizes : α → Nat) (cursor : OwnedChildLists.Address α)
    (path : IndexedLinks.Path (indexedHeap r s owner).next cursor
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner))
    (trace : ChildStates succ r owner lvl n true s row out.body)
    (ran : walkIndexed succ r owner lvl sizes row.length s cursor = some out) :
    ∃ arcs, ChildReads succ r owner lvl s row out.body arcs ∧ arcs.length = out.adjacency := by
  generalize tied : out.body = finish at trace
  induction trace generalizing cursor out with
  | stop =>
    have atEnd : (indexedHeap r _ owner).next cursor = OwnedChildLists.sentinel owner := path
    simp [walkIndexed,atEnd] at ran
    rw [←ran]
    exact ⟨[],.nil _,rfl⟩
  | @visit s v tail first last emits _ stable later ih =>
    obtain ⟨read,rest⟩ := path
    have path' : IndexedLinks.Path (indexedHeap r first.body owner).next (OwnedChildLists.member owner v)
        (tail.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by
      rw [stable rfl]
      exact rest
    obtain ⟨next,visited,body⟩ := walk_of_trace succ r owner lvl n first.body tail last later sizes _ path'
    have shape : prepend first next 8 = out := by
      have followed := visited
      simp only [OwnedChildLists.member] at followed
      simpa [walkIndexed,read,OwnedChildLists.member,emits,followed] using ran
    obtain ⟨more,reads,count⟩ := ih next _ path' visited body
    refine ⟨successorReads succ owner v s ++ more,?_,?_⟩
    · exact .cons emits reads
    · rw [←shape]
      simp [prepend,count,emission_reads succ r owner v lvl s first emits]

def OwnerReads (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α) (arcs : List (α × α)) : Prop :=
  if indexedFast r s owner (sizes owner) then arcs = [] else
    ∃ ordinary pending first last a b,
      IndexedLinks.Path (indexedHeap r s owner).next (OwnedChildLists.sentinel owner)
        (ordinary.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) ∧
      walkIndexed succ r owner lvl sizes (sizes owner) s (OwnedChildLists.sentinel owner) = some first ∧
      OrdinaryBFSIndexedCandidateRows.read s.queues.here.table owner = some (pending,pending.length+2) ∧
      pendingIndexed succ r owner lvl track first.body sizes pending = some last ∧
      ChildReads succ r owner lvl s ordinary first.body a ∧ ChildReads succ r owner lvl first.body pending last.body b ∧
      last.body = out.body ∧ arcs = a ++ b

theorem owner_reads (succ : α → List α) (r owner : α) (lvl n : Nat) (track : Bool)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α) (trace : OwnerFits succ r owner lvl n track s sizes out)
    (ran : parentIndexed succ r owner lvl track s sizes (sizes owner) = some out) :
    ∃ arcs, OwnerReads succ r owner lvl track s sizes out arcs ∧ arcs.length = out.adjacency ∧ out.parents = 1 := by
  by_cases fast : indexedFast r s owner (sizes owner)
  · simp [parentIndexed,fast] at ran
    rw [←ran]
    exact ⟨[],by simp [OwnerReads,fast],rfl,rfl⟩
  · rcases trace.2.2 with idle | ⟨ordinary,pending,first,last,size,links,steps,firstTrace,queued,_,visits,tailTrace,done⟩
    · exact False.elim (fast idle)
    · obtain ⟨a,front,firstCount⟩ := walk_reads succ r owner lvl n s ordinary first sizes _ links firstTrace
        (by rw [size]; exact steps)
      obtain ⟨b,tail,lastCount⟩ := pending_reads succ r owner lvl n track first.body pending last sizes tailTrace visits
      refine ⟨a ++ b,?_,?_⟩
      · rw [OwnerReads,ite_eq_right fast]
        exact ⟨ordinary,pending,first,last,a,b,links,steps,queued,visits,front,tail,done,rfl⟩
      · simp [parentIndexed,fast,steps,queued,visits] at ran
        rw [←ran]
        simp [joinRuns,firstCount,lastCount]

inductive RangeReads (succ : α → List α) (r : α) (lvl : Nat) (track : Bool) :
    Nat → IndexedBody α → (α → Nat) → IndexedBody α → List α → List (α × α) → Prop where
  | nil (i : Nat) (s : IndexedBody α) (sizes : α → Nat) : RangeReads succ r lvl track i s sizes s [] []
  | cons {i s sizes owner run out rest arcs later}
      (read : s.numbering.read (i+1) = some owner)
      (ran : parentIndexed succ r owner (lvl+1) track s sizes (sizes owner) = some run)
      (localReads : OwnerReads succ r owner (lvl+1) track s sizes run arcs)
      (tail : RangeReads succ r lvl track (i+1) run.body run.sizes out rest later) :
      RangeReads succ r lvl track i s sizes out (owner::rest) (arcs ++ later)

theorem range_reads (succ : α → List α) (r : α) (lvl n : Nat) (track : Bool)
    (fuel i : Nat) (s : IndexedBody α) (sizes : α → Nat) (out : Run α)
    (trace : RangeStates succ r lvl n track fuel i s sizes out.body)
    (executed : rangeIndexed succ r lvl track fuel i s sizes = some out) :
    ∃ owners arcs, RangeReads succ r lvl track i s sizes out.body owners arcs ∧
      owners.length = out.parents ∧ arcs.length = out.adjacency ∧ out.parents = fuel := by
  generalize tied : out.body = finish at trace
  induction trace generalizing out with
  | stop _ =>
    cases Option.some.inj executed
    exact ⟨[],[],.nil _ _ _,rfl,rfl,rfl⟩
  | @visit fuel i s sizes owner run final read ran own later ih =>
    cases restRan : rangeIndexed succ r lvl track fuel (i+1) run.body run.sizes with
    | none => simp [rangeIndexed,read,ran,restRan] at executed
    | some rest =>
      have shape : joinRuns run rest 8 = out := by simpa [rangeIndexed,read,ran,restRan] using executed
      have body : rest.body = final := (congrArg Run.body shape).trans tied
      obtain ⟨owners,arcs,tail,ownerCount,arcCount,width⟩ := ih rest restRan body
      obtain ⟨localReads,this,arcNow,ownerNow⟩ := owner_reads succ r _ (lvl+1) n track _ _ _ own ran
      rw [←shape]
      exact ⟨_,_,.cons read ran this tail,by simp [joinRuns,ownerCount,ownerNow,Nat.add_comm],
        by simp [joinRuns,arcCount,arcNow],by simp [joinRuns,ownerNow,width,Nat.add_comm]⟩

end DynamicLexBFS.OrdinaryBFSInsertionReadTrace
