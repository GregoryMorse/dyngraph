module
public import OrdinaryBFSParentEntry

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. Traverse the original child chain by reading its next
pointer after each emission. The represented row supplies the induction
in the proof. The executing cursor uses indexed heap reads. -/
namespace DynamicLexBFS.OrdinaryBFSLiveChildChain
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSParentBody OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

def heapFor (r : α) (s : State α) (owner : α) : OwnedChildLists.Heap α :=
  if owner = r then s.tree.roots else s.tree.children

def combine (left right : Result α) : Result α :=
  ⟨right.state,left.childVisits + right.childVisits,
    left.adjacencyVisits + right.adjacencyVisits,left.treeUnits + right.treeUnits⟩

structure CursorResult (α : Type) where
  body : Result α
  linkReads : Nat

def walkLinks (succ : α → List α) (r owner : α) (lvl : Nat) :
    Nat → State α → OwnedChildLists.Address α → Option (CursorResult α)
  | 0, s, previous =>
    if (heapFor r s owner).next previous = OwnedChildLists.sentinel owner then
      some ⟨⟨s,0,0,0⟩,1⟩
    else none
  | fuel+1, s, previous =>
    match (heapFor r s owner).next previous with
    | .inl _ => none
    | .inr (p,v) => do
      let first ← emitChild succ r owner v lvl s
      let rest ← walkLinks succ r owner lvl fuel first.state (.inr (p,v))
      return ⟨combine first rest.body,rest.linkReads+1⟩

theorem existing_child_links (succ : α → List α) (r owner v : α) (lvl : Nat)
    (s : State α) (out : Result α) (ordinary : v ∉ bucket s.queues.here owner)
    (run : emitChild succ r owner v lvl s = some out) :
    out.state.tree.roots = s.tree.roots ∧ out.state.tree.children = s.tree.children := by
  let changed := OrdinaryBFSChildEdit.edit r s.tree owner v lvl false (s.queues.monitor v)
  have roots : changed.1.roots = s.tree.roots := by
    cases watched : s.queues.monitor v <;> simp [changed,OrdinaryBFSChildEdit.edit,VirtualLevels.setLevel,watched]
  have children : changed.1.children = s.tree.children := by
    cases watched : s.queues.monitor v <;> simp [changed,OrdinaryBFSChildEdit.edit,VirtualLevels.setLevel,watched]
  let n := place s.numbering v
  have shape : (if s.queues.monitor v = true then
      (scanRow n changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map
        (fun out => (⟨⟨changed.1,n,out.queues⟩,1,out.inspected,changed.2⟩ : Result α))
      else some ⟨⟨changed.1,n,s.queues⟩,1,0,changed.2⟩) = some out := by
    simpa only [emitChild,decide_eq_false ordinary,Bool.false_or] using run
  by_cases watching : s.queues.monitor v = true
  · rw [ite_eq_left watching] at shape
    cases computed : scanRow n changed.1.level changed.1.parent owner v lvl s.queues (succ v) with
    | none => simp [computed] at shape
    | some row =>
      simp only [computed,Option.map_some,Option.some.injEq] at shape
      subst out
      exact ⟨roots,children⟩
  · rw [ite_eq_right watching] at shape
    cases shape
    exact ⟨roots,children⟩

theorem row_path (r : α) (s : State α) (owner : α) (row : List α)
    (real : ChildRow r s.tree owner row) :
    IndexedLinks.Path (heapFor r s owner).next (OwnedChildLists.sentinel owner)
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by
  by_cases root : owner = r
  · simp only [ChildRow,ite_eq_left root] at real
    obtain ⟨rows,rep,_,eq⟩ := real
    simpa only [heapFor,ite_eq_left root,eq] using (rep owner).2.1
  · simp only [ChildRow,ite_eq_right root] at real
    obtain ⟨rows,rep,_,eq⟩ := real
    simpa only [heapFor,ite_eq_right root,eq] using (rep owner).2.1

theorem walk_links (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (previous : OwnedChildLists.Address α) (row : List α)
    (h : Ready r base done s) (active : owner ∈ done) (distinct : (done ++ row).Nodup)
    (present : ∀ v ∈ row, s.tree.present v = true)
    (ordinary : ∀ v ∈ row, v ∉ bucket s.queues.here owner)
    (path : IndexedLinks.Path (heapFor r s owner).next previous
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner)) :
    ∃ out, runChildren succ r owner lvl s row = some out ∧
      walkLinks succ r owner lvl row.length s previous = some ⟨out,row.length+1⟩ := by
  induction row generalizing s done previous with
  | nil =>
    have endLink : (heapFor r s owner).next previous = OwnedChildLists.sentinel owner := path
    exact ⟨⟨s,0,0,0⟩,rfl,by simp [walkLinks,endLink]⟩
  | cons v vs ih =>
    have split : done ++ (v::vs) = (done ++ [v]) ++ vs := by simp
    have consistent : ((done ++ [v]) ++ vs).Nodup := split ▸ distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp consistent).1).2.2 v seen v (by simp) rfl
    obtain ⟨first,emit,emission⟩ := emit_child succ r base done s owner v lvl h active fresh
      (Or.inl (present v (by simp)))
    have frame := existing_child_links succ r owner v lvl s first (ordinary v (by simp)) emit
    have sameHeap : heapFor r first.state owner = heapFor r s owner := by
      simp only [heapFor,frame.1,frame.2]
    rcases path with ⟨link,tail⟩
    have restPath : IndexedLinks.Path (heapFor r first.state owner).next (OwnedChildLists.member owner v)
        (vs.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by simpa only [sameHeap] using tail
    have restPresent (w : α) (mem : w ∈ vs) := emission.preserve w (present w (List.mem_cons_of_mem v mem))
    have restOrdinary (w : α) (mem : w ∈ vs) : w ∉ bucket first.state.queues.here owner := by
      simpa only [bucket,emission.bucketFrame] using ordinary w (List.mem_cons_of_mem v mem)
    obtain ⟨rest,listRun,walkRun⟩ := ih (done ++ [v]) first.state (OwnedChildLists.member owner v)
      emission.ready (List.mem_append_left _ active) consistent restPresent restOrdinary restPath
    refine ⟨combine first rest,?_,?_⟩
    · simp [runChildren,emit,listRun,combine]
    · simp only [OwnedChildLists.member] at walkRun
      simp [walkLinks,link,OwnedChildLists.member,emit,walkRun]

theorem append_run (succ : α → List α) (r owner : α) (lvl : Nat) (s : State α)
    (xs ys : List α) (left right : Result α)
    (first : runChildren succ r owner lvl s xs = some left)
    (rest : runChildren succ r owner lvl left.state ys = some right) :
    runChildren succ r owner lvl s (xs ++ ys) = some (combine left right) := by
  induction xs generalizing s left with
  | nil =>
    have empty : (⟨s,0,0,0⟩ : Result α) = left := Option.some.inj first
    subst left
    simpa [combine] using rest
  | cons v vs ih =>
    cases head : emitChild succ r owner v lvl s with
    | none => simp [runChildren,head] at first
    | some emitted =>
      cases tail : runChildren succ r owner lvl emitted.state vs with
      | none => simp [runChildren,head,tail] at first
      | some next =>
        have body : combine emitted next = left := by simpa [runChildren,head,tail,combine] using first
        subst left
        have rest' : runChildren succ r owner lvl next.state ys = some right := rest
        have after := ih emitted.state next tail rest'
        simp [runChildren,head,after,combine,Nat.add_assoc]

end DynamicLexBFS.OrdinaryBFSLiveChildChain
