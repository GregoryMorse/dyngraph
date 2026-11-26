module
public import OrdinaryBFSCountedChildren

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25. Read the current stored size at dispatch. The fast
branch and the linked-row traversal keep all counts. Count changes
from the pending traversal are passed to the next owner. -/
namespace DynamicLexBFS.OrdinaryBFSCountedParent
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSParentEntry OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSRowCounts
open OrdinaryBFSCountedChildren
variable {α : Type} [DecidableEq α]

structure CountedCursor (α : Type) where
  cursor : CursorResult α
  sizes : α → Nat
  countUnits : Nat

def runCountedParent (succ : α → List α) (r owner : α) (lvl : Nat) (s : State α)
    (sizes : α → Nat) : Option (CountedCursor α) :=
  let count := sizes owner
  let entryReads := guardReads s owner count
  if liveFast r s owner count then
    some ⟨⟨⟨{s with numbering := advance s.numbering count},0,0,0⟩,entryReads⟩,sizes,1⟩
  else do
    let chain ← walkLinks succ r owner lvl count s (OwnedChildLists.sentinel owner)
    let pending ← runCountedChildren succ r owner lvl true chain.body.state sizes (bucket s.queues.here owner)
    return ⟨⟨combine chain.body pending.body,entryReads + chain.linkReads⟩,pending.sizes,1 + pending.countUnits⟩

theorem quiet_lift (succ : α → List α) (r owner : α) (lvl : Nat) (s : State α) (sizes : α → Nat)
    (out : CursorResult α) (empty : s.queues.here owner = none)
    (run : runLiveParent succ r owner lvl s (sizes owner) = some out) :
    runCountedParent succ r owner lvl s sizes = some ⟨out,sizes,1⟩ := by
  have noItems : bucket s.queues.here owner = [] := by simp [bucket,empty]
  by_cases quick : liveFast r s owner (sizes owner)
  · simp only [runLiveParent,ite_eq_left quick,Option.some.injEq] at run
    subst out
    simp only [runCountedParent,ite_eq_left quick]
  · cases chain : walkLinks succ r owner lvl (sizes owner) s (OwnedChildLists.sentinel owner) with
    | none => simp [runLiveParent,quick,chain] at run
    | some row =>
      simp [runLiveParent,quick,chain,noItems,runChildren] at run
      subst out
      simp [runCountedParent,quick,chain,noItems,runCountedChildren]

theorem counted_parent (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (row : List α) (sizes : α → Nat)
    (ready : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (oldCounts : Correct r s.tree sizes) (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (aligned : fast s owner row → Aligned s.numbering row) :
    ∃ out, runCountedParent succ r owner lvl s sizes = some out ∧
      runLiveParent succ r owner lvl s (sizes owner) = some out.cursor ∧
      Ready r base (done ++ (row ++ bucket s.queues.here owner)) out.cursor.body.state ∧
      Correct r out.cursor.body.state.tree out.sizes ∧
      out.countUnits ≤ 1+9*(bucket s.queues.here owner).length ∧
      out.countUnits ≤ 1+9*out.cursor.body.childVisits := by
  let count := sizes owner
  have stored : count = row.length := correct_read r s.tree sizes owner row ready.tree oldCounts real
  obtain ⟨out,computed,post,_,_,_,slowCounts⟩ := live_correct succ r base done s owner lvl row count
    ready active real stored distinct aligned
  by_cases quick : liveFast r s owner count
  · have run := quiet_lift succ r owner lvl s sizes out quick.1 computed
    have shape : out.body.state.tree = s.tree := by
      have original := computed
      change runLiveParent succ r owner lvl s count = some out at original
      simp only [runLiveParent,ite_eq_left quick,Option.some.injEq] at original
      rw [←original]
    refine ⟨⟨out,sizes,1⟩,run,computed,post,shape.symm ▸ oldCounts,?_,?_⟩
    · change 1 ≤ 1+9*(bucket s.queues.here owner).length
      omega
    · change 1 ≤ 1+9*out.body.childVisits
      omega
  · let items := bucket s.queues.here owner
    have whole : ((done ++ row) ++ items).Nodup := by simpa only [List.append_assoc,items] using distinct
    have part := (List.nodup_append.mp whole).1
    have separated (v : α) (inRow : v ∈ row) : v ∉ items := by
      intro queued
      exact (List.nodup_append.mp whole).2.2 v (List.mem_append_right _ inRow) v queued rfl
    have present := child_row_present r s.tree ready.tree owner row real
    obtain ⟨first,listRun,walk⟩ := walk_links succ r base done s owner lvl (OwnedChildLists.sentinel owner)
      row ready active part present separated (row_path r s owner row real)
    obtain ⟨proof,_,exactFirst,firstReady,firstFrame,firstCounts,_,stays⟩ :=
      counted_children succ r owner lvl false base done s sizes row ready active part
        (fun v mem => Or.inl (present v mem)) oldCounts (fun _ => separated)
    have sameFirst : proof.body = first := Option.some.inj (exactFirst.symm.trans listRun)
    have carry : Correct r first.state.tree sizes := by
      simpa only [sameFirst,(stays rfl).1] using firstCounts
    have pending (v : α) (member : v ∈ items) :
        first.state.tree.present v = true ∨ v ∈ bucket first.state.queues.here owner := by
      rw [←sameFirst]
      exact Or.inr (by simpa only [bucket,firstFrame,items] using member)
    rw [sameFirst] at firstReady
    obtain ⟨last,executed,plain,_,_,finalCounts,budget,_⟩ :=
      counted_children succ r owner lvl true base (done ++ row) first.state sizes items firstReady
        (List.mem_append_left _ active) whole pending carry (by simp)
    let expected : CursorResult α := ⟨combine first last.body,guardReads s owner count + (row.length+1)⟩
    have liveWalk : walkLinks succ r owner lvl count s (OwnedChildLists.sentinel owner) =
        some ⟨first,row.length+1⟩ := by rw [stored]; exact walk
    have exactRun : runLiveParent succ r owner lvl s count = some expected := by
      simp [runLiveParent,quick,liveWalk,plain,expected,items]
    have same : expected = out := Option.some.inj (exactRun.symm.trans computed)
    subst out
    have tracked : runCountedParent succ r owner lvl s sizes = some ⟨expected,last.sizes,1+last.countUnits⟩ := by
      have slower : ¬liveFast r s owner (sizes owner) := quick
      have actual : walkLinks succ r owner lvl (sizes owner) s (OwnedChildLists.sentinel owner) =
          some ⟨first,row.length+1⟩ := liveWalk
      simp [runCountedParent,slower,actual,executed,expected,items,count]
    have slow : ¬fast s owner row := fun test => quick ((live_fast_iff r s owner row count real stored).mpr test)
    have visits := (slowCounts slow).1
    simp only [List.length_append] at visits
    change expected.body.childVisits = row.length + items.length at visits
    refine ⟨⟨expected,last.sizes,1+last.countUnits⟩,tracked,computed,post,finalCounts,?_,?_⟩
    · change 1+last.countUnits ≤ 1+9*items.length
      omega
    · change 1+last.countUnits ≤ 1+9*expected.body.childVisits
      omega

omit [DecidableEq α] in
def join (left right : CountedCursor α) : CountedCursor α :=
  ⟨⟨combine left.cursor.body right.cursor.body,left.cursor.linkReads+right.cursor.linkReads⟩,
    right.sizes,left.countUnits+right.countUnits⟩

def runCountedRange (succ : α → List α) (r : α) (lvl : Nat) :
    Nat → Nat → State α → (α → Nat) → Option (CountedCursor α)
  | 0, _, s, sizes => some ⟨⟨⟨s,0,0,0⟩,0⟩,sizes,0⟩
  | fuel+1, i, s, sizes => do
    let owner ← s.numbering.read (i+1)
    let first ← runCountedParent succ r owner (lvl+1) s sizes
    let tail ← runCountedRange succ r lvl fuel (i+1) first.cursor.body.state first.sizes
    return join first tail

end DynamicLexBFS.OrdinaryBFSCountedParent
