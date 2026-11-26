module
public import OrdinaryBFSLiveChildChain

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. Dispatch from the stored list size and the first link.
On the slow branch, exhaust the original chain before traversing the
pending bucket, whose value the original emissions preserve. -/
namespace DynamicLexBFS.OrdinaryBFSLiveParent
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSParentEntry OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

def liveFast (r : α) (s : State α) (owner : α) (count : Nat) : Prop :=
  s.queues.here owner = none ∧
    (count = 0 ∨ (firstChild r s.tree owner).bind s.numbering.index = some s.numbering.next)

instance (r : α) (s : State α) (owner : α) (count : Nat) : Decidable (liveFast r s owner count) := by
  unfold liveFast
  infer_instance

def guardReads (s : State α) (owner : α) (count : Nat) : Nat :=
  if s.queues.here owner = none ∧ 0 < count then 1 else 0

def runLiveParent (succ : α → List α) (r owner : α) (lvl : Nat) (s : State α)
    (count : Nat) : Option (CursorResult α) :=
  let entryReads := guardReads s owner count
  if liveFast r s owner count then
    some ⟨⟨{s with numbering := advance s.numbering count},0,0,0⟩,entryReads⟩
  else do
    let chain ← walkLinks succ r owner lvl count s (OwnedChildLists.sentinel owner)
    let pending ← runChildren succ r owner lvl chain.body.state (bucket s.queues.here owner)
    return ⟨combine chain.body pending,entryReads + chain.linkReads⟩

theorem live_fast_iff (r : α) (s : State α) (owner : α) (row : List α) (count : Nat)
    (real : ChildRow r s.tree owner row) (storedSize : count = row.length) :
    liveFast r s owner count ↔ fast s owner row := by
  unfold liveFast
  rw [first_child r s.tree owner row real, storedSize]
  cases row <;> simp [fast]

theorem live_refines (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (row : List α) (count : Nat)
    (h : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (storedSize : count = row.length) (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup) :
    ∃ out, runParent succ r owner lvl s row = some out ∧
      runLiveParent succ r owner lvl s count = some
        ⟨out,guardReads s owner count + (if fast s owner row then 0 else row.length+1)⟩ := by
  have test := live_fast_iff r s owner row count real storedSize
  by_cases quick : fast s owner row
  · refine ⟨⟨{s with numbering := advance s.numbering row.length},0,0,0⟩,
      by simp [runParent,quick],?_⟩
    unfold runLiveParent
    rw [ite_eq_left (test.mpr quick),ite_eq_left quick,Nat.add_zero,storedSize]
  · have slow : ¬liveFast r s owner count := fun yes => quick (test.mp yes)
    let items := bucket s.queues.here owner
    have whole : ((done ++ row) ++ items).Nodup := by simpa only [List.append_assoc,items] using distinct
    have part : (done ++ row).Nodup := (List.nodup_append.mp whole).1
    have separated (v : α) (vrow : v ∈ row) : v ∉ items := by
      intro queued
      exact (List.nodup_append.mp whole).2.2 v (List.mem_append_right _ vrow) v queued rfl
    have present := child_row_present r s.tree h.tree owner row real
    obtain ⟨first,listRun,walk⟩ := walk_links succ r base done s owner lvl (OwnedChildLists.sentinel owner)
      row h active part present separated (row_path r s owner row real)
    obtain ⟨checked,computed,info⟩ := run_children succ r base done s owner lvl row h active part
      (fun v member => Or.inl (present v member))
    have same : checked = first := Option.some.inj (computed.symm.trans listRun)
    subst checked
    have pending (v : α) (member : v ∈ items) :
        first.state.tree.present v = true ∨ v ∈ bucket first.state.queues.here owner :=
      Or.inr (by simpa only [bucket,info.bucketFrame,items] using member)
    obtain ⟨last,tail,_⟩ := run_children succ r base (done ++ row) first.state owner lvl items info.ready
      (List.mem_append_left _ active) whole pending
    have inner := append_run succ r owner lvl s row items first last listRun tail
    refine ⟨combine first last,by simpa [runParent,quick,items] using inner,?_⟩
    have copied : walkLinks succ r owner lvl count s (OwnedChildLists.sentinel owner) =
        some ⟨first,row.length+1⟩ := by rw [storedSize]; exact walk
    simp [runLiveParent,slow,copied,tail,quick,items]

theorem live_correct (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (row : List α) (count : Nat)
    (h : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (storedSize : count = row.length) (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (safe : fast s owner row → Aligned s.numbering row) :
    ∃ out, runLiveParent succ r owner lvl s count = some out ∧
      Ready r base (done ++ (row ++ bucket s.queues.here owner)) out.body.state ∧
      out.body.state.queues.here owner = s.queues.here owner ∧
      out.linkReads = guardReads s owner count + (if fast s owner row then 0 else row.length+1) ∧
      (fast s owner row → out.body.childVisits = 0 ∧ out.body.adjacencyVisits = 0 ∧ out.body.treeUnits = 0) ∧
      (¬fast s owner row → out.body.childVisits = (row ++ bucket s.queues.here owner).length ∧
        out.body.treeUnits ≤ 36 * out.body.childVisits) := by
  obtain ⟨out,reference,full⟩ := live_refines succ r base done s owner lvl row count h active real storedSize distinct
  obtain ⟨body,computed,ready,bucketFrame,quick,slow⟩ := run_parent succ r base done s owner lvl row h active real distinct safe
  have isOut : body = out := Option.some.inj (computed.symm.trans reference)
  subst body
  exact ⟨⟨out,_⟩,full,ready,bucketFrame,rfl,quick,slow⟩

end DynamicLexBFS.OrdinaryBFSLiveParent
