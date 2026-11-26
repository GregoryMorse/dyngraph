module
public import OrdinaryBFSParentBody

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. The slow branch traverses the current child chain followed
by the pending bucket, threading the actual emitted state. The fast
branch uses the head read and stored chain size in the appendix. Here a
list represents the sequence supplied by the chain's cursor interface. -/
namespace DynamicLexBFS.OrdinaryBFSParentLoop
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSParentBody
variable {α : Type} [DecidableEq α]

def runChildren (succ : α → List α) (r owner : α) (lvl : Nat) :
    State α → List α → Option (Result α)
  | s, [] => some ⟨s,0,0,0⟩
  | s, v::vs => do
    let first ← emitChild succ r owner v lvl s
    let rest ← runChildren succ r owner lvl first.state vs
    return ⟨rest.state,first.childVisits + rest.childVisits,
      first.adjacencyVisits + rest.adjacencyVisits,first.treeUnits + rest.treeUnits⟩

structure Traversed (r : α) (base : Numbering α) (done : List α) (s : State α)
    (owner : α) (xs : List α) (succ : α → List α) (out : Result α) : Prop where
  ready : Ready r base (done ++ xs) out.state
  bucketFrame : out.state.queues.here owner = s.queues.here owner
  preserve : ∀ w, s.tree.present w = true → out.state.tree.present w = true
  childCount : out.childVisits = xs.length
  adjacencyBound : out.adjacencyVisits ≤ (xs.map (fun v => (succ v).length)).sum
  treeBound : out.treeUnits ≤ 36 * xs.length

theorem run_children (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (xs : List α) (h : Ready r base done s)
    (active : owner ∈ done) (distinct : (done ++ xs).Nodup)
    (eligible : ∀ v ∈ xs, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner) :
    ∃ out, runChildren succ r owner lvl s xs = some out ∧ Traversed r base done s owner xs succ out := by
  induction xs generalizing done s with
  | nil => exact ⟨⟨s,0,0,0⟩,rfl,by simpa using h,rfl,fun _ seen => seen,rfl,by simp,by simp⟩
  | cons v vs ih =>
    have split : done ++ (v::vs) = (done ++ [v]) ++ vs := by simp
    have consistent : ((done ++ [v]) ++ vs).Nodup := split ▸ distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp consistent).1).2.2 v seen v (by simp) rfl
    obtain ⟨first,emitted,hfirst⟩ := emit_child succ r base done s owner v lvl h active fresh (eligible v (by simp))
    have nextActive : owner ∈ done ++ [v] := List.mem_append_left _ active
    have nextEligible (w : α) (member : w ∈ vs) :
        first.state.tree.present w = true ∨ w ∈ bucket first.state.queues.here owner := by
      rcases eligible w (List.mem_cons_of_mem v member) with seen | queued
      · exact Or.inl (hfirst.preserve w seen)
      · exact Or.inr (by simpa only [bucket,hfirst.bucketFrame] using queued)
    obtain ⟨rest,computed,hrest⟩ := ih (done ++ [v]) first.state hfirst.ready nextActive consistent nextEligible
    refine ⟨⟨rest.state,first.childVisits + rest.childVisits,first.adjacencyVisits + rest.adjacencyVisits,
      first.treeUnits + rest.treeUnits⟩,?_,split.symm ▸ hrest.ready,
      hrest.bucketFrame.trans hfirst.bucketFrame,fun w hw => hrest.preserve w (hfirst.preserve w hw),?_,?_,?_⟩
    · simp [runChildren,emitted,computed]
    · simp [hfirst.counts.1,hrest.childCount,Nat.add_comm]
    · have bound : first.adjacencyVisits ≤ (succ v).length := by rw [hfirst.counts.2.2]; split <;> omega
      simpa using Nat.add_le_add bound hrest.adjacencyBound
    · simp only [List.length_cons,Nat.mul_succ]
      have firstBound := hfirst.counts.2.1
      have restBound := hrest.treeBound
      change first.treeUnits + rest.treeUnits ≤ 36 * vs.length + 36
      omega

def ChildRow (r : α) (s : VirtualTree.State α) (owner : α) (row : List α) : Prop :=
  if owner = r then
    ∃ rows, OwnedChildLists.Model s.roots rows ∧
      OwnedChildMove.Owners rows (VirtualTree.rootParents r s.rootEdge) ∧ rows owner = row
  else
    ∃ rows, OwnedChildLists.Model s.children rows ∧
      OwnedChildMove.Owners rows s.parent ∧ rows owner = row

theorem child_row_present (r : α) (s : VirtualTree.State α) (h : VirtualTree.Model r s)
    (owner : α) (row : List α) (real : ChildRow r s owner row) (v : α) (member : v ∈ row) :
    s.present v = true := by
  by_cases root : owner = r
  · subst owner
    simp only [ChildRow,ite_true] at real
    obtain ⟨rows,_,owners,eq⟩ := real
    have parent := (owners r v).mp (eq.symm ▸ member)
    have edge : s.rootEdge v = true := by cases test : s.rootEdge v <;> simp [VirtualTree.rootParents,test] at parent ⊢
    exact (h.parent_present v r (h.real_root v edge)).1
  · simp only [ChildRow,ite_eq_right root] at real
    obtain ⟨rows,_,owners,eq⟩ := real
    exact (h.parent_present v owner ((owners owner v).mp (eq.symm ▸ member))).1

def fast (s : State α) (owner : α) (row : List α) : Prop :=
  s.queues.here owner = none ∧
    match row with
    | [] => True
    | first::_ => s.numbering.index first = some s.numbering.next

instance (s : State α) (owner : α) (row : List α) : Decidable (fast s owner row) := by
  cases row with
  | nil =>
    change Decidable (s.queues.here owner = none ∧ True)
    infer_instance
  | cons first rest =>
    change Decidable (s.queues.here owner = none ∧ s.numbering.index first = some s.numbering.next)
    infer_instance

def runParent (succ : α → List α) (r owner : α) (lvl : Nat)
    (s : State α) (row : List α) : Option (Result α) :=
  if fast s owner row then some ⟨{s with numbering := advance s.numbering row.length},0,0,0⟩
  else runChildren succ r owner lvl s (row ++ bucket s.queues.here owner)

theorem run_parent (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (row : List α) (h : Ready r base done s)
    (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (safe : fast s owner row → Aligned s.numbering row) :
    ∃ out, runParent succ r owner lvl s row = some out ∧
      Ready r base (done ++ (row ++ bucket s.queues.here owner)) out.state ∧
      out.state.queues.here owner = s.queues.here owner ∧
      (fast s owner row → out.childVisits = 0 ∧ out.adjacencyVisits = 0 ∧ out.treeUnits = 0) ∧
      (¬fast s owner row → out.childVisits = (row ++ bucket s.queues.here owner).length ∧
        out.treeUnits ≤ 36 * out.childVisits) := by
  have recorded := child_row_present r s.tree h.tree owner row real
  by_cases quick : fast s owner row
  · have empty : bucket s.queues.here owner = [] := by simp [bucket,quick.1]
    have nodup : (done ++ row).Nodup := by simpa only [empty,List.append_nil] using distinct
    have writes := emit_prefix base s.numbering done row h.written nodup
    rw [emit_aligned s.numbering row (safe quick)] at writes
    let after := {s with numbering := advance s.numbering row.length}
    have ready : Ready r base (done ++ row) after := by
      refine ⟨h.tree,writes,List.mem_append_left _ h.rootWritten,h.ranks,?_,h.monitored,h.marked⟩
      intro v member
      rcases List.mem_append.mp member with visited | child
      · exact h.donePresent v visited
      · exact recorded v child
    refine ⟨⟨after,0,0,0⟩,by simp [runParent,quick,after],?_,rfl,
      fun _ => ⟨rfl,rfl,rfl⟩,fun slow => False.elim (slow quick)⟩
    simpa only [empty,List.append_nil] using ready
  · have eligible (v : α) (member : v ∈ row ++ bucket s.queues.here owner) :
        s.tree.present v = true ∨ v ∈ bucket s.queues.here owner :=
      (List.mem_append.mp member).imp (recorded v) id
    obtain ⟨out,computed,ran⟩ := run_children succ r base done s owner lvl _ h active distinct eligible
    refine ⟨out,by simpa [runParent,quick] using computed,ran.ready,ran.bucketFrame,
      fun h => False.elim (quick h),fun _ => ⟨ran.childCount,?_⟩⟩
    rw [ran.childCount]
    exact ran.treeBound

end DynamicLexBFS.OrdinaryBFSParentLoop
