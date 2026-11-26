module
public import OrdinaryBFSCountedParent
public import OrdinaryBFSPostTailRows

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Moving a pending child can remove it from a further
owner's linked row. The actual parent traversal preserves the order
of the children that remain there. -/
namespace DynamicLexBFS.OrdinaryBFSCountedRowFrame
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain OrdinaryBFSCountedChildren OrdinaryBFSRowCounts
open OrdinaryBFSPostTailRows VirtualOrderedEdges VirtualOrderedReparent OwnedChildOrder
variable {α : Type} [DecidableEq α]

theorem read_frame (r : α) (tree : VirtualTree.State α) (model : VirtualTree.Model r tree)
    (rows : α → List α) (physical : ∀ p, ChildRow r tree p (rows p)) :
    ∃ frame, Represented tree frame ∧ frame.real r = rows := by
  obtain ⟨direct,d,_⟩ := model.children
  obtain ⟨roots,k,_⟩ := model.roots
  refine ⟨⟨direct,roots⟩,⟨d,k⟩,?_⟩
  funext p
  have row := physical p
  by_cases root : p = r
  · simp only [ChildRow,ite_eq_left root] at row
    obtain ⟨other,rep,_,eq⟩ := row
    simpa only [Rows.real,ite_eq_left root,rows_unique tree.roots roots other k rep] using eq
  · simp only [ChildRow,ite_eq_right root] at row
    obtain ⟨other,rep,_,eq⟩ := row
    simpa only [Rows.real,ite_eq_right root,rows_unique tree.children direct other d rep] using eq

theorem emitted_rows (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (before : Rows α) (model : VirtualTree.Model r s.tree) (rep : Represented s.tree before)
    (away : v ≠ r) (emitted : emitChild succ r owner v lvl s = some out) :
    ∃ after, Represented out.state.tree after ∧
      ∀ p, p ≠ owner → (after.real r p).Sublist (before.real r p) := by
  rw [emitted_tree succ r owner v lvl s out emitted]
  unfold OrdinaryBFSChildEdit.edit
  split
  · exact ⟨before,⟨rep.direct,rep.rootIndex⟩,fun p _ => List.Sublist.refl (before.real r p)⟩
  · split
    · obtain ⟨after,result,shape⟩ := reparent_rows r s.tree before owner v model rep away
      refine ⟨after,result,?_⟩
      intro p different
      rw [shape]
      cases previous : VirtualTree.parent r s.tree v with
      | none => simp [appendAt,OwnedChildLists.writeRow,removePrevious,different]
      | some q =>
        by_cases own : p = q
        · subst q
          simp only [removePrevious,appendAt,eraseAt,OwnedChildLists.writeRow,ite_eq_right different,ite_true]
          exact List.erase_sublist
        · simp [appendAt,eraseAt,OwnedChildLists.writeRow,removePrevious,different,own]
    · exact ⟨before,rep,fun p _ => List.Sublist.refl (before.real r p)⟩

theorem walked_rows (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done xs : List α) (s : State α) (out : Result α) (before : Rows α)
    (ready : Ready r base done s) (active : owner ∈ done) (distinct : (done ++ xs).Nodup)
    (eligible : ∀ v ∈ xs, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner)
    (rep : Represented s.tree before) (run : runChildren succ r owner lvl s xs = some out) :
    ∃ after, Represented out.state.tree after ∧
      (∀ p, p ≠ owner → (after.real r p).Sublist (before.real r p)) ∧
      (∀ v, v ∉ bucket s.queues.here owner → VirtualTree.parent r out.state.tree v = VirtualTree.parent r s.tree v) := by
  induction xs generalizing done s out before with
  | nil =>
    simp only [runChildren,Option.some.injEq] at run
    subst out
    exact ⟨before,rep,fun p _ => List.Sublist.refl (before.real r p),fun _ _ => rfl⟩
  | cons v vs ih =>
    have distinct' : ((done ++ [v]) ++ vs).Nodup := by simpa using distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp distinct').1).2.2 v seen v (by simp) rfl
    obtain ⟨first,emitted,emission⟩ := emit_child succ r base done s owner v lvl ready active fresh (eligible v (by simp))
    have away : v ≠ r := fun eq => fresh (eq.symm ▸ ready.rootWritten)
    obtain ⟨middle,midRep,shrink⟩ := emitted_rows succ r owner v lvl s first before ready.tree rep away emitted
    cases ran : runChildren succ r owner lvl first.state vs with
    | none => simp [runChildren,emitted,ran] at run
    | some rest =>
      have shape : combine first rest = out := by simpa [runChildren,emitted,ran,combine] using run
      subst out
      have follows (w : α) (mem : w ∈ vs) :
          first.state.tree.present w = true ∨ w ∈ bucket first.state.queues.here owner := by
        rcases eligible w (List.mem_cons_of_mem v mem) with hit | offer
        · exact Or.inl (emission.preserve w hit)
        · exact Or.inr (by simpa only [bucket,emission.bucketFrame] using offer)
      obtain ⟨after,final,smaller,frame⟩ := ih (done ++ [v]) first.state rest middle emission.ready
        (List.mem_append_left _ active) distinct' follows midRep ran
      refine ⟨after,final,fun p off => (smaller p off).trans (shrink p off),?_⟩
      intro w outside
      have left := frame w (by simpa only [bucket,emission.bucketFrame] using outside)
      by_cases same : w = v
      · subst w
        exact left.trans (congrFun (ordinary_parents succ r owner v lvl s first emitted outside) v)
      · exact left.trans (emitted_parent_frame succ r owner v w lvl s first emitted ready.tree away
          (fun eq => fresh (eq ▸ active)) (ready.donePresent owner active) same)

theorem retained_filter (r : α) (after : VirtualTree.State α) (owner : α) (before row : List α)
    (valid : VirtualTree.Model r after) (physical : ChildRow r after owner row)
    (unique : before.Nodup) (kept : row.Sublist before) :
    row = before.filter (fun v => decide (VirtualTree.parent r after v = some owner)) := by
  obtain ⟨single,member⟩ := row_spec r after valid owner row physical
  let keep := fun v => decide (VirtualTree.parent r after v = some owner)
  have keepsAll : row.filter keep = row :=
    List.filter_eq_self.mpr (fun v mem => decide_eq_true ((member v).mp mem))
  have small := kept.filter keep
  rw [keepsAll] at small
  have same (v : α) : v ∈ row ↔ v ∈ before.filter keep := by
    constructor
    · intro mem
      exact List.mem_filter.mpr ⟨kept.subset mem,decide_eq_true ((member v).mp mem)⟩
    · intro mem
      exact (member v).mpr (of_decide_eq_true (List.mem_filter.mp mem).2)
  exact small.eq_of_length (equal_sizes row (before.filter keep) single (unique.filter _) same)

theorem live_row_frame (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl : Nat) (row : List α) (count : Nat) (out : CursorResult α)
    (before : α → List α) (model : ∀ p, ChildRow r s.tree p (before p))
    (ready : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (stored : count = row.length) (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (run : runLiveParent succ r owner lvl s count = some out)
    (afterModel : VirtualTree.Model r out.body.state.tree) :
    (∀ p, p ≠ owner → ChildRow r out.body.state.tree p
      ((before p).filter (fun v => decide (VirtualTree.parent r out.body.state.tree v = some p)))) ∧
    (∀ v, v ∉ bucket s.queues.here owner → VirtualTree.parent r out.body.state.tree v = VirtualTree.parent r s.tree v) := by
  obtain ⟨frame,rep,rows⟩ := read_frame r s.tree ready.tree before model
  obtain ⟨storedResult,reference,computed⟩ := live_refines succ r base done s owner lvl row count ready active real stored distinct
  have exact : out = ⟨storedResult,guardReads s owner count + (if fast s owner row then 0 else row.length+1)⟩ :=
    Option.some.inj (run.symm.trans computed)
  subst out
  have outcome : ∃ final, Represented storedResult.state.tree final ∧
      (∀ p, p ≠ owner → (final.real r p).Sublist (frame.real r p)) ∧
      (∀ v, v ∉ bucket s.queues.here owner → VirtualTree.parent r storedResult.state.tree v = VirtualTree.parent r s.tree v) := by
    by_cases quick : fast s owner row
    · have shape : (⟨{s with numbering := advance s.numbering row.length},0,0,0⟩ : Result α) = storedResult := by
        simpa [runParent,quick] using reference
      subst storedResult
      exact ⟨frame,rep,fun p _ => List.Sublist.refl (frame.real r p),fun _ _ => rfl⟩
    · have ran := reference
      rw [runParent,ite_eq_right quick] at ran
      have eligible (v : α) (member : v ∈ row ++ bucket s.queues.here owner) :
          s.tree.present v = true ∨ v ∈ bucket s.queues.here owner := by
        rcases List.mem_append.mp member with physical | queued
        · exact Or.inl (child_row_present r s.tree ready.tree owner row real v physical)
        · exact Or.inr queued
      exact walked_rows succ r owner lvl base done _ s storedResult frame ready active distinct eligible rep ran
  obtain ⟨final,actual,kept,preserved⟩ := outcome
  refine ⟨?_,preserved⟩
  intro p away
  have rowAt := write_rows r storedResult.state.tree afterModel final actual p
  have relative := kept p away
  rw [rows] at relative
  rw [←retained_filter r storedResult.state.tree p (before p) (final.real r p) afterModel rowAt
    (row_spec r s.tree ready.tree p (before p) (model p)).1 relative]
  exact rowAt

end DynamicLexBFS.OrdinaryBFSCountedRowFrame
