module
public import OrdinaryBFSCountedRowFrame
public import OrdinaryBFSScanLocality

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The executing owner gains a promoted child at the
end of its real linked row. Other emissions leave that row in place.
A completed row survives later writes whose targets are all fresh. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSCountedChildren OrdinaryBFSRowCounts
open OrdinaryBFSScanLocality OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSCountedRowFrame OrdinaryBFSPostTailRows
open VirtualOrderedEdges VirtualOrderedReparent OwnedChildOrder
variable {α : Type} [DecidableEq α]

def PrefixRow (r : α) (tree : VirtualTree.State α) (written : List α) (p : α) : Prop :=
  ChildRow r tree p (written.filter (fun v => decide (VirtualTree.parent r tree v = some p)))

theorem child_row_unique (r : α) (tree : VirtualTree.State α) (p : α) (left right : List α)
    (l : ChildRow r tree p left) (h : ChildRow r tree p right) : left = right := by
  by_cases root : p = r
  · simp only [ChildRow,ite_eq_left root] at l h
    obtain ⟨a,repA,_,readsA⟩ := l
    obtain ⟨b,repB,_,readsB⟩ := h
    rw [←readsA,←readsB,rows_unique tree.roots a b repA repB]
  · simp only [ChildRow,ite_eq_right root] at l h
    obtain ⟨a,repA,_,readsA⟩ := l
    obtain ⟨b,repB,_,readsB⟩ := h
    rw [←readsA,←readsB,rows_unique tree.children a b repA repB]

theorem emitted_owner_row (succ : α → List α) (r owner v : α) (lvl : Nat)
    (s : State α) (out : Result α) (rows : Rows α)
    (model : VirtualTree.Model r s.tree) (rep : Represented s.tree rows) (away : v ≠ r)
    (offers : v ∈ bucket s.queues.here owner →
      VirtualTree.parent r s.tree v ≠ some owner ∧ s.queues.monitor v = false)
    (run : emitChild succ r owner v lvl s = some out) :
    ∃ after, Represented out.state.tree after ∧
      after.real r owner = if v ∈ bucket s.queues.here owner then rows.real r owner ++ [v] else rows.real r owner := by
  rw [emitted_tree succ r owner v lvl s out run]
  by_cases offered : v ∈ bucket s.queues.here owner
  · obtain ⟨other,unmonitored⟩ := offers offered
    have moves : s.tree.parent v ≠ some owner ∨ s.tree.parent v = some r := by
      by_cases raw : s.tree.parent v = some owner
      · by_cases root : owner = r
        · exact Or.inr (root ▸ raw)
        · exact False.elim (other (by simp only [VirtualTree.parent,raw,ite_eq_right root]))
      · exact Or.inl raw
    simp only [OrdinaryBFSChildEdit.edit,decide_eq_true offered,unmonitored,Bool.false_eq_true,ite_false,
      true_and,ite_eq_left moves,ite_eq_left offered]
    obtain ⟨after,modelAfter,shape⟩ := reparent_rows r s.tree rows owner v model rep away
    refine ⟨after,modelAfter,?_⟩
    have kept : removePrevious (rows.real r) (VirtualTree.parent r s.tree v) v owner = rows.real r owner := by
      cases previous : VirtualTree.parent r s.tree v with
      | none => rfl
      | some p =>
        have different : owner ≠ p := by
          intro eq
          exact other (eq.symm ▸ previous)
        simp only [removePrevious,eraseAt,OwnedChildLists.writeRow,ite_eq_right different]
    rw [shape]
    simp only [appendAt,OwnedChildLists.writeRow,ite_true,kept]
  · simp only [OrdinaryBFSChildEdit.edit,decide_eq_false offered,Bool.false_eq_true,false_and,ite_false,
      ite_eq_right offered]
    by_cases watched : s.queues.monitor v = true
    · rw [ite_eq_left watched]
      exact ⟨rows,⟨rep.direct,rep.rootIndex⟩,rfl⟩
    · rw [ite_eq_right watched]
      exact ⟨rows,rep,rfl⟩

theorem walked_owner_row (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done children : List α) (s : State α) (out : Result α) (rows : Rows α)
    (ready : Ready r base done s) (active : owner ∈ done) (distinct : (done ++ children).Nodup)
    (eligible : ∀ v ∈ children, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner)
    (offers : ∀ v ∈ children, v ∈ bucket s.queues.here owner →
      VirtualTree.parent r s.tree v ≠ some owner ∧ s.queues.monitor v = false)
    (rep : Represented s.tree rows) (run : runChildren succ r owner lvl s children = some out) :
    ∃ after, Represented out.state.tree after ∧
      after.real r owner = rows.real r owner ++
        children.filter (fun v => decide (v ∈ bucket s.queues.here owner)) := by
  induction children generalizing done s out rows with
  | nil =>
    simp only [runChildren,Option.some.injEq] at run
    subst out
    exact ⟨rows,rep,by simp⟩
  | cons v vs ih =>
    have separated : ((done ++ [v]) ++ vs).Nodup := by simpa using distinct
    have fresh : v ∉ done := fun mem =>
      (List.nodup_append.mp (List.nodup_append.mp separated).1).2.2 v mem v (by simp) rfl
    have away : v ≠ r := fun eq => fresh (eq.symm ▸ ready.rootWritten)
    have different : owner ≠ v := fun eq => fresh (eq ▸ active)
    obtain ⟨first,emitted,checked⟩ :=
      emit_child succ r base done s owner v lvl ready active fresh (eligible v (by simp))
    obtain ⟨mid,midRep,row⟩ :=
      emitted_owner_row succ r owner v lvl s first rows ready.tree rep away (offers v (by simp)) emitted
    have bucketEq : bucket first.state.queues.here owner = bucket s.queues.here owner := by
      simp only [bucket,checked.bucketFrame]
    have unchanged := emitted_queue_local succ r owner v lvl s first emitted
    have carries (w : α) (mem : w ∈ vs) :
        first.state.tree.present w = true ∨ w ∈ bucket first.state.queues.here owner := by
      rcases eligible w (List.mem_cons_of_mem v mem) with present | offered
      · exact Or.inl (checked.preserve w present)
      · exact Or.inr (bucketEq.symm ▸ offered)
    have safe (w : α) (mem : w ∈ vs) (offered : w ∈ bucket first.state.queues.here owner) :
        VirtualTree.parent r first.state.tree w ≠ some owner ∧ first.state.queues.monitor w = false := by
      have prev : w ∈ bucket s.queues.here owner := bucketEq ▸ offered
      have apart : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (eq ▸ mem)
      obtain ⟨notChild,watch⟩ := offers w (List.mem_cons_of_mem v mem) prev
      have parent := emitted_parent_frame succ r owner v w lvl s first emitted ready.tree away different
        (ready.donePresent owner active) apart
      exact ⟨parent.symm ▸ notChild,
        (unchanged.monitor w (Or.inl (ready.marked.queued owner w (Or.inl prev)))).trans watch⟩
    cases rest : runChildren succ r owner lvl first.state vs with
    | none => simp [runChildren,emitted,rest] at run
    | some tail =>
      have result : combine first tail = out := by simpa [runChildren,emitted,rest,combine] using run
      subst out
      obtain ⟨after,afterRep,shape⟩ := ih (done ++ [v]) first.state tail mid checked.ready
        (List.mem_append_left _ active) separated carries safe midRep rest
      refine ⟨after,afterRep,?_⟩
      rw [shape,row,bucketEq]
      by_cases offered : v ∈ bucket s.queues.here owner <;> simp [offered,List.append_assoc]

theorem live_owner_row (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner : α) (lvl count : Nat) (out : CursorResult α)
    (rows : α → List α) (physical : ∀ p, ChildRow r s.tree p (rows p))
    (ready : Ready r base done s) (active : owner ∈ done) (stored : count = (rows owner).length)
    (distinct : (done ++ (rows owner ++ bucket s.queues.here owner)).Nodup)
    (offers : ∀ v ∈ bucket s.queues.here owner,
      VirtualTree.parent r s.tree v ≠ some owner ∧ s.queues.monitor v = false)
    (run : runLiveParent succ r owner lvl s count = some out)
    (final : VirtualTree.Model r out.body.state.tree) :
    ChildRow r out.body.state.tree owner (rows owner ++ bucket s.queues.here owner) := by
  obtain ⟨plain,reference,executed⟩ := live_refines succ r base done s owner lvl (rows owner) count
    ready active (physical owner) stored distinct
  have result := Option.some.inj (run.symm.trans executed)
  subst out
  change VirtualTree.Model r plain.state.tree at final
  change ChildRow r plain.state.tree owner (rows owner ++ bucket s.queues.here owner)
  by_cases quick : fast s owner (rows owner)
  · have shape : plain = ⟨{s with numbering := advance s.numbering (rows owner).length},0,0,0⟩ := by
      simpa [runParent,quick] using reference.symm
    have idle : bucket s.queues.here owner = [] := by simp [bucket,quick.1]
    rw [shape,idle,List.append_nil]
    exact physical owner
  · let pending := bucket s.queues.here owner
    let entries := rows owner ++ pending
    have traversal : runChildren succ r owner lvl s entries = some plain := by
      simpa only [runParent,ite_eq_right quick,entries,pending] using reference
    have eligible (v : α) (mem : v ∈ entries) : s.tree.present v = true ∨ v ∈ pending := by
      rcases List.mem_append.mp mem with old | promoted
      · exact Or.inl (child_row_present r s.tree ready.tree owner _ (physical owner) v old)
      · exact Or.inr promoted
    obtain ⟨original,represented,originalRows⟩ := read_frame r s.tree ready.tree rows physical
    obtain ⟨after,rep,shape⟩ := walked_owner_row succ r owner lvl base done entries s plain original ready active
      distinct eligible (fun v _ offered => offers v offered) represented traversal
    have separate := (List.nodup_append.mp (List.nodup_append.mp distinct).2.1).2.2
    have none : (rows owner).filter (fun v => decide (v ∈ pending)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v inRow
      have excluded : v ∉ pending := fun queued => separate v inRow v queued rfl
      simp [excluded]
    have all : pending.filter (fun v => decide (v ∈ pending)) = pending :=
      List.filter_eq_self.mpr (fun v mem => decide_eq_true mem)
    have picked : entries.filter (fun v => decide (v ∈ pending)) = pending := by
      simp only [entries,List.filter_append,none,all,List.nil_append]
    have newRow := write_rows r plain.state.tree final after rep owner
    rw [shape,originalRows,picked] at newRow
    exact newRow

theorem rows_after_dispatch (r owner : α) (s t : VirtualTree.State α) (written emitted : List α)
    (rows : α → List α) (physical : ∀ p, ChildRow r s p (rows p))
    (after : VirtualTree.Model r t) (newRow : ChildRow r t owner emitted)
    (frame : ∀ p, p ≠ owner → ChildRow r t p
      ((rows p).filter (fun v => decide (VirtualTree.parent r t v = some p))))
    (stable : ∀ v ∈ written, VirtualTree.parent r t v = VirtualTree.parent r s v)
    (distinct : (written ++ emitted).Nodup) :
    ∀ p, p = owner ∨ PrefixRow r s written p → PrefixRow r t (written ++ emitted) p := by
  have children := (row_spec r t after owner emitted newRow).2
  intro p completed
  by_cases active : p = owner
  · subst p
    have none : written.filter (fun v => decide (VirtualTree.parent r t v = some owner)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v prior
      have absent : VirtualTree.parent r t v ≠ some owner := fun parent =>
        (List.nodup_append.mp distinct).2.2 v prior v ((children v).mpr parent) rfl
      simp [absent]
    have all : emitted.filter (fun v => decide (VirtualTree.parent r t v = some owner)) = emitted :=
      List.filter_eq_self.mpr (fun v mem => decide_eq_true ((children v).mp mem))
    simpa only [PrefixRow,List.filter_append,none,all,List.nil_append] using newRow
  · have old := completed.resolve_left active
    have agree : written.filter (fun v => decide (VirtualTree.parent r t v = some p)) =
        written.filter (fun v => decide (VirtualTree.parent r s v = some p)) := by
      apply List.filter_congr
      intro v mem
      rw [stable v mem]
    have prior : rows p = written.filter (fun v => decide (VirtualTree.parent r t v = some p)) :=
      (child_row_unique r s p _ _ (physical p) old).trans agree.symm
    have keep : (rows p).filter (fun v => decide (VirtualTree.parent r t v = some p)) = rows p := by
      apply List.filter_eq_self.mpr
      intro v mem
      rw [prior] at mem
      exact (List.mem_filter.mp mem).2
    have none : emitted.filter (fun v => decide (VirtualTree.parent r t v = some p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v mem
      rw [(children v).mp mem]
      simp [Ne.symm active]
    have stays := frame p active
    rw [keep,prior] at stays
    simpa only [PrefixRow,List.filter_append,none,List.append_nil] using stays

end DynamicLexBFS.OrdinaryBFSInsertionOwnerRows
