module
public import OrdinaryBFSWalkerLinkStorage
public import OrdinaryBFSIndexedInsertionParent

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Sparse support is an invariant of the
whole parent dispatch, including the skip and the linked and pending rows.
Use the existing correctness and refinement of the two counting modes. -/
namespace DynamicLexBFS.OrdinaryBFSParentLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSEmissionStorage
open OrdinaryBFSParentBody OrdinaryBFSParentEntry OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSCountedChildren OrdinaryBFSCountedParent
open OrdinaryBFSRowCounts OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission
variable {α : Type} [DecidableEq α]

theorem children_supported (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done : List α) (s : State α) (row : List α) (ready : Ready r base done s)
    (active : owner ∈ done) (distinct : (done ++ row).Nodup)
    (eligible : ∀ v ∈ row, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner)
    (before : TreeSupport r s.tree) (out : Result α) (executed : runChildren succ r owner lvl s row = some out) :
    TreeSupport r out.state.tree :=
  counted_children_supported succ r owner lvl false base done s (fun _ => 0) row
    ready active distinct eligible before ⟨out,fun _ => 0,0⟩
    (uncounted_children succ r owner lvl s (fun _ => 0) row out executed)

theorem live_parent_supported (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done : List α) (s : State α) (row : List α) (count : Nat) (storedSize : count = row.length)
    (ready : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup) (before : TreeSupport r s.tree)
    (out : CursorResult α) (executed : runLiveParent succ r owner lvl s count = some out) :
    TreeSupport r out.body.state.tree := by
  by_cases quick : liveFast r s owner count
  · simp only [runLiveParent,ite_eq_left quick,Option.some.injEq] at executed
    rw [←executed]
    exact before
  · let items := bucket s.queues.here owner
    have all : ((done ++ row) ++ items).Nodup := by simpa only [List.append_assoc,items] using distinct
    have parts := List.nodup_append.mp all
    have separated (v : α) (member : v ∈ row) : v ∉ items :=
      fun queued => parts.2.2 v (List.mem_append_right _ member) v queued rfl
    have present := child_row_present r s.tree ready.tree owner row real
    obtain ⟨first,listed,linked⟩ := walk_links succ r base done s owner lvl (OwnedChildLists.sentinel owner)
      row ready active parts.1 present separated (row_path r s owner row real)
    have eligible (v : α) (member : v ∈ row) : s.tree.present v = true ∨ v ∈ items := Or.inl (present v member)
    obtain ⟨checked,checkedRun,info⟩ := run_children succ r base done s owner lvl row ready active parts.1 eligible
    have same : checked = first := Option.some.inj (checkedRun.symm.trans listed)
    subst checked
    have pending (v : α) (member : v ∈ items) :
        first.state.tree.present v = true ∨ v ∈ bucket first.state.queues.here owner :=
      Or.inr (by simpa only [bucket,info.bucketFrame,items] using member)
    have throughChain := children_supported succ r owner lvl base done s row ready active parts.1 eligible before first listed
    obtain ⟨last,finished,_⟩ := run_children succ r base (done ++ row) first.state owner lvl items
      info.ready (List.mem_append_left _ active) all pending
    have throughPending := children_supported succ r owner lvl base (done ++ row) first.state items
      info.ready (List.mem_append_left _ active) all pending throughChain last finished
    have live : walkLinks succ r owner lvl count s (OwnedChildLists.sentinel owner) =
        some ⟨first,row.length+1⟩ := storedSize.symm ▸ linked
    have shape : (⟨combine first last,guardReads s owner count+(row.length+1)⟩ : CursorResult α) = out := by
      simpa [runLiveParent,quick,live,finished,items] using executed
    rw [←shape]
    exact throughPending

theorem parent_indexed_supported (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old) (marked : Marked old.queues)
    (base : Numbering α) (done row : List α) (sizes : α → Nat) (ready : Ready r base done old)
    (active : owner ∈ done) (real : ChildRow r old.tree owner row) (counts : Correct r old.tree sizes)
    (distinct : (done ++ (row ++ bucket old.queues.here owner)).Nodup)
    (aligned : fast old owner row → Aligned old.numbering row) (before : TreeSupport r s.tree) :
    ∃ run out, parentIndexed succ r owner lvl track s sizes (sizes owner) = some run ∧
      runLiveParent succ r owner lvl old (sizes owner) = some out ∧ Matches run out.body ∧
      Ready r base (done ++ (row ++ bucket old.queues.here owner)) out.body.state ∧
      TreeSupport r run.body.tree ∧
      (if track then Correct r run.body.tree run.sizes else run.sizes = sizes) := by
  obtain ⟨out,ran,live,after,nextCounts,_,_⟩ :=
    counted_parent succ r base done old owner lvl row sizes ready active real counts distinct aligned
  have stored := correct_read r old.tree sizes owner row ready.tree counts real
  have supported := live_parent_supported succ r owner lvl base done old row (sizes owner) stored
    ready active real distinct (model.tree ▸ before) out.cursor live
  cases track
  · obtain ⟨run,indexed,matched,unchanged,_⟩ :=
      live_parent_refines succ r owner lvl s old model marked sizes (sizes owner) out.cursor live
    exact ⟨run,out.cursor,indexed,live,matched,after,matched.model.tree.symm ▸ supported,unchanged⟩
  · obtain ⟨run,indexed,matched,updated,_⟩ :=
      counted_parent_refines succ r owner lvl s old model marked sizes out ran
    have maintained : Correct r run.body.tree run.sizes := by
      rw [matched.model.tree,updated]
      exact nextCounts
    exact ⟨run,out.cursor,indexed,live,matched,after,matched.model.tree.symm ▸ supported,maintained⟩

end DynamicLexBFS.OrdinaryBFSParentLinkStorage
