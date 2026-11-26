module
public import OrdinaryBFSEmissionStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Transfer sparse support through the
ordinary-child walk. Its exact row is supplied by the existing linked
path theorem, then the same output is used by the indexed cursor. -/
namespace DynamicLexBFS.OrdinaryBFSWalkerLinkStorage
open OrdinaryBFSEmissionStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSLiveChildChain OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission
variable {α : Type} [DecidableEq α]

theorem walk_indexed_supported (succ : α → List α) (r owner : α) (lvl : Nat)
    (sizes : α → Nat) (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (marked : Marked old.queues) (base : Numbering α) (done row : List α)
    (previous : OwnedChildLists.Address α) (ready : Ready r base done old)
    (active : owner ∈ done) (distinct : (done ++ row).Nodup)
    (present : ∀ v ∈ row, old.tree.present v = true)
    (ordinary : ∀ v ∈ row, v ∉ bucket old.queues.here owner)
    (path : IndexedLinks.Path (heapFor r old owner).next previous
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner))
    (before : TreeSupport r s.tree) :
    ∃ out run, walkLinks succ r owner lvl row.length old previous = some out ∧
      walkIndexed succ r owner lvl sizes row.length s previous = some run ∧
      Matches run out.body ∧ TreeSupport r run.body.tree := by
  obtain ⟨out,listRun,walkRun⟩ :=
    walk_links succ r base done old owner lvl previous row ready active distinct present ordinary path
  have oldSupport : TreeSupport r old.tree := model.tree ▸ before
  have supported := counted_children_supported succ r owner lvl false base done old sizes row
    ready active distinct (fun v inside => Or.inl (present v inside)) oldSupport ⟨out,sizes,0⟩
    (uncounted_children succ r owner lvl old sizes row out listRun)
  obtain ⟨run,ran,matched,_⟩ := walk_refines succ r owner lvl sizes row.length s old model marked previous _ walkRun
  refine ⟨_,run,walkRun,ran,matched,?_⟩
  rw [matched.model.tree]
  exact supported

end DynamicLexBFS.OrdinaryBFSWalkerLinkStorage
