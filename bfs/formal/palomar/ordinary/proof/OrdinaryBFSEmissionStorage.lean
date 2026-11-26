module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSIndexedInsertionRuns

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Preserve sparse linked-tree storage
during child emissions and after a complete pending row of the indexed
insertion. Use the existing proof of the row's numbering and queue invariants. -/
namespace DynamicLexBFS.OrdinaryBFSEmissionStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSCountedChildren OrdinaryBFSRowCounts
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns
variable {α : Type} [DecidableEq α]

theorem emit_supported (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (executed : emitChild succ r owner v lvl s = some out)
    (model : VirtualTree.Model r s.tree) (away : v ≠ r) (before : TreeSupport r s.tree) :
    TreeSupport r out.state.tree := by
  rw [emitted_tree succ r owner v lvl s out executed]
  exact child_edit_supported r s.tree owner v lvl _ _ model away before

theorem emit_indexed_supported (succ : α → List α) (r owner v : α) (lvl : Nat)
    (s : IndexedBody α) (out : IndexedEmission α) (executed : emitIndexed succ r owner v lvl s = some out)
    (model : VirtualTree.Model r s.tree) (away : v ≠ r) (before : TreeSupport r s.tree) :
    TreeSupport r out.body.tree := by
  let promoted := s.queues.here.table.seen (owner,v)
  let watched := s.queues.monitor v
  let changed := OrdinaryBFSChildEdit.edit r s.tree owner v lvl promoted watched
  let numbers := place s.numbering v
  change (if (promoted || watched) = true then
    (OrdinaryBFSIndexedInsertionScan.scanIndexed numbers changed.1.level changed.1.parent
      owner v lvl s.queues (succ v)).map
      (fun scan => (⟨⟨changed.1,numbers,scan.queues⟩,scan.inspected,changed.2+24+scan.units⟩ : IndexedEmission α))
    else some ⟨⟨changed.1,numbers,s.queues⟩,0,changed.2+24⟩) = some out at executed
  have supported : TreeSupport r changed.1 :=
    child_edit_supported r s.tree owner v lvl promoted watched model away before
  by_cases scans : (promoted || watched) = true
  · rw [ite_eq_left scans] at executed
    cases searched : OrdinaryBFSIndexedInsertionScan.scanIndexed numbers changed.1.level changed.1.parent
        owner v lvl s.queues (succ v) with
    | none => simp [searched] at executed
    | some scan =>
      simp only [searched,Option.map_some,Option.some.injEq] at executed
      rw [←executed]
      exact supported
  · simp only [ite_eq_right scans,Option.some.injEq] at executed
    rw [←executed]
    exact supported

theorem counted_children_supported (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (base : Numbering α) (done : List α) (s : State α) (sizes : α → Nat) (row : List α)
    (ready : Ready r base done s) (active : owner ∈ done) (distinct : (done ++ row).Nodup)
    (eligible : ∀ v ∈ row, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner)
    (before : TreeSupport r s.tree) (out : CountedChildren α)
    (executed : runCountedChildren succ r owner lvl track s sizes row = some out) :
    TreeSupport r out.body.state.tree := by
  induction row generalizing done s sizes out with
  | nil =>
    cases executed
    exact before
  | cons v rest ih =>
    have split : done ++ (v::rest) = (done ++ [v]) ++ rest := by simp
    have consistent : ((done ++ [v]) ++ rest).Nodup := split ▸ distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp consistent).1).2.2 v seen v (by simp) rfl
    obtain ⟨first,emitted,info⟩ := emit_child succ r base done s owner v lvl ready active fresh (eligible v (by simp))
    have firstSupported := emit_supported succ r owner v lvl s first emitted ready.tree
      (fun eq => fresh (eq.symm ▸ ready.rootWritten)) before
    let observed := countEmission track r v s.tree first.state.tree sizes
    have validTail (w : α) (member : w ∈ rest) :
        first.state.tree.present w = true ∨ w ∈ bucket first.state.queues.here owner := by
      rcases eligible w (List.mem_cons_of_mem v member) with present | queued
      · exact Or.inl (info.preserve w present)
      · exact Or.inr (by simpa only [bucket,info.bucketFrame] using queued)
    simp only [runCountedChildren,emitted] at executed
    change (runCountedChildren succ r owner lvl track first.state observed.1 rest >>= _) = _ at executed
    cases ran : runCountedChildren succ r owner lvl track first.state observed.1 rest with
    | none => simp [ran] at executed
    | some tail =>
      have shape : (⟨combine first tail.body,tail.sizes,observed.2+tail.countUnits⟩ : CountedChildren α) = out := by
        simpa [ran] using executed
      rw [←shape]
      exact ih (done ++ [v]) first.state observed.1 info.ready (List.mem_append_left _ active)
        consistent validTail firstSupported tail ran

theorem pending_indexed_supported (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (base : Numbering α) (done : List α) (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (marked : Marked old.queues) (sizes : α → Nat) (row : List α)
    (ready : Ready r base done old) (active : owner ∈ done) (distinct : (done ++ row).Nodup)
    (eligible : ∀ v ∈ row, old.tree.present v = true ∨ v ∈ bucket old.queues.here owner)
    (before : TreeSupport r s.tree) (out : CountedChildren α)
    (executed : runCountedChildren succ r owner lvl track old sizes row = some out) :
    ∃ run, pendingIndexed succ r owner lvl track s sizes row = some run ∧
      Matches run out.body ∧ TreeSupport r run.body.tree := by
  have oldSupport : TreeSupport r old.tree := model.tree ▸ before
  have supported := counted_children_supported succ r owner lvl track base done old sizes row
    ready active distinct eligible oldSupport out executed
  obtain ⟨run,ran,matched,_⟩ := pending_refines succ r owner lvl track s old model marked sizes row out executed
  refine ⟨run,ran,matched,?_⟩
  rw [matched.model.tree]
  exact supported

end DynamicLexBFS.OrdinaryBFSEmissionStorage
