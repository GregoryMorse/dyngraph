module
public import OrdinaryBFSMixedChildren
public import OrdinaryBFSCountedParent

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The counted dispatcher consumes the live linked row and
the current pending bucket. Its fast branch emits a quiet block, and
its slow branch scans exactly the eligible children in written order. -/
namespace DynamicLexBFS.OrdinaryBFSMixedParent
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
open OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain OrdinaryBFSCountedParent OrdinaryBFSRowCounts
open OrdinaryBFSMixedChildren
variable {α : Type} [DecidableEq α]

theorem counted_mixed_parent (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done row : List α) (s : State α) (sizes : α → Nat)
    (ready : Ready r base done s) (active : owner ∈ done) (ownerRoot : owner ≠ r)
    (ownerLevel : (s.tree.level owner).getD 0+1 = lvl)
    (real : ChildRow r s.tree owner row) (counts : Correct r s.tree sizes)
    (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (aligned : fast s owner row → Aligned s.numbering row)
    (modes : ∀ v ∈ row ++ bucket s.queues.here owner, Mode r owner v lvl s) :
    let entries := row ++ bucket s.queues.here owner
    ∃ out, runCountedParent succ r owner lvl s sizes = some out ∧
      runLiveParent succ r owner lvl s (sizes owner) = some out.cursor ∧
      Ready r base (done ++ entries) out.cursor.body.state ∧
      Correct r out.cursor.body.state.tree out.sizes ∧
      (∀ v ∈ entries, VirtualTree.parent r out.cursor.body.state.tree v = some owner ∧
        out.cursor.body.state.tree.level v = some lvl) ∧
      Writes succ r lvl base done entries (scanList s owner entries) s out.cursor.body.state ∧
      out.cursor.body.adjacencyVisits = ((scanList s owner entries).map (fun v => (succ v).length)).sum ∧
      out.cursor.linkReads = guardReads s owner (sizes owner) + (if fast s owner row then 0 else row.length+1) ∧
      out.countUnits ≤ 1+9*(bucket s.queues.here owner).length := by
  let entries := row ++ bucket s.queues.here owner
  obtain ⟨out,executed,live,post,newSizes,budget,_⟩ := counted_parent succ r base done s owner lvl row sizes
    ready active real counts distinct aligned
  have size := correct_read r s.tree sizes owner row ready.tree counts real
  obtain ⟨plain,reference,refined⟩ :=
    live_refines succ r base done s owner lvl row (sizes owner) ready active real size distinct
  have same := Option.some.inj (refined.symm.trans live)
  have plainRun : runParent succ r owner lvl s row = some out.cursor.body :=
    congrArg CursorResult.body same ▸ reference
  have linkReads := (congrArg CursorResult.linkReads same).symm
  suffices result :
      (∀ v ∈ entries, VirtualTree.parent r out.cursor.body.state.tree v = some owner ∧
        out.cursor.body.state.tree.level v = some lvl) ∧
      Writes succ r lvl base done entries (scanList s owner entries) s out.cursor.body.state ∧
      out.cursor.body.adjacencyVisits = ((scanList s owner entries).map (fun v => (succ v).length)).sum by
    exact ⟨out,executed,live,post,newSizes,result.1,result.2.1,result.2.2,linkReads,budget⟩
  by_cases quick : fast s owner row
  · have fastBody : out.cursor.body = ⟨{s with numbering := advance s.numbering row.length},0,0,0⟩ := by
      simpa [runParent,quick] using plainRun.symm
    have noScan (v : α) (mem : v ∈ entries) :
        VirtualTree.parent r s.tree v = some owner ∧ s.tree.level v = some lvl ∧
          ¬(v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true) := by
      cases modes v mem with
      | scan _ enabled => exact False.elim (enabled quick.1)
      | retain parent depth unoffered unmonitored => exact ⟨parent,depth,by simp [unoffered,unmonitored]⟩
    have quiet : scanList s owner entries = [] := by
      cases shape : scanList s owner entries with
      | nil => rfl
      | cons v vs =>
        have appears : v ∈ scanList s owner entries := by rw [shape]; simp
        obtain ⟨mem,scans⟩ := List.mem_filter.mp appears
        exact False.elim ((noScan v mem).2.2 (of_decide_eq_true scans))
    have clean : entries = row := by simp [entries,bucket,quick.1]
    refine ⟨?_,?_,?_⟩
    · intro v mem
      rw [fastBody]
      exact ⟨(noScan v mem).1,(noScan v mem).2.1⟩
    · change Writes succ r lvl base done entries (scanList s owner entries) s out.cursor.body.state
      rw [quiet,clean,fastBody]
      have stays := emit_aligned s.numbering row (aligned quick)
      simpa only [List.append_nil] using
        (Writes.quiet (succ := succ) (r := r) (lvl := lvl) (base := base)
          (done := done) (row := row) (s := s) (m := {s with numbering := advance s.numbering row.length})
          rfl rfl stays.symm (.empty _ _))
    · change out.cursor.body.adjacencyVisits = ((scanList s owner entries).map (fun v => (succ v).length)).sum
      simp [quiet,fastBody]
  · have slowRun : runChildren succ r owner lvl s entries = some out.cursor.body := by
      simpa only [runParent,ite_eq_right quick,entries] using plainRun
    exact mixed_children succ r owner lvl base done entries s out.cursor.body ready
      active ownerRoot ownerLevel distinct modes slowRun

end DynamicLexBFS.OrdinaryBFSMixedParent
