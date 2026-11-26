module
public import OrdinaryBFSAfterTailCut

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. A later parent dispatches its current linked row with
the updated size. The fast branch advances the cursor and the slow
branch only rewrites the numbering for this row. -/
namespace DynamicLexBFS.OrdinaryBFSRemainingParent
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSInitialParent
open OrdinaryBFSAfterTailCut OrdinaryBFSNumberingSweep OrdinaryBFSPostTailRows OrdinaryBFSPostTailScan
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSInsertionQueues OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

theorem emit_keeps_early (s : Numbering α) (row : List α) (i : Nat) (lower : i < s.next) :
    (emit s row).read i = s.read i := by
  induction row generalizing s with
  | nil => rfl
  | cons v vs ih =>
    have beforeNext : i < (place s v).next := by change i < s.next+1; omega
    rw [emit,ih (place s v) beforeNext]
    simp [place,Nat.ne_of_lt lower]

theorem retained_level (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y owner v : α) (target : Nat) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (layer : old.level owner = old.level x) (child : v ∈ old.children owner)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target)) :
    s.tree.level v = some target := by
  obtain ⟨seen,_,depth⟩ := child_depth E r old h owner v child
  have targetDepth := (active_bounds old x y target begins).2.1
  have value := congrArg (fun f : AuxFields.State α => f.level v) fields
  have oldDepth : old.level v = target := by omega
  by_cases head : v = y
  · simpa [VirtualTree.fields,AuxFields.put,head] using value
  · simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,head,seen,oldDepth] using value

theorem dispatch (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (x y owner : α) (target write : Nat)
    (done : List α) (s : OrdinaryBFSParentBody.State α)
    (layer : old.level owner = old.level x) (seen : owner ∈ old.order) (different : owner ≠ x)
    (ready : Ready r (fromState old write) done s)
    (cut : CoveredPlus old x y (old.order.idxOf owner) done)
    (real : ChildRow r s.tree owner (afterRows old x y owner))
    (count : Nat) (size : count = (afterRows old x y owner).length)
    (empty : s.queues.here owner = none) (quiet : ∀ v ∈ afterRows old x y owner, s.queues.monitor v = false) :
    let row := afterRows old x y owner
    ∃ result, runLiveParent succ r owner target s count = some result ∧
      result.body.state = {s with numbering := emit s.numbering row} ∧
      Ready r (fromState old write) (done ++ row) result.body.state ∧
      CoveredPlus old x y (old.order.idxOf owner+1) (done ++ row) ∧
      result.body.adjacencyVisits = 0 ∧ result.body.treeUnits = 0 ∧
      result.body.childVisits = (if fast s owner row then 0 else row.length) ∧
      result.linkReads ≤ result.body.childVisits+2 := by
  let row := afterRows old x y owner
  have step := plus_step E r old h x y owner done different seen layer cut
  have known : owner ∈ done := (cut owner).mpr (Or.inr ⟨seen,Or.inl (by omega)⟩)
  have distinct : (done ++ row).Nodup := by
    refine List.nodup_append.mpr ⟨ready.written.unique,?_,?_⟩
    · simp only [row,later_row E r old h x y owner different,h.childLists]
      exact (h.view.bfs.2.1.filter _).filter _
    · intro v earlier w child same
      subst w
      exact step.1 v child earlier
  have pending : bucket s.queues.here owner = [] := by simp [bucket,empty]
  let next : OrdinaryBFSParentBody.State α := {s with numbering := emit s.numbering row}
  have silent : runChildren succ r owner target s row = some ⟨next,row.length,0,0⟩ :=
    quiet_children succ r owner target s row (fun v child => ⟨by simp [pending],quiet v child⟩)
  obtain ⟨walked,computed,checked⟩ := run_children succ r (fromState old write) done s owner target
    row ready known distinct (fun v child => Or.inl (child_row_present r s.tree ready.tree owner _ real v child))
  rw [silent] at computed
  cases computed
  let visits := if fast s owner row then 0 else row.length
  let expected : Result α := ⟨next,visits,0,0⟩
  have expectedRun : runParent succ r owner target s row = some expected := by
    by_cases quick : fast s owner row
    · have aligned := later_aligned E r old h x y owner write done s different seen layer cut ready.written quick
      rw [runParent,if_pos quick]
      simp [expected,visits,quick,next,emit_aligned s.numbering row aligned]
    · rw [runParent,if_neg quick,pending,List.append_nil]
      simpa [expected,visits,quick] using silent
  obtain ⟨out,projected,actual⟩ := live_refines succ r (fromState old write) done s owner target
    row count ready known real size (by simpa only [pending,List.append_nil] using distinct)
  rw [expectedRun] at projected
  cases projected
  refine ⟨_,actual,rfl,checked.ready,step.2,rfl,rfl,rfl,?_⟩
  have guard : guardReads s owner count ≤ 1 := by unfold guardReads; split <;> omega
  change guardReads s owner count + (if fast s owner row then 0 else row.length+1) ≤ visits+2
  unfold visits
  split <;> simp_all <;> omega

end DynamicLexBFS.OrdinaryBFSRemainingParent
