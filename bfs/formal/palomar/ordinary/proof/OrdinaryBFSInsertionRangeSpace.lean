module
public import OrdinaryBFSInsertionOwnerSpace
public import OrdinaryBFSRepeatSweep
public import OrdinaryBFSIndexedInsertionRange

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:37. The checked live sweep invariant supplies each
actual owner, linked row and pending bucket. Extend the resulting
capacity trace through the indexed range rather than a reconstructed
list of emitted vertices. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSLiveSweepRows OrdinaryBFSLiveSweepAlign OrdinaryBFSLiveSweepStep
open OrdinaryBFSDispatchEntry OrdinaryBFSCountedParent OrdinaryBFSRowCounts OrdinaryBFSFrontierPriority
open OrdinaryBFSParentBody OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSFastAlignment
variable {α : Type} [DecidableEq α]

inductive RangeStates (succ : α → List α) (r : α) (lvl n : Nat) (track : Bool) :
    Nat → Nat → IndexedBody α → (α → Nat) → IndexedBody α → Prop where
  | stop {i s sizes} : BodyFits n s → RangeStates succ r lvl n track 0 i s sizes s
  | visit {fuel i s sizes owner run out}
      (read : s.numbering.read (i+1) = some owner)
      (ran : parentIndexed succ r owner (lvl+1) track s sizes (sizes owner) = some run)
      (fits : OwnerFits succ r owner (lvl+1) n track s sizes run)
      (tail : RangeStates succ r lvl n track fuel (i+1) run.body run.sizes out) :
      RangeStates succ r lvl n track (fuel+1) i s sizes out

theorem live_range_states (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r old)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (x y : α) (lvl write i fuel : Nat) (done layer scans emitted : List α)
    (start current : State α) (sizes : α → Nat) (positive : 0 < lvl) (within : i+fuel ≤ layer.length)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl (done ++ layer) layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl (done ++ layer) layer emitted i start current)
    (ready : Ready r (fromState old write) ((done ++ layer) ++ emitted) current)
    (counts : Correct r current.tree sizes) (levels : ∀ p ∈ layer, current.tree.level p = some lvl)
    (s : IndexedBody α) (model : BodyMatch s current) (sparse : TreeSupport r s.tree) :
    ∃ run, rangeIndexed succ r lvl true fuel (done.length+i) s sizes = some run ∧
      RangeStates succ r lvl vertices.length true fuel (done.length+i) s sizes run.body ∧ TreeSupport r run.body.tree := by
  induction fuel generalizing i emitted current s sizes with
  | zero =>
    exact ⟨empty s sizes 1,rfl,.stop (body_fits E r old valid write _ vertices all s current model ready sparse),sparse⟩
  | succ fuel ih =>
    have inside : i < layer.length := by omega
    let p := Relabel.position layer r i
    have pMem : p ∈ layer := Relabel.position_mem layer r i inside
    have unique := (List.nodup_append.mp (List.nodup_append.mp ready.written.unique).1).2.1
    have rank : layer.idxOf p = i := ActualDistances.position_index layer r unique i inside
    have inBase : p ∈ done ++ layer := List.mem_append_right _ pMem
    have inWritten : done.length+i < ((done ++ layer) ++ emitted).length := by simp only [List.length_append]; omega
    have read := ready.written.readDone (done.length+i) inWritten
    have insideParent : done.length+i < (done ++ layer).length := by rw [List.length_append]; omega
    have ownerRead : s.numbering.read (done.length+i+1) = some p := by
      rw [model.numbering]
      rw [List.getElem?_append_left insideParent,
        List.getElem?_append_right (show done.length ≤ done.length+i by omega),Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem inside,←Relabel.position_eq layer r i inside] at read
      exact read
    let row := retained old p ((done ++ layer) ++ emitted)
    let entries := row ++ bucket current.queues.here p
    have physical := cut.rows p pMem (Nat.le_of_eq rank.symm)
    have away : p ≠ r := by
      intro root
      have source := (entry.owners p).mp pMem
      rw [root] at source
      have zero := source.2 0 .root
      omega
    have pairs := (dispatch_rows_valid E r old valid x y lvl i (done ++ layer) layer scans emitted
      start current p pMem rank away entry cut ready.written.unique).1
    have aligned := sweep_fast_alignment E r old valid x y lvl i write (done ++ layer) layer scans emitted start current
      p pMem rank entry cut ready.written
    obtain ⟨run,_,indexed,_,_,_,nextSparse,_,fit⟩ := owner_fits succ r p (lvl+1) true E old valid write
      ((done ++ layer) ++ emitted) vertices all rows s current model ready sparse (List.mem_append_left _ inBase)
      row physical sizes counts pairs aligned
    obtain ⟨first,executed,after,changed,levels',cut',_⟩ :=
      advance_owner E succ r old valid x y lvl i write (done ++ layer) layer scans emitted start current sizes p
        pMem rank positive entry cut ready counts levels
    obtain ⟨check,ranCheck,matched,sameSizes,_⟩ :=
      counted_parent_refines succ r p (lvl+1) s current model ready.marked sizes first executed
    have equal : check = run := Option.some.inj (ranCheck.symm.trans indexed)
    subst check
    have nextStored : Correct r first.cursor.body.state.tree run.sizes := sameSizes.symm ▸ changed
    obtain ⟨tail,ranTail,trace,returned⟩ := ih (i+1) (emitted ++ entries) first.cursor.body.state
      run.sizes (by omega) cut' after nextStored levels' run.body matched.model nextSparse
    rw [show done.length+(i+1) = done.length+i+1 by omega] at ranTail trace
    exact ⟨joinRuns run tail 8,by simp [rangeIndexed,ownerRead,indexed,ranTail],
      .visit ownerRead indexed fit trace,returned⟩

end DynamicLexBFS.OrdinaryBFSInsertionRangeSpace
