module
public import OrdinaryBFSInsertionBeforeTailSpace
public import OrdinaryBFSInsertionAfterTailSpace
public import OrdinaryBFSInsertionBoundaryCapacity

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Combine the real prefix range, the distinguished tail
dispatch, the count update, and the rest of the first insertion sweep. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstSweepSpace
open OrdinaryBFSInsertionBeforeTailSpace OrdinaryBFSInsertionAfterTailSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSInsertionOwnerSpace
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSState OrdinaryBFSMixedStep OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerTree
open OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerMetric OrdinaryBFSPreTail OrdinaryBFSPreTailLoop
open OrdinaryBFSParentEntry OrdinaryBFSParentLoop OrdinaryBFSVirtualTreeStorage OrdinaryBFSPostTail
open OrdinaryBFSAfterTailCut OrdinaryBFSRemainingLayer OrdinaryBFSPostTailRows OrdinaryBFSInitialTailRun
open OrdinaryBFSInsertionQueues OrdinaryBFSRowCounts
open OrdinaryBFSDeletionCost (storedWindow stored_window)
variable {α : Type} [DecidableEq α]

def FirstSweepFits (succ : α → List α) (r x y : α) (c : Certificate α) (target n : Nat)
    (w : Window) (out : FirstLayer α) : Prop :=
  let cached := fromState c.view 1
  let seed : IndexedBody α := ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩
  let rank := c.view.order.idxOf x+1
  let sizes := afterSizes c.sizes x (VirtualTree.parent r c.tree y)
  ∃ lead moved remainder,
    rangeIndexed succ r (target-1) false (rank-w.first) (w.first-1) seed c.sizes = some lead ∧
    RangeStates succ r (target-1) n false (rank-w.first) (w.first-1) seed c.sizes lead.body ∧
    lead.body.numbering.read rank = some x ∧
    parentIndexed succ r x target false lead.body c.sizes (c.sizes x) = some moved ∧
    OwnerFits succ r x target n false lead.body c.sizes moved ∧
    rangeIndexed succ r (target-1) false (w.last-rank) rank moved.body sizes = some remainder ∧
    RangeStates succ r (target-1) n false (w.last-rank) rank moved.body sizes remainder.body ∧
    remainder.body = out.run.body

theorem first_sweep_storage (E : α → α → Bool) (succ : α → List α) (r x y : α)
    (c : Certificate α) (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (target : Nat) (w : Window) (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (read : window c.view r x target = some w) :
    ∃ out, firstIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target = some out ∧
      FirstSweepFits succ r x y c target vertices.length w out ∧ TreeSupport r out.run.body.tree := by
  let old := c.view
  let cached := fromState old 1
  let seed : IndexedBody α := ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩
  let start := startBody old c.tree w.write x y
  let rank := old.order.idxOf x+1
  let i := w.first-1
  let fuel := old.order.idxOf x-i
  have setup : BodyMatch seed start := ⟨rfl,rfl,(start_refines x y).1⟩
  obtain ⟨lead,prior,leadRan,leadReady,tailCut,unchanged,tailRead,_,_⟩ :=
    run_to_tail E succ r old valid.view c.tree valid.linked.model (linked_presence r old c.tree valid.linked)
      c.sizes valid.linked.rows valid.cached x y target w begins read
  obtain ⟨other,moved,done,otherRan,_,moveRan,post,_,frame,_⟩ :=
    run_post_tail_trace E succ r old valid.view c.tree valid.linked c.sizes valid.cached x y target w begins read
  have same := Option.some.inj (otherRan.symm.trans leadRan)
  subst other
  obtain ⟨box,interval,targetEq,positive,lower,upper,within,write,span⟩ := active_window E r old valid.view x y target begins
  have equal := Option.some.inj (interval.symm.trans read)
  subst box
  have parentDepth : target-1 = old.level x := by omega
  have early : i+fuel = old.order.idxOf x := by dsimp [i,fuel]; omega
  have startReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (old.order.take w.last) start := by
    simpa only [start,write] using start_ready E r old c.tree valid.view valid.linked.model
      (linked_presence r old c.tree valid.linked) w.last (by omega) within x y
  have parentRange (j : Nat) (before : i ≤ j) (after : j < i+fuel) :
      j < old.order.length ∧ old.level (Relabel.position old.order r j) = old.level x ∧
        start.queues.here (Relabel.position old.order r j) = none := by
    have earlier : j < old.order.idxOf x := early ▸ after
    have inside : j < old.order.length := by omega
    have low : w.first ≤ j+1 := by dsimp [i] at before; omega
    have different : Relabel.position old.order r j ≠ x := by
      intro same
      have atJ := ActualDistances.position_index old.order r valid.view.view.bfs.2.1 j inside
      rw [same] at atJ
      omega
    exact ⟨inside,(span j inside).mp ⟨low,by omega⟩,by
      simp [start,startBody,OrdinaryBFSInsertionQueues.start,setRow,different]⟩
  obtain ⟨before,beforeRan,beforeTrace,beforeTree⟩ :=
    before_tail_states E succ r old valid.view vertices all w.write (old.level x) c.sizes fuel i start _ startReady
      (first_cut E r old valid.view x y target w begins read) rfl rfl valid.linked.rows valid.cached parentRange seed setup sparse
  obtain ⟨check,leadIndexed,leadMatch,_⟩ :=
    live_range_refines succ r (old.level x) c.sizes fuel i seed start setup startReady.marked lead leadRan
  have exactLead : check = before := Option.some.inj (leadIndexed.symm.trans beforeRan)
  subst check
  have physical : ChildRow r lead.body.state.tree x (old.children x) := unchanged.tree.symm ▸ valid.linked.rows x
  have correct : Correct r lead.body.state.tree c.sizes := fun p =>
    ⟨old.children p,unchanged.tree.symm ▸ valid.linked.rows p,valid.cached p⟩
  have pending : lead.body.state.queues.here x = some [y] := by simp [unchanged.queues,startBody,OrdinaryBFSInsertionQueues.start,setRow]
  have row : bucket lead.body.state.queues.here x = [y] := by simp [bucket,pending]
  have unique : (prior ++ (old.children x ++ bucket lead.body.state.queues.here x)).Nodup := by
    rw [row]
    exact tail_row_distinct E r old valid.view x y target w prior begins read leadReady.written.unique tailCut
  have active : x ∈ prior := (tailCut x).mpr ⟨(active_bounds old x y target begins).1,Or.inl (Nat.le_refl _)⟩
  obtain ⟨head,reference,headRan,plainRan,headMatch,_,headSupport,_,headTrace⟩ :=
    owner_fits succ r x target false E old valid.view w.write prior vertices all rows before.body lead.body.state
      leadMatch.model leadReady (by rw [beforeTree]; exact sparse) active (old.children x) physical c.sizes correct unique
      (fun guard => by have noRow := guard.1; rw [pending] at noRow; cases noRow)
  have exactMove : reference = moved := Option.some.inj (plainRan.symm.trans moveRan)
  subst reference
  let nextSizes := afterSizes c.sizes x (old.parent y)
  have cachedSizes : ∀ p, nextSizes p = (afterRows old x y p).length := fun p =>
    size_formula E r old valid.view x y p target begins c.sizes valid.cached
  have editedRows := edit_rows E r old valid.view c.tree valid.linked x y target w begins read _ frame.edited post.ready.tree
  have after := initial_cut E r old valid.view c.tree x y target w done lead.body.state moved.body.state begins read post frame editedRows
  have parents (j : Nat) (before : rank ≤ j) (endIndex : j < rank+(w.last-rank)) :
      j < old.order.length ∧ j < w.last ∧ old.level (Relabel.position old.order r j) = old.level x := by
    have tail : w.first ≤ rank ∧ rank ≤ w.last := ⟨lower,upper⟩
    have inside : j < old.order.length := by omega
    exact ⟨inside,by omega,(span j inside).mp ⟨by omega,by omega⟩⟩
  obtain ⟨last,lastRan,lastTrace,lastSupport⟩ := remaining_states E succ r old valid.view vertices all rows nextSizes x y
    target w rank (w.last-rank) _ moved.body.state cachedSizes begins after (by dsimp [rank]; omega) parents
    head.body headMatch.model headSupport
  have leadFuel : rank-w.first = fuel := by dsimp [rank,fuel,i]; omega
  have atTail : before.body.numbering.read rank = some x := by rw [leadMatch.model.numbering]; exact tailRead
  have indexedWindow := (stored_window old c.ends valid.endpoints r x target).trans read
  have position : cached.index x = some rank := by
    change c.view.index x = some (c.view.order.idxOf x+1)
    simp [valid.view.index x,(active_bounds c.view x y target begins).1]
  have parent : VirtualTree.parent r c.tree y = old.parent y := congrArg (fun f : AuxFields.State α => f.parent y)
    (linked_fields E r old c.tree valid.view valid.linked)
  let out : FirstLayer α := ⟨joinRuns before (joinRuns head last 8) ((startIndexed x y).2+48),last.body.numbering.next-1⟩
  have firstRan : firstIndexed succ r c.tree cached c.sizes c.ends x y target = some out := by
    rw [←leadFuel,←parentDepth] at beforeRan
    simp [firstIndexed,indexedWindow,position,beforeRan,atTail,headRan,parent,lastRan,out,seed,nextSizes,i]
  rw [←leadFuel,←parentDepth] at beforeTrace beforeRan
  dsimp only [nextSizes] at lastRan lastTrace
  rw [←parent] at lastRan lastTrace
  exact ⟨out,firstRan,⟨before,head,last,beforeRan,beforeTrace,atTail,headRan,headTrace,lastRan,lastTrace,rfl⟩,lastSupport⟩

end DynamicLexBFS.OrdinaryBFSInsertionFirstSweepSpace
