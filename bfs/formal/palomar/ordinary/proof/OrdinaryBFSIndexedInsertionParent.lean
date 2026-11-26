module
public import OrdinaryBFSIndexedInsertionRuns
public import OrdinaryBFSCountedParent

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25 and BFS:revised:accounting. A parent visit first reads the
stored size and tests the indexed fast guard. The slow path reads the
linked children and the original owner's pending bucket. The fixed
allowance of 32 covers dispatch, including the size, head, and numbering
lookups, the skip's counter write, and the slow path's setup and joins. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSCountedChildren
open OrdinaryBFSParentBody OrdinaryBFSInsertionQueues OrdinaryBFSParentEntry
open OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSCountedParent
open OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop
open OrdinaryBFSIndexedInsertionQueues
variable {α : Type} [DecidableEq α]

def joinRuns (a b : Run α) (extra : Nat) : Run α :=
  {b with
    parents := a.parents+b.parents
    children := a.children+b.children
    adjacency := a.adjacency+b.adjacency
    units := a.units+b.units+extra}

omit [DecidableEq α] in
theorem join_matches (a b : Run α) (first last : Result α) (extra : Nat)
    (hfirst : Matches a first) (hlast : Matches b last) : Matches (joinRuns a b extra) (combine first last) :=
  ⟨hlast.model,hlast.marked,by simp only [joinRuns,combine,hfirst.children,hlast.children],
    by simp only [joinRuns,combine,hfirst.adjacency,hlast.adjacency]⟩

def indexedFast (r : α) (s : IndexedBody α) (owner : α) (count : Nat) : Prop :=
  s.queues.here.present owner = false ∧
    (count = 0 ∨ (firstChild r s.tree owner).bind s.numbering.index = some s.numbering.next)

instance (r : α) (s : IndexedBody α) (owner : α) (count : Nat) : Decidable (indexedFast r s owner count) := by
  unfold indexedFast
  infer_instance

theorem indexed_fast_iff (r : α) (s : IndexedBody α) (old : State α) (owner : α) (count : Nat)
    (model : BodyMatch s old) : indexedFast r s owner count ↔ liveFast r old owner count := by
  have presence : s.queues.here.present owner = false ↔ old.queues.here owner = none := by
    rw [model.queues.here.present owner]
    cases old.queues.here owner <;> simp
  simp only [indexedFast,liveFast,presence,model.tree,model.numbering]

def parentIndexed (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool) (s : IndexedBody α)
    (sizes : α → Nat) (count : Nat) : Option (Run α) :=
  if indexedFast r s owner count then
    some {empty {s with numbering := advance s.numbering count} sizes 32 with parents := 1}
  else do
    let children ← walkIndexed succ r owner lvl sizes count s (OwnedChildLists.sentinel owner)
    let row ← OrdinaryBFSIndexedCandidateRows.read s.queues.here.table owner
    let pending ← pendingIndexed succ r owner lvl track children.body sizes row.1
    return {joinRuns children pending (32+row.2) with parents := 1}

theorem parent_fast_refines (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool) (s : IndexedBody α)
    (old : State α) (model : BodyMatch s old) (marked : Marked old.queues) (sizes : α → Nat) (count : Nat)
    (quick : liveFast r old owner count) :
    ∃ run, parentIndexed succ r owner lvl track s sizes count = some run ∧
      Matches run ⟨{old with numbering := advance old.numbering count},0,0,0⟩ ∧
      run.sizes = sizes ∧ run.parents = 1 ∧ run.units ≤ 81*run.children+48*run.adjacency+43 ∧
      Pays s.queues run.body.queues run.units := by
  have guard := (indexed_fast_iff r s old owner count model).mpr quick
  let fastRun := {empty {s with numbering := advance s.numbering count} sizes 32 with parents := 1}
  refine ⟨fastRun,by simp only [parentIndexed,ite_eq_left guard,fastRun],?_,rfl,rfl,?_,pays_same _ _⟩
  · exact ⟨⟨model.tree,congrArg (fun n => advance n count) model.numbering,model.queues⟩,marked,rfl,rfl⟩
  · change 32 ≤ 81*0+48*0+43
    decide

theorem parent_slow_refines (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool) (s : IndexedBody α)
    (old : State α) (model : BodyMatch s old) (marked : Marked old.queues) (sizes : α → Nat) (count : Nat)
    (slow : ¬liveFast r old owner count) (linked : CursorResult α) (queued : CountedChildren α)
    (linkRun : walkLinks succ r owner lvl count old (OwnedChildLists.sentinel owner) = some linked)
    (queueRun : runCountedChildren succ r owner lvl track linked.body.state sizes (bucket old.queues.here owner) = some queued) :
    ∃ run, parentIndexed succ r owner lvl track s sizes count = some run ∧
      Matches run (combine linked.body queued.body) ∧
      run.sizes = queued.sizes ∧ run.parents = 1 ∧ run.units ≤ 81*run.children+48*run.adjacency+43 ∧
      Pays s.queues run.body.queues run.units := by
  have guard : ¬indexedFast r s owner count := fun yes => slow ((indexed_fast_iff r s old owner count model).mp yes)
  let items := bucket old.queues.here owner
  have row := OrdinaryBFSInsertionRowIndex.row_lookup s.queues.here old.queues.here owner model.queues.here
  obtain ⟨a,ranA,matchA,_,_,_,unitsA,payA⟩ :=
    walk_refines succ r owner lvl sizes count s old model marked (OwnedChildLists.sentinel owner) linked linkRun
  obtain ⟨b,ranB,matchB,sameSizes,_,length,unitsB,payB⟩ :=
    pending_refines succ r owner lvl track a.body linked.body.state matchA.model matchA.marked sizes items queued queueRun
  refine ⟨{joinRuns a b (32+(items.length+2)) with parents := 1},?_,?_,sameSizes,rfl,?_,?_⟩
  · simp [parentIndexed,ite_eq_right guard,row,ranA,ranB,items]
  · have agreement := join_matches a b linked.body queued.body (32+(items.length+2)) matchA matchB
    exact ⟨agreement.model,agreement.marked,agreement.children,agreement.adjacency⟩
  · change a.units+b.units+(32+(items.length+2)) ≤ 81*(a.children+b.children)+48*(a.adjacency+b.adjacency)+43
    omega
  · exact pays_join payA payB (Nat.le_add_right _ _)

theorem live_parent_refines (succ : α → List α) (r owner : α) (lvl : Nat) (s : IndexedBody α)
    (old : State α) (model : BodyMatch s old) (marked : Marked old.queues) (sizes : α → Nat) (count : Nat)
    (out : CursorResult α) (executed : runLiveParent succ r owner lvl old count = some out) :
    ∃ run, parentIndexed succ r owner lvl false s sizes count = some run ∧
      Matches run out.body ∧ run.sizes = sizes ∧ run.parents = 1 ∧ run.units ≤ 81*run.children+48*run.adjacency+43 ∧
      Pays s.queues run.body.queues run.units := by
  by_cases quick : liveFast r old owner count
  · have shape : (⟨⟨{old with numbering := advance old.numbering count},0,0,0⟩,guardReads old owner count⟩ : CursorResult α) = out := by
      simpa only [runLiveParent,ite_eq_left quick,Option.some.injEq] using executed
    subst out
    exact parent_fast_refines succ r owner lvl false s old model marked sizes count quick
  · cases linked : walkLinks succ r owner lvl count old (OwnedChildLists.sentinel owner) with
    | none => simp [runLiveParent,ite_eq_right quick,linked] at executed
    | some a =>
      cases queued : runChildren succ r owner lvl a.body.state (bucket old.queues.here owner) with
      | none => simp [runLiveParent,ite_eq_right quick,linked,queued] at executed
      | some b =>
        have shape : (⟨combine a.body b,guardReads old owner count+a.linkReads⟩ : CursorResult α) = out := by
          simpa [runLiveParent,ite_eq_right quick,linked,queued] using executed
        subst out
        have pending := uncounted_children succ r owner lvl a.body.state sizes (bucket old.queues.here owner) b queued
        exact parent_slow_refines succ r owner lvl false s old model marked sizes count quick a ⟨b,sizes,0⟩ linked pending

theorem counted_parent_refines (succ : α → List α) (r owner : α) (lvl : Nat) (s : IndexedBody α)
    (old : State α) (model : BodyMatch s old) (marked : Marked old.queues) (sizes : α → Nat)
    (out : CountedCursor α) (executed : runCountedParent succ r owner lvl old sizes = some out) :
    ∃ run, parentIndexed succ r owner lvl true s sizes (sizes owner) = some run ∧
      Matches run out.cursor.body ∧ run.sizes = out.sizes ∧ run.parents = 1 ∧ run.units ≤ 81*run.children+48*run.adjacency+43 ∧
      Pays s.queues run.body.queues run.units := by
  let count := sizes owner
  by_cases quick : liveFast r old owner count
  · change liveFast r old owner (sizes owner) at quick
    have shape : (⟨⟨⟨{old with numbering := advance old.numbering count},0,0,0⟩,guardReads old owner count⟩,sizes,1⟩ : CountedCursor α) = out := by
      simpa only [runCountedParent,ite_eq_left quick,Option.some.injEq] using executed
    subst out
    exact parent_fast_refines succ r owner lvl true s old model marked sizes count quick
  · cases linked : walkLinks succ r owner lvl count old (OwnedChildLists.sentinel owner) with
    | none => simp [runCountedParent,ite_eq_right quick,linked,count] at executed
    | some a =>
      cases queued : runCountedChildren succ r owner lvl true a.body.state sizes (bucket old.queues.here owner) with
      | none => simp [runCountedParent,ite_eq_right quick,linked,queued,count] at executed
      | some b =>
        have shape : (⟨⟨combine a.body b.body,guardReads old owner count+a.linkReads⟩,b.sizes,1+b.countUnits⟩ : CountedCursor α) = out := by
          simpa [runCountedParent,ite_eq_right quick,linked,queued,count] using executed
        subst out
        exact parent_slow_refines succ r owner lvl true s old model marked sizes count quick a b linked queued

end DynamicLexBFS.OrdinaryBFSIndexedInsertionParent
