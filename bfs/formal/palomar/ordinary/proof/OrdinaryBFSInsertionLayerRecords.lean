module
public import OrdinaryBFSInsertionActiveSpace
public import OrdinaryBFSInsertionOwnerRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Sum the live components during each certified range,
especially where a retained pending buffer overlaps a successor scan.
Boundary writes and each subsequent pop use the last certified body of
the same range. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLayerRecords
open OrdinaryBFSInsertionOwnerRecords OrdinaryBFSInsertionPeak OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSInsertionFirstSweepSpace OrdinaryBFSInsertionSecondSweepSpace
open OrdinaryBFSInsertionActiveSpace OrdinaryBFSInsertionSuffixSpace OrdinaryBFSInsertionBoundaryCapacity
open OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedEmission OrdinaryBFSIndexedLevelExit
open OrdinaryBFSIndexedInsertionQueues OrdinaryBFSInsertionBounds OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep
open OrdinaryBFSIndexedActiveInsertion OrdinaryBFSIndexedInsertionRuns OrdinaryBFSPostTailRows
open OrdinaryBFSBoundaryEdits (popSteps)
open OrdinaryBFSGraphEdit
variable {α : Type} [DecidableEq α]

def BoundaryRecords (graph : GraphIndex α) (ends : Array Nat) (newNode : Bool) (depth n m : Nat)
    (out : Layer α) : Prop :=
  let body := out.run.body
  let updated := (writeIndexed ends newNode (depth+1) (body.numbering.next-1)).1
  AtBody graph ends n m 0 body ∧
    AtBody graph updated n m 0 body ∧ (∀ k, AtBody graph (popSteps k updated).1 n m 0 body) ∧
    AtBody graph out.boundary.exit.ends n m 0 body ∧ ends.size+updated.size ≤ 2*n

omit [DecidableEq α] in
theorem boundary_records (graph : GraphIndex α) (ends : Array Nat) (newNode : Bool) (depth n m : Nat)
    (resident : Resident graph ends n m) (s : IndexedBody α) (out : Layer α)
    (fit : BodyFits n out.run.body) (boundary : LayerEndsFit n ends newNode depth s out) :
    BoundaryRecords graph ends newNode depth n m out := by
  let updated := (writeIndexed ends newNode (depth+1) (out.run.body.numbering.next-1)).1
  have counted (array : Array Nat) (bound : array.size ≤ n) : AtBody graph array n m 0 out.run.body :=
    body_records graph array n m 0 ⟨resident.forward,resident.backward,bound⟩ (Nat.zero_le _) _ fit
  obtain ⟨_,written,returned,popped⟩ := boundary
  exact ⟨counted ends resident.boundary,counted updated written,fun k => counted _ (popped k),
    counted _ returned,by have cap := resident.boundary; omega⟩

def RotationRecords (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) (s : IndexedBody α) : Prop :=
  AtBody graph ends n m 0 s ∧ AtBody graph ends n m 0 (rotateBody s) ∧ RotationFits n s.queues

theorem rotation_records (graph : GraphIndex α) (ends : Array Nat) (n m : Nat) (resident : Resident graph ends n m)
    (s : IndexedBody α) (body : BodyFits n s) (fit : RotationFits n s.queues) : RotationRecords graph ends n m s := by
  have rotated : BodyFits n (rotateBody s) := ⟨body.links,body.forward,body.reverse,fit.2.1⟩
  exact ⟨body_records graph ends n m 0 resident (Nat.zero_le _) s body,
    body_records graph ends n m 0 resident (Nat.zero_le _) _ rotated,fit⟩

def FirstRecords (succ : α → List α) (r x y : α) (c : Certificate α) (target n m : Nat)
    (graph : GraphIndex α) (w : Window) (out : FirstLayer α) : Prop :=
  let cached := fromState c.view 1
  let seed : IndexedBody α := ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩
  let rank := c.view.order.idxOf x+1
  let sizes := afterSizes c.sizes x (VirtualTree.parent r c.tree y)
  ∃ lead moved remainder,
    RangeRecords succ r (target-1) false graph c.ends n m (rank-w.first) (w.first-1) seed c.sizes lead ∧
    lead.numbering.read rank = some x ∧ OwnerRecords succ r x target false graph c.ends n m lead c.sizes moved ∧
    RangeRecords succ r (target-1) false graph c.ends n m (w.last-rank) rank moved.body sizes remainder ∧
    remainder = out.run.body

theorem first_records (succ : α → List α) (r x y : α) (c : Certificate α) (target n m : Nat)
    (graph : GraphIndex α) (resident : Resident graph c.ends n m) (w : Window) (out : FirstLayer α)
    (trace : FirstSweepFits succ r x y c target n w out) : FirstRecords succ r x y c target n m graph w out ∧ BodyFits n out.run.body := by
  obtain ⟨lead,moved,remainder,_,first,read,_,owner,_,last,body⟩ := trace
  exact ⟨⟨lead.body,moved,remainder.body,range_records succ r (target-1) false graph c.ends n m _ _ resident _ _ _ first,
    read,owner_records succ r x target false graph c.ends n m resident _ _ _ owner,
    range_records succ r (target-1) false graph c.ends n m _ _ resident _ _ _ last,body⟩,
    body ▸ range_last_fits succ r (target-1) n false _ _ _ _ _ last⟩

def SecondRecords (succ : α → List α) (r y : α) (target n m previous last : Nat)
    (graph : GraphIndex α) (ends : Array Nat) (idx : IndexedBody α) (sizes : α → Nat) (out : Run α) : Prop :=
  ∃ rank lead head tail,
    idx.numbering.index y = some rank ∧
    RangeRecords succ r target false graph ends n m (rank-(previous+1)) previous idx sizes lead ∧
    lead.numbering.read rank = some y ∧ OwnerRecords succ r y (target+1) true graph ends n m lead sizes head ∧
    RangeRecords succ r target true graph ends n m (last-rank) rank head.body head.sizes tail ∧ tail = out.body

theorem second_records (succ : α → List α) (r y : α) (target n m previous last : Nat)
    (graph : GraphIndex α) (ends : Array Nat) (resident : Resident graph ends n m)
    (idx : IndexedBody α) (sizes : α → Nat) (out : Run α) (trace : SecondSweepFits succ r y target n previous last idx sizes out) :
    SecondRecords succ r y target n m previous last graph ends idx sizes out ∧ BodyFits n out.body := by
  obtain ⟨rank,lead,head,tail,index,_,first,read,_,owner,_,lastTrace,body⟩ := trace
  exact ⟨⟨rank,lead.body,head,tail.body,index,range_records succ r target false graph ends n m _ _ resident _ _ _ first,
    read,owner_records succ r y (target+1) true graph ends n m resident _ _ _ owner,
    range_records succ r target true graph ends n m _ _ resident _ _ _ lastTrace,body⟩,
    body ▸ range_last_fits succ r target n true _ _ _ _ _ lastTrace⟩

inductive SuffixRecords (succ : α → List α) (r : α) (graph : GraphIndex α) (newNode : Bool) (n m : Nat) :
    Nat → Nat → Nat → Nat → Array Nat → IndexedBody α → (α → Nat) → IndexedBody α → Prop where
  | stop {fuel first last depth ends s sizes out}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (range : RangeRecords succ r depth true graph ends n m (last+1-first) (first-1) s sizes out.run.body)
      (boundaries : BoundaryRecords graph ends newNode depth n m out)
      (finished : out.boundary.exit.action ≠ .keepGoing) :
      SuffixRecords succ r graph newNode n m (fuel+1) first last depth ends s sizes out.run.body
  | next {fuel first last depth ends s sizes out final}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (range : RangeRecords succ r depth true graph ends n m (last+1-first) (first-1) s sizes out.run.body)
      (boundaries : BoundaryRecords graph ends newNode depth n m out)
      (continues : out.boundary.exit.action = .keepGoing)
      (rotation : RotationRecords graph out.boundary.exit.ends n m out.run.body)
      (later : SuffixRecords succ r graph newNode n m fuel out.boundary.exit.first out.boundary.exit.last
        out.boundary.exit.depth out.boundary.exit.ends (rotateBody out.run.body) out.run.sizes final) :
      SuffixRecords succ r graph newNode n m (fuel+1) first last depth ends s sizes final

theorem suffix_records (succ : α → List α) (r : α) (graph : GraphIndex α) (newNode : Bool) (n m : Nat)
    (forward : TableFits graph.successor n m) (backward : TableFits graph.predecessor n m)
    (fuel first last depth : Nat) (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) (out : IndexedBody α)
    (trace : SuffixStorage succ r newNode n fuel first last depth ends s sizes out) :
    SuffixRecords succ r graph newNode n m fuel first last depth ends s sizes out := by
  induction trace with
  | stop ran fit finished =>
    have resident : Resident graph _ n m := ⟨forward,backward,fit.1⟩
    have numbers := range_last_fits succ r _ n true _ _ _ _ _ fit.2.1
    exact .stop ran (range_records succ r _ true graph _ n m _ _ resident _ _ _ fit.2.1)
      (boundary_records graph _ newNode _ n m resident _ _ numbers fit.2.2) finished
  | next ran fit continues rotation _ ih =>
    have resident : Resident graph _ n m := ⟨forward,backward,fit.1⟩
    have after : Resident graph _ n m := ⟨forward,backward,fit.2.2.2.2.1⟩
    have body := range_last_fits succ r _ n true _ _ _ _ _ fit.2.1
    exact .next ran (range_records succ r _ true graph _ n m _ _ resident _ _ _ fit.2.1)
      (boundary_records graph _ newNode _ n m resident _ _ body fit.2.2) continues
      (rotation_records graph _ n m after _ body rotation) ih

end DynamicLexBFS.OrdinaryBFSInsertionLayerRecords
