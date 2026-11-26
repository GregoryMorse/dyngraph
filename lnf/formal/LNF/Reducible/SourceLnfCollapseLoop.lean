module

public import LNF.Reducible.SourceLnfCollapseSets

public section

/-! Literal seed validation and entire collapse worklist/predecessor loops.
    Bool false means the source's early None return, retaining actual partial
    private mutations; true means normal completion. No valid body/oracle or
    final maintained-field certificate is a premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfValidateSeedsRun (heap : Heap) (intervals : Nat) (head : Int) : List Int → Bool → Prop where
  | done : SourceLnfValidateSeedsRun heap intervals head [] true
  | reject {seed : Int} {rest : List Int}
      (ancestor : sourceCallerAncestor heap intervals head seed = some false) :
      SourceLnfValidateSeedsRun heap intervals head (seed :: rest) false
  | advance {seed : Int} {rest : List Int} {accepted : Bool}
      (ancestor : sourceCallerAncestor heap intervals head seed = some true)
      (tail : SourceLnfValidateSeedsRun heap intervals head rest accepted) :
      SourceLnfValidateSeedsRun heap intervals head (seed :: rest) accepted

inductive SourceLnfPredScanRun (capture : SourceLnfClosureCapture) (head node : Int) (body work : Nat) :
    List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceLnfPredScanRun capture head node body work [] state state true
  | self {neighbor : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (same : neighbor = node) (tail : SourceLnfPredScanRun capture head node body work rest before after accepted) :
      SourceLnfPredScanRun capture head node body work (neighbor :: rest) before after accepted
  | backEdge {neighbor : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (different : neighbor ≠ node)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals neighbor node = some true)
      (tail : SourceLnfPredScanRun capture head node body work rest before after accepted) :
      SourceLnfPredScanRun capture head node body work (neighbor :: rest) before after accepted
  | reject {neighbor prime : Int} {rest : List Int} {before : OwnedHeap}
      (different : neighbor ≠ node)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals neighbor node = some false)
      (find : SourceLnfFindRun before.heap capture.overlay head neighbor prime)
      (ancestor : sourceCallerAncestor before.heap capture.overlay.intervals head prime = some false) :
      SourceLnfPredScanRun capture head node body work (neighbor :: rest) before before false
  | advance {neighbor prime : Int} {rest : List Int} {before middle after : OwnedHeap} {accepted : Bool}
      (different : neighbor ≠ node)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals neighbor node = some false)
      (find : SourceLnfFindRun before.heap capture.overlay head neighbor prime)
      (ancestor : sourceCallerAncestor before.heap capture.overlay.intervals head prime = some true)
      (enqueue : SourceLnfEnqueueRun capture.overlay body work prime head before middle)
      (tail : SourceLnfPredScanRun capture head node body work rest middle after accepted) :
      SourceLnfPredScanRun capture head node body work (neighbor :: rest) before after accepted

theorem sourceLnfPredScanRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {head node : Int} {body work : Nat} {neighbors : List Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (fresh : origin work = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfPredScanRun capture head node body work neighbors before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | self same tail ih => exact ih memory oldFrame
  | backEdge different back tail ih => exact ih memory oldFrame
  | reject => exact ⟨oldFrame, memory⟩
  | advance different back find ancestor enqueue tail ih =>
    have first := sourceLnfEnqueueRun_protect memory fresh oldFrame enqueue
    exact ih first.2 first.1

inductive SourceLnfCollapseLoopRun (capture : SourceLnfClosureCapture) (head : Int) (body work : Nat) :
    OwnedHeap → OwnedHeap → Bool → Prop where
  | done {state : OwnedHeap} (empty : deletionSetLength state.heap work = some 0) :
      SourceLnfCollapseLoopRun capture head body work state state true
  | reject {before popped after : OwnedHeap} {added : Heap} {size : Nat} {node : Int}
      {receiver : Value} {neighbors : List Int}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (read : readSubscript added (.reference capture.pred) (.integer node) = some receiver)
      (enumerate : deletionSetInts added receiver = some neighbors)
      (scan : SourceLnfPredScanRun capture head node body work neighbors ⟨added, popped.owners⟩ after false) :
      SourceLnfCollapseLoopRun capture head body work before after false
  | advance {before popped scanned after : OwnedHeap} {added : Heap} {size : Nat} {node : Int}
      {receiver : Value} {neighbors : List Int} {accepted : Bool}
      (length : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (read : readSubscript added (.reference capture.pred) (.integer node) = some receiver)
      (enumerate : deletionSetInts added receiver = some neighbors)
      (scan : SourceLnfPredScanRun capture head node body work neighbors ⟨added, popped.owners⟩ scanned true)
      (tail : SourceLnfCollapseLoopRun capture head body work scanned after accepted) :
      SourceLnfCollapseLoopRun capture head body work before after accepted

theorem sourceLnfCollapseLoopRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {head : Int} {body work : Nat} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay)
    (bodyFresh : origin body = none) (workFresh : origin work = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCollapseLoopRun capture head body work before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | reject length positive pop add read enumerate scan =>
    have first := sourceLnfSetPopRun_protect memory workFresh oldFrame pop
    have second := sourceLnfFreshSet_oldFrame bodyFresh first.1 add
    exact sourceLnfPredScanRun_protect (sourceLnfOverlayMemory_nativeSet first.2 add) workFresh second scan
  | advance length positive pop add read enumerate scan tail ih =>
    have first := sourceLnfSetPopRun_protect memory workFresh oldFrame pop
    have second := sourceLnfFreshSet_oldFrame bodyFresh first.1 add
    have third := sourceLnfPredScanRun_protect (sourceLnfOverlayMemory_nativeSet first.2 add) workFresh second scan
    exact ih third.2 third.1

end LNF.Reducible.DfsD3
