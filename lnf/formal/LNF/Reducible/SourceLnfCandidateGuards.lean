module

public import LNF.Reducible.SourceLnfCollapseCall

public section

/-! Actual first comprehension filter: z!=head, back edge, eff(z)==0 OR
    ancestor(head,find(z,head)). The value expression repeats find after a
    successful filter. Root filtering differs only in its second predicate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfSeedGuardRun (capture : SourceLnfClosureCapture) (head node : Int) (heap : Heap) : Bool → Prop where
  | self (same : node = head) : SourceLnfSeedGuardRun capture head node heap false
  | notBack (different : node ≠ head)
      (back : sourceCallerBackEdge heap capture.tree capture.overlay.intervals node head = some false) :
      SourceLnfSeedGuardRun capture head node heap false
  | zero (different : node ≠ head)
      (back : sourceCallerBackEdge heap capture.tree capture.overlay.intervals node head = some true)
      (effective : sourceLnfEff heap capture.overlay node = some 0) : SourceLnfSeedGuardRun capture head node heap true
  | ancestor {effective prime : Int} {accepted : Bool} (different : node ≠ head)
      (back : sourceCallerBackEdge heap capture.tree capture.overlay.intervals node head = some true)
      (read : sourceLnfEff heap capture.overlay node = some effective) (nonzero : effective ≠ 0)
      (find : SourceLnfFindRun heap capture.overlay head node prime)
      (test : sourceCallerAncestor heap capture.overlay.intervals head prime = some accepted) :
      SourceLnfSeedGuardRun capture head node heap accepted

@[expose] def sourceLnfSeedFilterGuard (heap : Heap) (layout : SourceLnfOverlayLayout) (excludeHead : Bool)
    (head node : Int) : Option Bool := do
  let effective ← sourceLnfEff heap layout node
  if effective = head then return false
  if excludeHead then return decide (node ≠ head) else return true

inductive SourceLnfSeedComprehensionRun (capture : SourceLnfClosureCapture) (head : Int) (seeds : Nat) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfSeedComprehensionRun capture head seeds [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : SourceLnfSeedGuardRun capture head node before.heap false)
      (tail : SourceLnfSeedComprehensionRun capture head seeds rest before after) :
      SourceLnfSeedComprehensionRun capture head seeds (node :: rest) before after
  | add {node prime : Int} {rest : List Int} {before after : OwnedHeap} {added : Heap}
      (guard : SourceLnfSeedGuardRun capture head node before.heap true)
      (value : SourceLnfFindRun before.heap capture.overlay head node prime)
      (add : SourceNativeGraphSetRun .add before.heap (.reference seeds) prime added)
      (tail : SourceLnfSeedComprehensionRun capture head seeds rest ⟨added, before.owners⟩ after) :
      SourceLnfSeedComprehensionRun capture head seeds (node :: rest) before after

theorem sourceLnfSeedComprehensionRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {head : Int} {seeds : Nat} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (fresh : origin seeds = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfSeedComprehensionRun capture head seeds nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | skip guard tail ih => exact ih memory oldFrame
  | add guard value add tail ih =>
    exact ih (sourceLnfOverlayMemory_nativeSet memory add) (sourceLnfFreshSet_oldFrame fresh oldFrame add)

inductive SourceLnfSeedFilterRun (layout : SourceLnfOverlayLayout) (excludeHead : Bool) (head : Int) (filtered : Nat) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfSeedFilterRun layout excludeHead head filtered [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfSeedFilterGuard before.heap layout excludeHead head node = some false)
      (tail : SourceLnfSeedFilterRun layout excludeHead head filtered rest before after) :
      SourceLnfSeedFilterRun layout excludeHead head filtered (node :: rest) before after
  | add {node : Int} {rest : List Int} {before after : OwnedHeap} {added : Heap}
      (guard : sourceLnfSeedFilterGuard before.heap layout excludeHead head node = some true)
      (add : SourceNativeGraphSetRun .add before.heap (.reference filtered) node added)
      (tail : SourceLnfSeedFilterRun layout excludeHead head filtered rest ⟨added, before.owners⟩ after) :
      SourceLnfSeedFilterRun layout excludeHead head filtered (node :: rest) before after

theorem sourceLnfSeedFilterRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {excludeHead : Bool} {head : Int} {filtered : Nat} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin filtered = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfSeedFilterRun layout excludeHead head filtered nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | skip guard tail ih => exact ih memory oldFrame
  | add guard add tail ih =>
    exact ih (sourceLnfOverlayMemory_nativeSet memory add) (sourceLnfFreshSet_oldFrame fresh oldFrame add)

end LNF.Reducible.DfsD3
