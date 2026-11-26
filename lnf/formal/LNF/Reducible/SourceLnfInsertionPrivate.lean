module

public import LNF.Reducible.SourceLnfInsertionControl

public section

/-! Actual singleton collapse arguments, subtree allocation/pop/extend,
    accepted rehang and overlay-effective enclosing extension. Preserve
    before objects and derive private overlay metadata from SAME effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfInsertionCollapseRun (capture : SourceLnfClosureCapture) (head seed : Int) (before : OwnedHeap) : OwnedHeap → Value → Prop where
  | call {seeds : Nat} {allocated after : OwnedHeap} {result : Value}
      (allocate : allocateOwned before seeds (.privateStorage 55) (.set [.integer seed]) = some allocated)
      (collapse : SourceLnfCollapseCallRun capture (.local capture.overlay.collapseToken) head seeds allocated after result) :
      SourceLnfInsertionCollapseRun capture head seed before after result

theorem sourceLnfInsertionCollapseRun_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {head seed : Int} {result : Value}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceLnfInsertionCollapseRun capture head seed before after result) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | call allocate collapse =>
    exact sourceLnfCollapseCallRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (existingObjects_trans objects (allocateOwned_existingObjects allocate)) collapse

theorem sourceLnfInsertionCollapseRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {head seed : Int} {result : Value}
    (run : SourceLnfInsertionCollapseRun capture head seed before after result) : SourceLnfEffectHistory before after := by
  cases run with
  | call allocate collapse =>
    exact .allocate allocate (sourceLnfCollapseCall_effectHistory collapse)

theorem sourceLnfInsertionSubtreeLoop_effects {before after : OwnedHeap} {tree visit vc : Nat}
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done =>
    exact .done _
  | step pop add field lookup typed extend tail ih =>
    exact .array (rebuildArrayPop_mutation pop) (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add)
      (.array (deletionArrayExtend_mutation extend) ih))

theorem sourceLnfInsertionSubtree_effects {before after : OwnedHeap} {tree vc : Nat} {target : Int}
    (run : SourceDeletionSubtreeRun tree target before vc after) : SourceLnfEffectHistory before after := by
  cases run with
  | call allocateVisit allocateVc loop =>
    exact .allocate allocateVisit (.allocate allocateVc (sourceLnfInsertionSubtreeLoop_effects loop))

theorem sourceLnfInsertionSubtree_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {vc : Nat} {target : Int}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceDeletionSubtreeRun capture.tree target before vc after) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  have currentFrame := sourceCallerSubtree_existingFrame run
  have effects := sourceLnfInsertionSubtree_effects run
  have owners := sourceLnfEffectHistory_oldOwners memory.live effects
  obtain ⟨heads,order,headsTyped⟩ := memory.headsTyped
  obtain ⟨records,committedTyped⟩ := memory.committedTyped
  exact ⟨existingObjects_trans objects currentFrame,
    ⟨sourceLnfEffectHistory_live memory.live effects,memory.headsFresh,memory.committedFresh,memory.tupleFresh,
      owners _ _ memory.headsOwned,owners _ _ memory.committedOwned,owners _ _ memory.tupleOwned,
      ⟨heads,order,(currentFrame _ _ headsTyped).trans headsTyped⟩,
      ⟨records,(currentFrame _ _ committedTyped).trans committedTyped⟩,(currentFrame _ _ memory.tupleTyped).trans memory.tupleTyped⟩⟩

def sourceLnfInsertionExpected (heap : Heap) (layout : SourceLnfOverlayLayout) (target : Int) : Option Int → Option Int
  | none => some target
  | some node => sourceLnfIntSubscript heap layout.headers node

inductive SourceLnfInsertionFixedRun (capture : SourceLnfClosureCapture) (source target : Int) (expectedNode : Option Int) (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | unchanged {head expected : Int}
      (find : SourceLnfFindRun before.heap capture.overlay target source head)
      (left : sourceLnfInsertionExpected before.heap capture.overlay target expectedNode = some expected)
      (right : sourceLnfIntSubscript before.heap capture.overlay.headers head = some expected) : SourceLnfInsertionFixedRun capture source target expectedNode before before true
  | rejected {head expected current callHead : Int} {after : OwnedHeap}
      (find : SourceLnfFindRun before.heap capture.overlay target source head)
      (left : sourceLnfInsertionExpected before.heap capture.overlay target expectedNode = some expected)
      (right : sourceLnfIntSubscript before.heap capture.overlay.headers head = some current) (different : expected ≠ current)
      (argument : sourceLnfInsertionExpected before.heap capture.overlay target expectedNode = some callHead)
      (collapse : SourceLnfInsertionCollapseRun capture callHead head before after .none) : SourceLnfInsertionFixedRun capture source target expectedNode before after false
  | accepted {head expected current callHead : Int} {body : Nat} {after : OwnedHeap}
      (find : SourceLnfFindRun before.heap capture.overlay target source head)
      (left : sourceLnfInsertionExpected before.heap capture.overlay target expectedNode = some expected)
      (right : sourceLnfIntSubscript before.heap capture.overlay.headers head = some current) (different : expected ≠ current)
      (argument : sourceLnfInsertionExpected before.heap capture.overlay target expectedNode = some callHead)
      (collapse : SourceLnfInsertionCollapseRun capture callHead head before after (.reference body)) : SourceLnfInsertionFixedRun capture source target expectedNode before after true

theorem sourceLnfInsertionFixedRun_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {expected : Option Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceLnfInsertionFixedRun capture source target expected before after accepted) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | unchanged =>
    exact ⟨objects,memory⟩
  | rejected find left right different argument collapse =>
    exact sourceLnfInsertionCollapseRun_protect memory objects collapse
  | accepted find left right different argument collapse =>
    exact sourceLnfInsertionCollapseRun_protect memory objects collapse

theorem sourceLnfInsertionFixedRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {expected : Option Int} {accepted : Bool}
    (run : SourceLnfInsertionFixedRun capture source target expected before after accepted) : SourceLnfEffectHistory before after := by
  cases run with
  | unchanged =>
    exact .done _
  | rejected find left right different argument collapse =>
    exact sourceLnfInsertionCollapseRun_effects collapse
  | accepted find left right different argument collapse =>
    exact sourceLnfInsertionCollapseRun_effects collapse

inductive SourceLnfInsertionEnclosingRun (capture : SourceLnfClosureCapture) (source target : Int) (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | zero (effective : sourceLnfEff before.heap capture.overlay target = some 0) : SourceLnfInsertionEnclosingRun capture source target before before true
  | same {header : Int} (effective : sourceLnfEff before.heap capture.overlay target = some header) (nonzero : header ≠ 0)
      (find : SourceLnfFindRun before.heap capture.overlay header source header) : SourceLnfInsertionEnclosingRun capture source target before before true
  | already {header head : Int} (effective : sourceLnfEff before.heap capture.overlay target = some header) (nonzero : header ≠ 0)
      (find : SourceLnfFindRun before.heap capture.overlay header source head) (different : head ≠ header)
      (read : sourceLnfEff before.heap capture.overlay head = some header) : SourceLnfInsertionEnclosingRun capture source target before before true
  | rejected {header head current : Int} {after : OwnedHeap}
      (effective : sourceLnfEff before.heap capture.overlay target = some header) (nonzero : header ≠ 0)
      (find : SourceLnfFindRun before.heap capture.overlay header source head) (different : head ≠ header)
      (read : sourceLnfEff before.heap capture.overlay head = some current) (notHeader : current ≠ header)
      (collapse : SourceLnfInsertionCollapseRun capture header head before after .none) : SourceLnfInsertionEnclosingRun capture source target before after false
  | accepted {header head current : Int} {body : Nat} {after : OwnedHeap}
      (effective : sourceLnfEff before.heap capture.overlay target = some header) (nonzero : header ≠ 0)
      (find : SourceLnfFindRun before.heap capture.overlay header source head) (different : head ≠ header)
      (read : sourceLnfEff before.heap capture.overlay head = some current) (notHeader : current ≠ header)
      (collapse : SourceLnfInsertionCollapseRun capture header head before after (.reference body)) : SourceLnfInsertionEnclosingRun capture source target before after true

theorem sourceLnfInsertionEnclosingRun_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceLnfInsertionEnclosingRun capture source target before after accepted) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | zero =>
    exact ⟨objects,memory⟩
  | same =>
    exact ⟨objects,memory⟩
  | already =>
    exact ⟨objects,memory⟩
  | rejected effective nonzero find different read notHeader collapse =>
    exact sourceLnfInsertionCollapseRun_protect memory objects collapse
  | accepted effective nonzero find different read notHeader collapse =>
    exact sourceLnfInsertionCollapseRun_protect memory objects collapse

theorem sourceLnfInsertionEnclosingRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {accepted : Bool}
    (run : SourceLnfInsertionEnclosingRun capture source target before after accepted) : SourceLnfEffectHistory before after := by
  cases run with
  | zero =>
    exact .done _
  | same =>
    exact .done _
  | already =>
    exact .done _
  | rejected effective nonzero find different read notHeader collapse =>
    exact sourceLnfInsertionCollapseRun_effects collapse
  | accepted effective nonzero find different read notHeader collapse =>
    exact sourceLnfInsertionCollapseRun_effects collapse

inductive SourceLnfInsertionTreeRun (capture : SourceLnfClosureCapture) (types : Nat) (source target : Int) (before : OwnedHeap) : OwnedHeap → SourceLnfInsertionDecision → Prop where
  | rejected {moved : Nat} {subtreed after : OwnedHeap}
      (subtree : SourceDeletionSubtreeRun capture.tree target before moved subtreed)
      (repair : SourceLnfRehangRepairRun capture types moved subtreed after .none) : SourceLnfInsertionTreeRun capture types source target before after .reject
  | enclosingReject {moved demotes : Nat} {subtreed repaired after : OwnedHeap}
      (subtree : SourceDeletionSubtreeRun capture.tree target before moved subtreed)
      (repair : SourceLnfRehangRepairRun capture types moved subtreed repaired (.reference demotes))
      (extension : SourceLnfInsertionEnclosingRun capture source target repaired after false) : SourceLnfInsertionTreeRun capture types source target before after .reject
  | accepted {moved demotes : Nat} {subtreed repaired after : OwnedHeap}
      (subtree : SourceDeletionSubtreeRun capture.tree target before moved subtreed)
      (repair : SourceLnfRehangRepairRun capture types moved subtreed repaired (.reference demotes))
      (extension : SourceLnfInsertionEnclosingRun capture source target repaired after true) : SourceLnfInsertionTreeRun capture types source target before after (.accept demotes)

theorem sourceLnfInsertionTreeRun_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {types : Nat} {source target : Int} {decision : SourceLnfInsertionDecision}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceLnfInsertionTreeRun capture types source target before after decision) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | rejected subtree repair =>
    have first := sourceLnfInsertionSubtree_protect memory objects subtree
    exact sourceLnfRehangRepairRun_protect first.2 first.1 repair
  | enclosingReject subtree repair extension =>
    have first := sourceLnfInsertionSubtree_protect memory objects subtree
    have second := sourceLnfRehangRepairRun_protect first.2 first.1 repair
    exact sourceLnfInsertionEnclosingRun_protect second.2 second.1 extension
  | accepted subtree repair extension =>
    have first := sourceLnfInsertionSubtree_protect memory objects subtree
    have second := sourceLnfRehangRepairRun_protect first.2 first.1 repair
    exact sourceLnfInsertionEnclosingRun_protect second.2 second.1 extension

theorem sourceLnfInsertionTreeRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {types : Nat} {source target : Int} {decision : SourceLnfInsertionDecision}
    (run : SourceLnfInsertionTreeRun capture types source target before after decision) : SourceLnfEffectHistory before after := by
  cases run with
  | rejected subtree repair =>
    exact sourceLnfEffectHistory_trans (sourceLnfInsertionSubtree_effects subtree) (sourceLnfRehang_effectHistory repair)
  | enclosingReject subtree repair extension =>
    exact sourceLnfEffectHistory_trans (sourceLnfInsertionSubtree_effects subtree)
      (sourceLnfEffectHistory_trans (sourceLnfRehang_effectHistory repair) (sourceLnfInsertionEnclosingRun_effects extension))
  | accepted subtree repair extension =>
    exact sourceLnfEffectHistory_trans (sourceLnfInsertionSubtree_effects subtree)
      (sourceLnfEffectHistory_trans (sourceLnfRehang_effectHistory repair) (sourceLnfInsertionEnclosingRun_effects extension))

end LNF.Reducible.DfsD3
