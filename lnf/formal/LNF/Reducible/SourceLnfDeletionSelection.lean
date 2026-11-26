module

public import LNF.Reducible.SourceLnfDeletionEntry

public section

/-! Literal post-commit deletion selector, including both readonly header
    walks, mutable parentx construction and actual cached singleton worklist.
    No mathematically correct selected header/region is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfDeletionSeekGuard (heap : Heap) (intervals : Nat) (head source : Int) : Option Bool := do
  if head = 0 then return false
  let ancestor ← sourceCallerAncestor heap intervals head source
  return !ancestor

inductive SourceLnfDeletionSeekRun (heap : Heap) (headers intervals : Nat) (source : Int) : Int → Int → Prop where
  | done {head : Int} (guard : sourceLnfDeletionSeekGuard heap intervals head source = some false) : SourceLnfDeletionSeekRun heap headers intervals source head head
  | step {head next final : Int} (guard : sourceLnfDeletionSeekGuard heap intervals head source = some true)
      (read : sourceLnfIntSubscript heap headers head = some next)
      (tail : SourceLnfDeletionSeekRun heap headers intervals source next final) : SourceLnfDeletionSeekRun heap headers intervals source head final

inductive SourceLnfDeletionParentsRun (headers parents : Nat) : Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfDeletionParentsRun headers parents 0 state state
  | step {node next : Int} {before after : OwnedHeap} {added : Heap}
      (nonzero : node ≠ 0) (add : SourceNativeGraphSetRun .add before.heap (.reference parents) node added)
      (read : sourceLnfIntSubscript added headers node = some next)
      (tail : SourceLnfDeletionParentsRun headers parents next ⟨added,before.owners⟩ after) :
      SourceLnfDeletionParentsRun headers parents node before after

theorem sourceLnfDeletionParentsRun_effects {before after : OwnedHeap} {headers parents : Nat} {node : Int}
    (run : SourceLnfDeletionParentsRun headers parents node before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step nonzero add read tail ih => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) ih

theorem sourceLnfDeletionParentsRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred parents : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners parents = some (.privateStorage 74))
    (run : SourceLnfDeletionParentsRun layout.headers parents node before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | step nonzero add read tail ih =>
    have first := sourceLnfDeletionPrivate_set storage memory owned (by decide) add
    have second := ih first.1 first.2.1 owned
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩

def sourceLnfDeletionCommonGuard (heap : Heap) (parents : Nat) (head : Int) : Option Bool := do
  if head = 0 then return false
  let member ← nativeIntSetContains heap (.reference parents) head
  return !member

inductive SourceLnfDeletionCommonRun (heap : Heap) (headers parents : Nat) : Int → Int → Prop where
  | done {head : Int} (guard : sourceLnfDeletionCommonGuard heap parents head = some false) : SourceLnfDeletionCommonRun heap headers parents head head
  | step {head next final : Int} (guard : sourceLnfDeletionCommonGuard heap parents head = some true)
      (read : sourceLnfIntSubscript heap headers head = some next)
      (tail : SourceLnfDeletionCommonRun heap headers parents next final) : SourceLnfDeletionCommonRun heap headers parents head final

inductive SourceLnfDeletionSelectionRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache : Nat) (source target : Int) (before : OwnedHeap) : Option (Int × Nat) → OwnedHeap → Prop where
  | crossZero {initial : Int}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some true)
      (read : sourceLnfIntSubscript before.heap layout.headers target = some initial)
      (seek : SourceLnfDeletionSeekRun before.heap layout.headers capture.overlay.intervals source initial 0) :
      SourceLnfDeletionSelectionRun capture layout cache source target before none before
  | cross {initial head seed : Int} {work : Nat} {found after : OwnedHeap}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some true)
      (read : sourceLnfIntSubscript before.heap layout.headers target = some initial)
      (seek : SourceLnfDeletionSeekRun before.heap layout.headers capture.overlay.intervals source initial head)
      (nonzero : head ≠ 0)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache source head before seed found)
      (allocate : allocateOwned found work (.privateStorage 72) (.set [.integer seed]) = some after) :
      SourceLnfDeletionSelectionRun capture layout cache source target before (some (head,work)) after
  | back {work : Nat} {after : OwnedHeap}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some false)
      (read : sourceLnfIntSubscript before.heap layout.headers source = some target)
      (allocate : allocateOwned before work (.privateStorage 72) (.set [.integer source]) = some after) :
      SourceLnfDeletionSelectionRun capture layout cache source target before (some (target,work)) after
  | tree {header : Int} {work : Nat} {after : OwnedHeap}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some false)
      (sourceHeader : sourceLnfIntSubscript before.heap layout.headers source = some header) (different : target ≠ header)
      (targetHeader : sourceLnfIntSubscript before.heap layout.headers target = some source)
      (allocate : allocateOwned before work (.privateStorage 72) (.set [.integer target]) = some after) :
      SourceLnfDeletionSelectionRun capture layout cache source target before (some (source,work)) after
  | outerZero {sourceHeader targetHeader : Int} {parents : Nat} {allocated after : OwnedHeap}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some false)
      (sourceRead : sourceLnfIntSubscript before.heap layout.headers source = some sourceHeader) (notBack : target ≠ sourceHeader)
      (targetRead : sourceLnfIntSubscript before.heap layout.headers target = some targetHeader) (notTree : source ≠ targetHeader)
      (allocate : allocateOwned before parents (.privateStorage 74) (.set []) = some allocated)
      (walk : SourceLnfDeletionParentsRun layout.headers parents source allocated after)
      (seek : SourceLnfDeletionCommonRun after.heap layout.headers parents target 0) :
      SourceLnfDeletionSelectionRun capture layout cache source target before none after
  | outer {sourceHeader targetHeader head seed : Int} {parents work : Nat} {allocated walked found after : OwnedHeap}
      (cross : sourceCallerBackCross before.heap capture.overlay.intervals source target = some false)
      (sourceRead : sourceLnfIntSubscript before.heap layout.headers source = some sourceHeader) (notBack : target ≠ sourceHeader)
      (targetRead : sourceLnfIntSubscript before.heap layout.headers target = some targetHeader) (notTree : source ≠ targetHeader)
      (allocate : allocateOwned before parents (.privateStorage 74) (.set []) = some allocated)
      (walk : SourceLnfDeletionParentsRun layout.headers parents source allocated walked)
      (seek : SourceLnfDeletionCommonRun walked.heap layout.headers parents target head) (nonzero : head ≠ 0)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache source head walked seed found)
      (worklist : allocateOwned found work (.privateStorage 72) (.set [.integer seed]) = some after) :
      SourceLnfDeletionSelectionRun capture layout cache source target before (some (head,work)) after

theorem sourceLnfDeletionSelectionRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache : Nat} {source target : Int} {result : Option (Int × Nat)}
    (run : SourceLnfDeletionSelectionRun capture layout cache source target before result after) : SourceLnfEffectHistory before after := by
  cases run with
  | crossZero => exact .done _
  | cross cross read seek nonzero find allocate => exact sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) (.allocate allocate (.done _))
  | back cross read allocate => exact .allocate allocate (.done _)
  | tree cross sourceHeader different targetHeader allocate => exact .allocate allocate (.done _)
  | outerZero cross sourceRead notBack targetRead notTree allocate walk seek => exact .allocate allocate (sourceLnfDeletionParentsRun_effects walk)
  | outer cross sourceRead notBack targetRead notTree allocate walk seek nonzero find worklist =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfDeletionParentsRun_effects walk)
      (sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) (.allocate worklist (.done _))))

theorem sourceLnfDeletionSelectionRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache children reverse succ : Nat} {source target : Int} {result : Option (Int × Nat)}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70))
    (run : SourceLnfDeletionSelectionRun capture layout cache source target before result after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧
      SourceLnfDeletionFrame before after ∧ ∀ head work, result = some (head,work) → after.owners work = some (.privateStorage 72) := by
  cases run with
  | crossZero => exact ⟨storage,memory,(fun _ _ _ _ => ⟨rfl,rfl⟩),by intro head work same; cases same⟩
  | cross cross read seek nonzero find allocate =>
    have first := sourceLnfDeletionCachedFindRun_result storage memory cacheOwned find
    have second := sourceLnfDeletion_allocate first.1 first.2.1 allocate
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2,by intro head work same; cases same; exact (allocateOwned_new_role allocate).1⟩
  | back cross read allocate =>
    have result := sourceLnfDeletion_allocate storage memory allocate
    exact ⟨result.1,result.2.1,result.2.2,by intro head work same; cases same; exact (allocateOwned_new_role allocate).1⟩
  | tree cross sourceHeader different targetHeader allocate =>
    have result := sourceLnfDeletion_allocate storage memory allocate
    exact ⟨result.1,result.2.1,result.2.2,by intro head work same; cases same; exact (allocateOwned_new_role allocate).1⟩
  | outerZero cross sourceRead notBack targetRead notTree allocate walk seek =>
    have first := sourceLnfDeletion_allocate storage memory allocate
    have second := sourceLnfDeletionParentsRun_result first.1 first.2.1 (allocateOwned_new_role allocate).1 walk
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2,by intro head work same; cases same⟩
  | outer cross sourceRead notBack targetRead notTree allocate walk seek nonzero find worklist =>
    have first := sourceLnfDeletion_allocate storage memory allocate
    have second := sourceLnfDeletionParentsRun_result first.1 first.2.1 (allocateOwned_new_role allocate).1 walk
    have cacheAllocated := (allocateOwned_old_frame storage.core.live cacheOwned allocate).2.trans cacheOwned
    have cacheWalked := sourceLnfEffectHistory_oldOwners first.1.core.live (sourceLnfDeletionParentsRun_effects walk) _ _ cacheAllocated
    have third := sourceLnfDeletionCachedFindRun_result second.1 second.2.1 cacheWalked find
    have fourth := sourceLnfDeletion_allocate third.1 third.2.1 worklist
    exact ⟨fourth.1,fourth.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans second.2.2 (sourceLnfDeletionFrame_trans third.2.2 fourth.2.2)),
      by intro head work same; cases same; exact (allocateOwned_new_role worklist).1⟩

end LNF.Reducible.DfsD3
