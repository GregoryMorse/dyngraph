module

public import LNF.Reducible.SourceLnfDeletionSelection

public section

/-! Literal deletion seed generators: actual graph enumeration, the initial repeated z!=head
    test (absent in reseeding), mutable cached find, then CURRENT header/body
    filter. Initial and reseeded filters remain different. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfDeletionSeedInput (heap : Heap) (capture : SourceLnfClosureCapture) (node center : Int) (duplicate : Bool) : Option Bool := do
  if node = center then return false
  let back ← sourceCallerBackEdge heap capture.tree capture.overlay.intervals node center
  if !back then return false
  return if duplicate then node ≠ center else true

def sourceLnfDeletionSeedKeep (heap : Heap) (headers : Nat) (head newHead node : Int) (body : Option Nat) : Option Bool := do
  let first ← sourceLnfIntSubscript heap headers node
  match body with
  | none => return first = head
  | some address =>
    let included ← if first = head then some true else do
      let second ← sourceLnfIntSubscript heap headers node
      return second = newHead
    if !included then return false
    let member ← nativeIntSetContains heap (.reference address) node
    return !member

inductive SourceLnfDeletionSeedsLoopRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache seeds : Nat) (center head newHead : Int) (body : Option Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfDeletionSeedInput before.heap capture node center body.isNone = some false)
      (tail : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body rest before after) :
      SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body (node :: rest) before after
  | filtered {node prime : Int} {rest : List Int} {before found after : OwnedHeap}
      (guard : sourceLnfDeletionSeedInput before.heap capture node center body.isNone = some true)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache node head before prime found)
      (keep : sourceLnfDeletionSeedKeep found.heap layout.headers head newHead prime body = some false)
      (tail : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body rest found after) :
      SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body (node :: rest) before after
  | add {node prime : Int} {rest : List Int} {before found after : OwnedHeap} {added : Heap}
      (guard : sourceLnfDeletionSeedInput before.heap capture node center body.isNone = some true)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache node head before prime found)
      (keep : sourceLnfDeletionSeedKeep found.heap layout.headers head newHead prime body = some true)
      (call : SourceNativeGraphSetRun .add found.heap (.reference seeds) prime added)
      (tail : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body rest ⟨added,found.owners⟩ after) :
      SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body (node :: rest) before after

theorem sourceLnfDeletionSeedsLoopRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache seeds : Nat} {center head newHead : Int} {body : Option Nat} {nodes : List Int}
    (run : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | filtered guard find keep tail ih => exact sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) ih
  | add guard find keep call tail ih => exact sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory call) ih)

theorem sourceLnfDeletionSeedsLoopRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache seeds children reverse succ : Nat} {center head newHead : Int} {body : Option Nat} {nodes : List Int}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (seedsOwned : before.owners seeds = some (.privateStorage 73))
    (run : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body nodes before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | skip guard tail ih => exact ih storage memory cacheOwned seedsOwned
  | filtered guard find keep tail ih =>
    have first := sourceLnfDeletionCachedFindRun_result storage memory cacheOwned find
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionCachedFindRun_effects find)
    have second := ih first.1 first.2.1 (owners _ _ cacheOwned) (owners _ _ seedsOwned)
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩
  | add guard find keep call tail ih =>
    have first := sourceLnfDeletionCachedFindRun_result storage memory cacheOwned find
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionCachedFindRun_effects find)
    have second := sourceLnfDeletionPrivate_set first.1 first.2.1 (owners _ _ seedsOwned) (by decide) call
    have third := ih second.1 second.2.1 (owners _ _ cacheOwned) (owners _ _ seedsOwned)
    exact ⟨third.1,third.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans second.2.2 third.2.2)⟩

inductive SourceLnfDeletionSeedsRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache seeds : Nat) (center head newHead : Int) (body : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | build {receiver : Value} {nodes : List Int} {allocated after : OwnedHeap}
      (read : readSubscript before.heap (.reference capture.pred) (.integer center) = some receiver)
      (enumerate : deletionSetInts before.heap receiver = some nodes)
      (allocate : allocateOwned before seeds (.privateStorage 73) (.set []) = some allocated)
      (loop : SourceLnfDeletionSeedsLoopRun capture layout cache seeds center head newHead body nodes allocated after) :
      SourceLnfDeletionSeedsRun capture layout cache seeds center head newHead body before after

theorem sourceLnfDeletionSeedsRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache seeds : Nat} {center head newHead : Int} {body : Option Nat}
    (run : SourceLnfDeletionSeedsRun capture layout cache seeds center head newHead body before after) : SourceLnfEffectHistory before after := by
  cases run with
  | build read enumerate allocate loop => exact .allocate allocate (sourceLnfDeletionSeedsLoopRun_effects loop)

theorem sourceLnfDeletionSeedsRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache seeds children reverse succ : Nat} {center head newHead : Int} {body : Option Nat}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70))
    (run : SourceLnfDeletionSeedsRun capture layout cache seeds center head newHead body before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧
      SourceLnfDeletionFrame before after ∧ after.owners seeds = some (.privateStorage 73) := by
  cases run with
  | build read enumerate allocate loop =>
    have first := sourceLnfDeletion_allocate storage memory allocate
    have cacheAllocated := (allocateOwned_old_frame storage.core.live cacheOwned allocate).2.trans cacheOwned
    have seedsAllocated := (allocateOwned_new_role allocate).1
    have second := sourceLnfDeletionSeedsLoopRun_result first.1 first.2.1 cacheAllocated seedsAllocated loop
    have finalOwned := sourceLnfEffectHistory_oldOwners first.1.core.live (sourceLnfDeletionSeedsLoopRun_effects loop) _ _ seedsAllocated
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2,finalOwned⟩

def sourceLnfDeletionDemoteGuard (heap : Heap) (types seeds : Nat) (head : Int) : Option Bool := do
  let length ← deletionSetLength heap seeds
  if length ≠ 0 then return false
  let first ← sourceLnfIntSubscript heap types head
  if first = 1 then return true
  let second ← sourceLnfIntSubscript heap types head
  return second = 2

inductive SourceLnfDeletionDemoteRun (layout : SourceLnfStateLayout) (pred seeds : Nat) (head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | unchanged (guard : sourceLnfDeletionDemoteGuard before.heap layout.types seeds head = some false) : SourceLnfDeletionDemoteRun layout pred seeds head before before
  | demote {after : OwnedHeap}
      (guard : sourceLnfDeletionDemoteGuard before.heap layout.types seeds head = some true)
      (run : SourceLnfCommitDemoteRun layout.counts layout.types pred head before after) : SourceLnfDeletionDemoteRun layout pred seeds head before after

theorem sourceLnfDeletionDemoteRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred seeds : Nat} {head : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfDeletionDemoteRun layout pred seeds head before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | unchanged => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | demote guard run =>
    have result := sourceLnfMaintainedWriteHistory_result storage memory (sourceLnfCommitDemoteRun_history run)
    exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_deletion result.2.2⟩

theorem sourceLnfCountAdjustRun_effects {before after : OwnedHeap} {counts index : Nat} {delta : Int}
    (run : SourceLnfCountAdjustRun counts index delta before after) : SourceLnfEffectHistory before after := by
  cases run with
  | adjust read write => exact .array (arraySet_mutation write) (.done _)

theorem sourceLnfDeletionDemoteRun_effects {before after : OwnedHeap} {layout : SourceLnfStateLayout} {pred seeds : Nat} {head : Int}
    (run : SourceLnfDeletionDemoteRun layout pred seeds head before after) : SourceLnfEffectHistory before after := by
  cases run with
  | unchanged => exact .done _
  | demote guard run =>
    cases run with
    | demote decrement first write second increment =>
      apply sourceLnfEffectHistory_trans (sourceLnfCountAdjustRun_effects decrement)
      apply SourceLnfEffectHistory.dictionary write
      cases increment with
      | skip => exact .done _
      | adjust count => exact sourceLnfCountAdjustRun_effects count

end LNF.Reducible.DfsD3
