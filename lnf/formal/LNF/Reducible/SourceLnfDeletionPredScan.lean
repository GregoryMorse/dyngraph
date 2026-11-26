module

public import LNF.Reducible.SourceLnfDeletionSeeds

public section

/-! BOTH literal predecessor scans: self/back-edge skips, mutable cached find,
    CURRENT header tests and loopbody membership, then chosen private enqueue.
    The drain scan permits head OR newhead; the final scan permits only head. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfDeletionPredSkip (heap : Heap) (capture : SourceLnfClosureCapture) (predecessor node : Int) : Option Bool := do
  if predecessor = node then return true
  sourceCallerBackEdge heap capture.tree capture.overlay.intervals predecessor node

def sourceLnfDeletionPredKeep (heap : Heap) (headers body : Nat) (head newHead prime : Int) (main : Bool) : Option Bool := do
  let first ← sourceLnfIntSubscript heap headers prime
  let included ← if first = head then some true else if main then do
    let second ← sourceLnfIntSubscript heap headers prime
    return second = newHead
    else some false
  if !included then return false
  let member ← nativeIntSetContains heap (.reference body) prime
  return !member

inductive SourceLnfDeletionPredScanRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache targetSet body : Nat) (head newHead node : Int) (main : Bool) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main [] state state
  | skip {neighbor : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfDeletionPredSkip before.heap capture neighbor node = some true)
      (tail : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main rest before after) :
      SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main (neighbor :: rest) before after
  | filtered {neighbor prime : Int} {rest : List Int} {before found after : OwnedHeap}
      (guard : sourceLnfDeletionPredSkip before.heap capture neighbor node = some false)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache neighbor head before prime found)
      (keep : sourceLnfDeletionPredKeep found.heap layout.headers body head newHead prime main = some false)
      (tail : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main rest found after) :
      SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main (neighbor :: rest) before after
  | add {neighbor prime : Int} {rest : List Int} {before found after : OwnedHeap} {added : Heap}
      (guard : sourceLnfDeletionPredSkip before.heap capture neighbor node = some false)
      (find : SourceLnfDeletionCachedFindRun layout.headers capture.overlay.intervals cache neighbor head before prime found)
      (keep : sourceLnfDeletionPredKeep found.heap layout.headers body head newHead prime main = some true)
      (call : SourceNativeGraphSetRun .add found.heap (.reference targetSet) prime added)
      (tail : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main rest ⟨added,found.owners⟩ after) :
      SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main (neighbor :: rest) before after

theorem sourceLnfDeletionPredScanRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache targetSet body : Nat} {head newHead node : Int} {main : Bool} {neighbors : List Int}
    (run : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main neighbors before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | filtered guard find keep tail ih => exact sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) ih
  | add guard find keep call tail ih => exact sourceLnfEffectHistory_trans (sourceLnfDeletionCachedFindRun_effects find) (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory call) ih)

theorem sourceLnfDeletionPredScanRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache targetSet body token children reverse succ : Nat} {head newHead node : Int} {main : Bool} {neighbors : List Int}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (setOwned : before.owners targetSet = some (.privateStorage token))
    (choice : token = 72 ∨ token = 73)
    (run : SourceLnfDeletionPredScanRun capture layout cache targetSet body head newHead node main neighbors before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  have large : 70 ≤ token := by rcases choice with rfl | rfl <;> decide
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | skip guard tail ih => exact ih storage memory cacheOwned setOwned
  | filtered guard find keep tail ih =>
    have first := sourceLnfDeletionCachedFindRun_result storage memory cacheOwned find
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionCachedFindRun_effects find)
    have second := ih first.1 first.2.1 (owners _ _ cacheOwned) (owners _ _ setOwned)
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩
  | add guard find keep call tail ih =>
    have first := sourceLnfDeletionCachedFindRun_result storage memory cacheOwned find
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionCachedFindRun_effects find)
    have second := sourceLnfDeletionPrivate_set first.1 first.2.1 (owners _ _ setOwned) large call
    have third := ih second.1 second.2.1 (owners _ _ cacheOwned) (owners _ _ setOwned)
    exact ⟨third.1,third.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans second.2.2 third.2.2)⟩

inductive SourceLnfDeletionMaybeRemoveRun (work : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | absent (guard : nativeIntSetContains before.heap (.reference work) node = some false) : SourceLnfDeletionMaybeRemoveRun work node before before
  | present {after : Heap} (guard : nativeIntSetContains before.heap (.reference work) node = some true)
      (remove : SourceNativeGraphSetRun .remove before.heap (.reference work) node after) : SourceLnfDeletionMaybeRemoveRun work node before ⟨after,before.owners⟩

theorem sourceLnfDeletionMaybeRemoveRun_effects {before after : OwnedHeap} {work : Nat} {node : Int}
    (run : SourceLnfDeletionMaybeRemoveRun work node before after) : SourceLnfEffectHistory before after := by
  cases run with
  | absent => exact .done _
  | present guard remove => exact sourceLnfNativeSet_effectHistory remove

theorem sourceLnfDeletionMaybeRemoveRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred work : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners work = some (.privateStorage 72))
    (run : SourceLnfDeletionMaybeRemoveRun work node before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | absent => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | present guard remove => exact sourceLnfDeletionPrivate_set storage memory owned (by decide) remove

end LNF.Reducible.DfsD3
