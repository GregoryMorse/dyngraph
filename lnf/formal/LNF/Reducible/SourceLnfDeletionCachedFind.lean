module

public import LNF.Reducible.SourceLnfDeletionLocalEffects

public section

/-! Literal mutable curloops find_loop_head: cache hit, checked singleton,
    repeated header guard/RHS reads, checked.add, then current cache stores.
    Ownership inputs are BEFORE locals, derived from actual caller allocation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfDeletionFindGuard (heap : Heap) (headers intervals : Nat) (node head : Int) : Option Bool := do
  let first ← sourceLnfIntSubscript heap headers node
  if first = 0 then return false
  let second ← sourceLnfIntSubscript heap headers node
  let ancestor ← sourceCallerAncestor heap intervals second head
  return !ancestor

inductive SourceLnfDeletionFindWalkRun (headers intervals checked : Nat) (head : Int) : Int → OwnedHeap → Int → OwnedHeap → Prop where
  | done {node : Int} {state : OwnedHeap}
      (guard : sourceLnfDeletionFindGuard state.heap headers intervals node head = some false) :
      SourceLnfDeletionFindWalkRun headers intervals checked head node state node state
  | step {node next final : Int} {before after : OwnedHeap} {added : Heap}
      (guard : sourceLnfDeletionFindGuard before.heap headers intervals node head = some true)
      (rhs : sourceLnfIntSubscript before.heap headers node = some next)
      (add : SourceNativeGraphSetRun .add before.heap (.reference checked) next added)
      (tail : SourceLnfDeletionFindWalkRun headers intervals checked head next ⟨added,before.owners⟩ final after) :
      SourceLnfDeletionFindWalkRun headers intervals checked head node before final after

theorem sourceLnfDeletionFindWalkRun_effects {before after : OwnedHeap} {headers intervals checked : Nat} {head node final : Int}
    (run : SourceLnfDeletionFindWalkRun headers intervals checked head node before final after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step guard rhs add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) ih

theorem sourceLnfDeletionFindWalkRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred checked : Nat} {head node final : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners checked = some (.privateStorage 71))
    (run : SourceLnfDeletionFindWalkRun layout.headers intervals checked head node before final after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | step guard rhs add tail ih =>
    have first := sourceLnfDeletionPrivate_set storage memory owned (by decide) add
    have second := ih first.1 first.2.1 owned
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩

inductive SourceLnfDeletionCacheWritesRun (cache : Nat) (result : Int) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfDeletionCacheWritesRun cache result [] state state
  | step {key : Int} {rest : List Int} {before after : OwnedHeap} {written : Heap}
      (write : dictionaryWrite before.heap (.reference cache) key (.integer result) = some written)
      (tail : SourceLnfDeletionCacheWritesRun cache result rest ⟨written,before.owners⟩ after) :
      SourceLnfDeletionCacheWritesRun cache result (key :: rest) before after

theorem sourceLnfDeletionCacheWritesRun_effects {before after : OwnedHeap} {cache : Nat} {result : Int} {keys : List Int}
    (run : SourceLnfDeletionCacheWritesRun cache result keys before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step write tail ih => exact .dictionary write ih

theorem sourceLnfDeletionCacheWritesRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred cache : Nat} {result : Int} {keys : List Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners cache = some (.privateStorage 70))
    (run : SourceLnfDeletionCacheWritesRun cache result keys before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | step write tail ih =>
    have first := sourceLnfDeletionPrivate_dictionary storage memory owned (by decide) write
    have second := ih first.1 first.2.1 owned
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩

inductive SourceLnfDeletionCachedFindRun (headers intervals cache : Nat) (node head : Int) (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | hit {result : Int}
      (guard : sourceGraphKeyContains before.heap cache node = some true)
      (read : sourceLnfIntSubscript before.heap cache node = some result) :
      SourceLnfDeletionCachedFindRun headers intervals cache node head before result before
  | miss {checked : Nat} {started walked after : OwnedHeap} {result : Int} {keys : List Int}
      (guard : sourceGraphKeyContains before.heap cache node = some false)
      (allocate : allocateOwned before checked (.privateStorage 71) (.set [.integer node]) = some started)
      (walk : SourceLnfDeletionFindWalkRun headers intervals checked head node started result walked)
      (enumerate : deletionSetInts walked.heap (.reference checked) = some keys)
      (writes : SourceLnfDeletionCacheWritesRun cache result keys walked after) :
      SourceLnfDeletionCachedFindRun headers intervals cache node head before result after

theorem sourceLnfDeletionCachedFindRun_effects {before after : OwnedHeap} {headers intervals cache : Nat} {node head result : Int}
    (run : SourceLnfDeletionCachedFindRun headers intervals cache node head before result after) : SourceLnfEffectHistory before after := by
  cases run with
  | hit => exact .done _
  | miss guard allocate walk enumerate writes =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfDeletionFindWalkRun_effects walk) (sourceLnfDeletionCacheWritesRun_effects writes))

theorem sourceLnfDeletionCachedFindRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {tree children intervals reverse succ pred cache : Nat} {node head result : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (owned : before.owners cache = some (.privateStorage 70))
    (run : SourceLnfDeletionCachedFindRun layout.headers intervals cache node head before result after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | hit => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | miss guard allocate walk enumerate writes =>
    have first := sourceLnfDeletion_allocate storage memory allocate
    have checkedOwned := (allocateOwned_new_role allocate).1
    have second := sourceLnfDeletionFindWalkRun_result first.1 first.2.1 checkedOwned walk
    have cacheStarted := (allocateOwned_old_frame storage.core.live owned allocate).2.trans owned
    have cacheWalked := sourceLnfEffectHistory_oldOwners first.1.core.live (sourceLnfDeletionFindWalkRun_effects walk) _ _ cacheStarted
    have third := sourceLnfDeletionCacheWritesRun_result second.1 second.2.1 cacheWalked writes
    exact ⟨third.1,third.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans second.2.2 third.2.2)⟩

end LNF.Reducible.DfsD3
