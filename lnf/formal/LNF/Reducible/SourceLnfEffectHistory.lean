module

public import LNF.Reducible.SourceLnfDeletionRejectBinding

public section

/-! Exact existing allocation/dictionary/array/set operations, retaining their
    produced heap and owners. This trace is solely the finite dependency for
    callback old-owner transport; no runtime/allocator layer is introduced. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfEffectHistory : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfEffectHistory state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (head : allocateOwned before address role object = some middle) (tail : SourceLnfEffectHistory middle after) :
      SourceLnfEffectHistory before after
  | dictionary {before after : OwnedHeap} {middle : Heap} {receiver : Value} {key : Int} {value : Value}
      (head : dictionaryWrite before.heap receiver key value = some middle)
      (tail : SourceLnfEffectHistory ⟨middle, before.owners⟩ after) : SourceLnfEffectHistory before after
  | array {before after : OwnedHeap} {middle : Heap} (head : ArrayMutation before.heap middle)
      (tail : SourceLnfEffectHistory ⟨middle, before.owners⟩ after) : SourceLnfEffectHistory before after
  | set {before after : OwnedHeap} {middle : Heap} (head : SetMutation before.heap middle)
      (tail : SourceLnfEffectHistory ⟨middle, before.owners⟩ after) : SourceLnfEffectHistory before after

theorem sourceLnfEffectHistory_trans {before middle after : OwnedHeap}
    (first : SourceLnfEffectHistory before middle) (second : SourceLnfEffectHistory middle after) : SourceLnfEffectHistory before after := by
  induction first with
  | done => exact second
  | allocate head tail ih => exact .allocate head (ih second)
  | dictionary head tail ih => exact .dictionary head (ih second)
  | array head tail ih => exact .array head (ih second)
  | set head tail ih => exact .set head (ih second)

theorem sourceLnfEffectHistory_live {before after : OwnedHeap} (live : StorageLive before)
    (run : SourceLnfEffectHistory before after) : StorageLive after := by
  induction run with
  | done => exact live
  | allocate head tail ih => exact ih (allocateOwned_live live head)
  | dictionary head tail ih => exact ih (dictionaryWrite_storageLive live head)
  | array head tail ih => exact ih (arrayMutation_storageLive live head)
  | set head tail ih =>
    cases head with
    | change typed => exact ih (replaceObject_storageLive _ _ live)

theorem sourceLnfEffectHistory_oldOwners {before after : OwnedHeap} (live : StorageLive before)
    (run : SourceLnfEffectHistory before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  induction run with
  | done => exact fun _ _ owned => owned
  | allocate head tail ih =>
    intro address role owned
    exact ih (allocateOwned_live live head) address role ((allocateOwned_old_frame live owned head).2.trans owned)
  | dictionary head tail ih => exact ih (dictionaryWrite_storageLive live head)
  | array head tail ih => exact ih (arrayMutation_storageLive live head)
  | set head tail ih =>
    cases head with
    | change typed => exact ih (replaceObject_storageLive _ _ live)

theorem sourceLnfNativeSet_effectHistory {before : OwnedHeap} {after : Heap}
    {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (run : SourceNativeGraphSetRun method before.heap receiver value after) : SourceLnfEffectHistory before ⟨after, before.owners⟩ := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]; exact .done _
  · exact .set mutation (.done _)

end LNF.Reducible.DfsD3
