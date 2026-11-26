module

public import LNF.Reducible.SourceDfsDeletionSelectorOuter

public section

/-! Finite deletion-loop dependency: transport the owners of ACTUALLY
    allocated private stack frames through produced effects. No future frame
    owner, compiled deletion history or after-interface certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem maintainedHistory_oldOwners {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  induction run with
  | done => exact fun _ _ owned => owned
  | allocate head tail ih =>
    intro address role owned
    exact ih (maintainedStorage_allocate storage head) address role
      ((allocateOwned_old_frame storage.core.live owned head).2.trans owned)
  | childStore head tail ih =>
    cases head with
    | store allocate assign =>
      intro address role owned
      exact ih (maintainedStorage_childStore storage (.store allocate assign)) address role
        ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | intervalStore head tail ih =>
    cases head with
    | store allocate assign =>
      intro address role owned
      exact ih (maintainedStorage_intervalStore storage (.store allocate assign)) address role
        ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | array head tail ih => exact ih (maintainedStorage_array storage head)
  | set head tail ih => exact ih (maintainedStorage_set storage head)
  | graphStore head tail ih =>
    cases head with
    | store allocate assign =>
      intro address role owned
      exact ih (maintainedStorage_graphStore storage (.store allocate assign)) address role
        ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | graphDelete head tail ih => exact ih (maintainedStorage_graphDelete storage head)
  | childDelete head tail ih => exact ih (maintainedStorage_childDelete storage head)
  | intervalDelete head tail ih => exact ih (maintainedStorage_intervalDelete storage head)
  | otherWrite typed owned allowed head tail ih => exact ih (maintainedStorage_otherWrite storage typed owned allowed head)
  | otherDelete typed owned allowed head tail ih => exact ih (maintainedStorage_otherDelete storage typed owned allowed head)

@[expose] def DeletionStorageEffect (tree children intervals reverse graph : Nat) (before after : OwnedHeap) : Prop :=
  SourceMaintainedHistory tree children intervals reverse graph before after ∧
    ∀ address role, before.owners address = some role → after.owners address = some role

theorem deletionEffect_done (state : OwnedHeap) (tree children intervals reverse graph : Nat) :
    DeletionStorageEffect tree children intervals reverse graph state state := ⟨.done _, fun _ _ owned => owned⟩

theorem deletionEffect_primitives {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    DeletionStorageEffect tree children intervals reverse graph before after :=
  ⟨sourceMaintainedHistory_ofPrimitives run, maintainedHistory_oldOwners storage run⟩

theorem deletionEffect_privateWrite {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address : Nat} {name : String} {value : Value}
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) name value = some after) :
    DeletionStorageEffect tree children intervals reverse graph before ⟨after, before.owners⟩ :=
  ⟨.privateFrameWrite owned run (.done _), fun _ _ old => old⟩

theorem deletionEffect_trans {before middle after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (first : DeletionStorageEffect tree children intervals reverse graph before middle)
    (second : DeletionStorageEffect tree children intervals reverse graph middle after) :
    DeletionStorageEffect tree children intervals reverse graph before after :=
  ⟨sourceMaintainedHistory_trans first.1 second.1, fun address role owned => second.2 address role (first.2 address role owned)⟩

theorem deletionEffect_storage {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (effect : DeletionStorageEffect tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := sourceMaintainedHistory_projection storage effect.1

@[expose] def DeletionFramesOwned (state : OwnedHeap) (frames : List Nat) : Prop :=
  ∀ address, address ∈ frames → state.owners address = some privateFrameRole

theorem deletionEffect_frames {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {frames : List Nat}
    (owned : DeletionFramesOwned before frames)
    (effect : DeletionStorageEffect tree children intervals reverse graph before after) :
    DeletionFramesOwned after frames := fun address member => effect.2 address privateFrameRole (owned address member)

end LNF.Reducible.DfsD3
