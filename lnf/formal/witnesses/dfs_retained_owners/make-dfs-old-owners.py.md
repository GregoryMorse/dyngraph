import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfDryCallStorage

/-! Every old owner role survives actual DFS restore/history/insertion. Fresh
    copied rows may add owners; no equality of whole owner maps is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem child_oldOwners {before after : OwnedHeap}
    {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun children source temporary StorageRole.childList before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | restore clear copy update =>
    have current := maintainedStorage_childClear storage clear
    exact maintainedHistory_oldOwners current (snapshotComprehension_history current copy)

private theorem interval_oldOwners {before after : OwnedHeap}
    {tree children intervals reverse graph source temporary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceCopiedDictionaryRestoreRun intervals source temporary StorageRole.intervalList before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | restore clear copy update =>
    have current := maintainedStorage_intervalClear storage clear
    exact maintainedHistory_oldOwners current (snapshotComprehension_history current copy)

theorem sourceShallowRestore_owners {before after : OwnedHeap} {target source : Nat}
    (run : SourceShallowDictionaryRestoreRun target source before after) : after.owners = before.owners := by
  cases run
  rfl

theorem sourceOptionalLevelRestore_owners {before after : OwnedHeap} {tree : Nat} {source : Value}
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.owners = before.owners := by
  cases run with
  | skipped => rfl
  | enabled field restore => exact sourceShallowRestore_owners restore

theorem sourceDfsRestore_oldOwners {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have first := child_oldOwners storage child
    have s1 := sourceCopiedChildRestore_maintained storage child
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) s1.core.fields (by decide) parentField
    have s2 := sourceShallowRestore_maintained s1 parentOwner MaintainedAuxiliaryRole.parent pred
    have s3 := maintainedStorage_array s2 (arraySliceAssign_mutation roots)
    have s4 := sourceOptionalLevelRestore_maintained s3 level
    have fifth := interval_oldOwners s4 clock
    intro address role owned
    have atChild := first address role owned
    have atParent : parentRestored.owners address = some role := by
      simpa only [sourceShallowRestore_owners pred] using atChild
    have atLevel : leveled.owners address = some role := by
      simpa only [sourceOptionalLevelRestore_owners level] using atParent
    have atInterval := fifth address role atLevel
    simpa only [sourceShallowRestore_owners rev] using atInterval

theorem sourceMaintainedHistory_oldOwners {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  induction run with
  | done => exact fun _ _ owned => owned
  | primitives head tail ih =>
    intro address role owned
    exact ih (maintainedHistory_projection storage head) address role
      (maintainedHistory_oldOwners storage head address role owned)
  | privateFrameWrite owned head tail ih =>
    exact ih (maintainedStorage_privateFrameWrite storage owned head)
  | restore head tail ih =>
    intro address role owned
    exact ih (sourceDfsRestore_maintained storage head) address role
      (sourceDfsRestore_oldOwners storage head address role owned)

theorem sourceCallerInsertionDfsRun_oldOwners {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := callerGraphStorage_successors shaped
    have joint := maintainedStorage_currentJoint initial rfl graphReads
    have memory := jointBackendStorage_outerMemory joint reads
    exact sourceMaintainedHistory_oldOwners initial
      (sourceInsertionLiteral_sourceHistory initial memory parents pre post actual)

end LNF.Reducible.DfsD3
'''
(f/'SourceDfsRetainedOwners.lean').write_text(s)
