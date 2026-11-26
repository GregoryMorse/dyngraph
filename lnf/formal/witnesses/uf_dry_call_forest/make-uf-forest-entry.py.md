import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceDfsObserverAttributes
import LNF.Reducible.SourceUfForestDfsFrames

/-! The concrete DSU role, actual caller forest receiver and saved forest/link
inputs through the literal DFS restore segment. No AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem item_liveOwners {before after : OwnedHeap} {key : Int} {item : Nat}
    (live : StorageLive before) (run : SourceOfflineDsuItemRun key item before after) :
    StorageLive after ∧ ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | item allocate value parent rank =>
    have finalLive := ownedTreeAttributeAssign_live
      (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live (allocateOwned_live live allocate) value) parent) rank
    refine ⟨finalLive,?_⟩
    intro address role owned
    simpa only [ownedTreeAttributeAssign_owners rank,ownedTreeAttributeAssign_owners parent,
      ownedTreeAttributeAssign_owners value] using (allocateOwned_old_frame live owned allocate).2.trans owned

private theorem init_liveOwners {before after : OwnedHeap} {self : Nat} {keys : List Int}
    (live : StorageLive before) (run : SourceOfflineDsuInitItemsRun self keys before after) :
    StorageLive after ∧ ∀ address role, before.owners address = some role → after.owners address = some role := by
  induction run with
  | done => exact ⟨live,fun _ _ h => h⟩
  | next item forest write tail ih =>
    have first := item_liveOwners live item
    have rest := ih (dictionaryWrite_storageLive first.1 write)
    exact ⟨rest.1,fun address role owned => rest.2 address role (first.2 address role owned)⟩

theorem sourceOfflineDsuConstructorRun_receiverOwner {before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (live : StorageLive before) (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    after.owners self = some (.privateStorage 71) ∧ (.privateStorage 71 : StorageRole) ≠ privateFrameRole := by
  cases run with
  | create allocate dictionary assign items =>
    have firstLive := allocateOwned_live live allocate
    have firstOwner := (allocateOwned_new_role allocate).1
    have secondOwner := (allocateOwned_old_frame firstLive firstOwner dictionary).2.trans firstOwner
    have assignedOwner : _ := secondOwner
    rw [← ownedTreeAttributeAssign_owners assign] at assignedOwner
    exact ⟨(init_liveOwners (ownedTreeAttributeAssign_live (allocateOwned_live firstLive dictionary) assign) items).2 _ _ assignedOwner,by decide⟩

'''
# Source effect extraction is identical to existing actual dry-call storage proof.
old=(f/'SourceUfDryCallStorage.lean').read_text()
s+=old[old.index('private inductive DryEffects'):old.index('\ntheorem sourceUfScalarWrites_live')]
s+='''private theorem effects_namedField {before after : OwnedHeap} {address : Nat} {name : String} {value : Value}
    (nonParent : name ≠ "parent")
    (field : readAttribute before.heap (.reference address) name = some value)
    (run : DryEffects before after) : readAttribute after.heap (.reference address) name = some value := by
  induction run with
  | done => exact field
  | allocate head tail ih =>
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType field
    have frame := allocateOwned_existingObjects head _ _ typed
    apply ih
    simpa only [readAttribute,frame] using field
  | set head tail ih =>
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType field
    have frame := sourceNativeGraphSetRun_nonSetFrame head _ _ typed trivial
    apply ih
    simpa only [readAttribute,frame] using field
  | find head tail ih => exact ih ((sourceUfFind_namedFieldFrame nonParent head).trans field)

theorem sourceUfDryCall_namedField {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body address : Nat} {result : UfDryRunOutcome} {name : String} {value : Value}
    (nonParent : name ≠ "parent")
    (field : readAttribute before.heap (.reference address) name = some value)
    (run : SourceUfDryCallRun layout x y before after result body) :
    readAttribute after.heap (.reference address) name = some value := by
  cases run with
  | call dispatch argument callee => exact effects_namedField nonParent field (.allocate argument (run_effects callee))

'''
old=(f/'SourceUfDryCallRestoreStorage.lean').read_text();b=old[old.index('private theorem caller_storage'):old.index('\ntheorem sourceUfDryCall_restorePrefix_storage')]
b=b.replace('private theorem caller_storage','theorem sourceUfCaller_registrationDfs_forestReceiver')
b=b.replace('    (forestOwned :', '    (lpOwned : before.owners targets.lp = some (.privateStorage 71))\n    (forestOwned :',1)
b=b.replace('CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧\n      (∀ address role, captured.owners address = some role → probed.owners address = some role)', 'readAttribute probed.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest)')
b=b.replace('      GraphCellRegistry registered predecessors ∧\n      (∀ address role, captured.owners address = some role → registered.owners address = some role)', '      GraphCellRegistry registered predecessors ∧ registered.heap targets.lp = captured.heap targets.lp ∧\n      (∀ address role, captured.owners address = some role → registered.owners address = some role)')
b=b.replace('⟨actual.1,actual.2.1,actual.2.2.2.1⟩','⟨actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩')
b=b[:b.index('  have actual := sourceCallerInsertionDfsRun_result')]+'''  have lpAtRegistered := reg.2.2.1.trans (frame _ _ lpTyped)
  have lpAtInserted := (sourceCallerEdgeRun_nonSetFrame edge _ _ (lpAtRegistered.trans lpTyped) trivial).trans lpAtRegistered
  have lpOwnerInserted : inserted.owners targets.lp = some (.privateStorage 71) := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2.2 _ _ (owners _ _ lpOwned)
  have dfsFrame := sourceCallerInsertionDfsRun_observerAttributeFrame insertedStorage
    (lpAtInserted.trans lpTyped) lpOwnerInserted (by decide) dfs
  have original := sourceUfInsertionCapture_forestField lpTyped capture
  simpa only [readAttribute,dfsFrame,lpAtInserted] using original
'''
s+=b+'\n'
# full restore signature from actual six-field module
old=(f/'SourceUfDryCallDfsFields.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreRows_dfsFields'):];sig=b[:b.index(' :\n    UfDfsAuxiliaryRestored')]
sig=sig.replace('sourceUfDryCall_restoreRows_dfsFields','sourceUfDryCall_restoreDfs_forestReceiver')
sig=sig.replace('    (forestOwned :','    (lpOwned : before.owners targets.lp = some (.privateStorage 71))\n    (forestOwned :',1)
sig=sig.replace('    (prefixRun :','    {outer : List Value}\n    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)\n    (prefixRun :',1)
# remove selection and coverage params: receiver uses only execution phases
start=sig.index('    (childSelection :');end=sig.index('    (childRestore :');sig=sig[:start]+sig[end:]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
s+=sig+''' :
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have caller := sourceUfCaller_registrationDfs_forestReceiver '''+args+''' lpOwned forestOwned reads items capture registration edge dfs
  have dryField := sourceUfDryCall_namedField (by decide : "djs_forest" ≠ "parent") caller dry
  have prefixField := (sourceUfPrefix_namedFieldFrame (address := targets.lp) (name := "djs_forest")
    (by decide) (by decide) (by decide) prefixRun).trans dryField
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have field : readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs '''+args+''' forestOwned reads items capture registration edge dfs dry
  cases outerUnpack with
  | unpack read length =>
    have equal := Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    exact ⟨by simp [equal,ufInsertionTupleValues],by simp [equal,ufInsertionTupleValues],
      by simp [equal,ufInsertionTupleValues],field⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfDryCallForestReceiver.lean').write_text(s)
