module

public import LNF.Reducible.SourceDfsObserverAttributes
import LNF.Reducible.SourceUfForestDfsFrames

public section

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

private inductive DryEffects : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : DryEffects state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (run : allocateOwned before address role object = some middle) (tail : DryEffects middle after) : DryEffects before after
  | set {before after : OwnedHeap} {middle : Heap} {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
      (run : SourceNativeGraphSetRun method before.heap receiver value middle)
      (tail : DryEffects ⟨middle,before.owners⟩ after) : DryEffects before after
  | find {before middle after : OwnedHeap} {lp : Nat} {v rv : Int}
      (run : SourceOfflineDsuFindRun lp v before rv middle) (tail : DryEffects middle after) : DryEffects before after

private theorem effects_trans {a b c : OwnedHeap} (first : DryEffects a b) (second : DryEffects b c) : DryEffects a c := by
  induction first with
  | done => exact second
  | allocate run tail ih => exact .allocate run (ih second)
  | set run tail ih => exact .set run (ih second)
  | find run tail ih => exact .find run (ih second)

private theorem pop_effects {before after : OwnedHeap} {work : Nat} {v : Int}
    (run : SourceLnfSetPopRun work before v after) : DryEffects before after := by
  cases run with
  | pop remove => exact .set remove (.done _)

private theorem scan_effects {layout : UfDryRunLayout} {work : Nat} {rv : Int} {nodes : List Int} {before after : OwnedHeap}
    (run : SourceUfDryPredScanRun layout work rv nodes before after) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | self same tail ih => exact ih
  | back different tree intervals guard tail ih => exact ih
  | add different tree intervals guard call tail ih => exact .set call ih

private theorem loop_effects {layout : UfDryRunLayout} {head : Int} {body work : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryLoopRun layout head body work before after result) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | skip length positive pop lpRead find guard tail ih =>
    exact effects_trans (pop_effects pop) (.find find ih)
  | foreign length positive pop lpRead find guard foreign =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | escape length positive pop lpRead find guard foreign intervals ancestor =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | advance length positive pop lpRead find guard foreign intervals ancestor add predRead rowRead enumerate scan tail ih =>
    exact effects_trans (pop_effects pop) (.find find (.set add (effects_trans (scan_effects scan) ih)))

private theorem run_effects {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : DryEffects before after := by
  cases run with
  | run bodySet workSet loop =>
    cases workSet with
    | copy read unique enumeration allocate => exact .allocate bodySet (.allocate allocate (loop_effects loop))

private theorem effects_namedField {before after : OwnedHeap} {address : Nat} {name : String} {value : Value}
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

theorem sourceUfCaller_registrationDfs_forestReceiver {before captured registered inserted probed : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
 :
    readAttribute probed.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧ registered.heap targets.lp = captured.heap targets.lp ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have lpAtRegistered := reg.2.2.1.trans (frame _ _ lpTyped)
  have lpAtInserted := (sourceCallerEdgeRun_nonSetFrame edge _ _ (lpAtRegistered.trans lpTyped) trivial).trans lpAtRegistered
  have lpOwnerInserted : inserted.owners targets.lp = some (.privateStorage 71) := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2.2 _ _ (owners _ _ lpOwned)
  have dfsFrame := sourceCallerInsertionDfsRun_observerAttributeFrame insertedStorage
    (lpAtInserted.trans lpTyped) lpOwnerInserted (by decide) dfs
  have original := sourceUfInsertionCapture_forestField lpTyped capture
  simpa only [readAttribute,dfsFrame,lpAtInserted] using original

theorem sourceUfDryCall_restoreDfs_forestReceiver {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have caller := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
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
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry
  cases outerUnpack with
  | unpack read length =>
    have equal := Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    exact ⟨by simp [equal,ufInsertionTupleValues],by simp [equal,ufInsertionTupleValues],
      by simp [equal,ufInsertionTupleValues],field⟩

end LNF.Reducible.DfsD3
