module

public import LNF.Reducible.SourceOfflineTarjanLoop

public section

/-! Whole finite normal offline verdict, through either source return. The
    constructor, both private find loops and ordered unions are included.
    All old-object/owner/saved-payload frames are outputs, not oracle premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceOfflineOuterRun (self pred tree intervals reverse : Nat) : List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceOfflineOuterRun self pred tree intervals reverse [] state state true
  | skip {index head : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (headRead : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some true)
      (tail : SourceOfflineOuterRun self pred tree intervals reverse rest before after accepted) :
      SourceOfflineOuterRun self pred tree intervals reverse (index :: rest) before after accepted
  | reject {index head : Int} {rest : List Int} {body : Nat} {before after : OwnedHeap}
      (headRead : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some false)
      (header : SourceOfflineHeaderRun self pred tree intervals head before body after false) :
      SourceOfflineOuterRun self pred tree intervals reverse (index :: rest) before after false
  | next {index head : Int} {rest nodes : List Int} {body : Nat} {before scanned united after : OwnedHeap} {accepted : Bool}
      (headRead : readSubscript before.heap (.reference reverse) (.integer index) = some (.integer head))
      (guard : sourceOfflineSkip before.heap intervals head index = some false)
      (header : SourceOfflineHeaderRun self pred tree intervals head before body scanned true)
      (enumerate : deletionSetInts scanned.heap (.reference body) = some nodes)
      (unions : SourceOfflineUnionListRun self head nodes scanned united)
      (tail : SourceOfflineOuterRun self pred tree intervals reverse rest united after accepted) :
      SourceOfflineOuterRun self pred tree intervals reverse (index :: rest) before after accepted

theorem sourceOfflineOuterRun_memory {origin before after : OwnedHeap} {self pred tree intervals reverse : Nat}
    {indices : List Int} {accepted : Bool} (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none)
    (run : SourceOfflineOuterRun self pred tree intervals reverse indices before after accepted) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | skip headRead guard tail ih => exact ih memory
  | reject headRead guard header => exact sourceOfflineHeaderRun_memory memory selfFresh header
  | next headRead guard header enumerate unions tail ih =>
    exact ih (sourceOfflineUnionListRun_memory (sourceOfflineHeaderRun_memory memory selfFresh header) selfFresh unions)

inductive SourceOfflineTarjanRun (pred tree intervals reverse : Nat) (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | run {keys indices : List Int} {self forest : Nat} {constructed after : OwnedHeap} {verdict : Bool}
      (keysRead : sourceOfflineDictKeys before.heap pred = some keys)
      (constructor : SourceOfflineDsuConstructorRun self forest keys before constructed)
      (indicesRead : sourceOfflineDictKeys constructed.heap reverse = some indices)
      (loop : SourceOfflineOuterRun self pred tree intervals reverse indices.reverse constructed after verdict) :
      SourceOfflineTarjanRun pred tree intervals reverse before after verdict

theorem sourceOfflineTarjanRun_memory {before after : OwnedHeap} {pred tree intervals reverse : Nat} {verdict : Bool}
    (live : StorageLive before) (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) :
    SourceOfflinePrivateMemory before after := by
  cases run with
  | run keysRead constructor indicesRead loop =>
    have first := sourceOfflineDsuConstructorRun_memory (sourceOfflinePrivateMemory_start live) constructor
    exact sourceOfflineOuterRun_memory first.1 first.2 loop

theorem sourceOfflineTarjanRun_originalObjects {before after : OwnedHeap} {pred tree intervals reverse : Nat} {verdict : Bool}
    (live : StorageLive before) (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) :
    ExistingObjectFrame before.heap after.heap := (sourceOfflineTarjanRun_memory live run).objects

theorem sourceOfflineTarjanRun_ownedFrame {before after : OwnedHeap} {pred tree intervals reverse : Nat} {verdict : Bool}
    (live : StorageLive before) (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) :
    StoredRegionFrame before after (fun _ => True) := by
  have memory := sourceOfflineTarjanRun_memory live run
  intro address role owned member
  obtain ⟨object, typed⟩ := live address role owned
  exact ⟨memory.objects _ _ typed, (memory.owners _ _ owned).trans owned.symm⟩

theorem sourceOfflineTarjanRun_callerStorage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {verdict : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ GraphPayloadFrame before after := by
  have memory := sourceOfflineTarjanRun_memory storage.core.live run
  have allFrame := sourceOfflineTarjanRun_ownedFrame storage.core.live run
  have graphFrame : GraphPayloadFrame before after := fun address role owned member => allFrame address role owned trivial
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨⟨memory.live, sourceLnfTreeFields_afterFrame storage.core.fields memory.objects memory.owners,
    sourceLnfChildren_afterFrame storage.core.children memory.objects memory.owners,
    ⟨sourceLnfClock_afterFrame clock memory.objects memory.owners⟩⟩,
    graphPayloadFrame_registry storage.successors graphFrame, graphPayloadFrame_registry storage.predecessors graphFrame⟩, graphFrame⟩

theorem sourceOfflineTarjanRun_savedMemory {before after : OwnedHeap} {tree intervals reverse pred : Nat}
    {verdict : Bool} {snapshot : DfsRestoreInputs} (live : StorageLive before)
    (memory : SnapshotSavedMemory before snapshot)
    (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) : SnapshotSavedMemory after snapshot := by
  have frame := sourceOfflineTarjanRun_ownedFrame live run
  exact snapshotSavedMemory_privateFrame memory (fun address token owned => frame address (.privateStorage token) owned trivial)

theorem sourceOfflineTarjanRun_snapshotContents {before after : OwnedHeap} {tree intervals reverse pred : Nat}
    {verdict : Bool} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} (live : StorageLive before)
    (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceOfflineTarjanRun pred tree intervals reverse before after verdict) : DfsSnapshotContents after.heap snapshot data :=
  snapshotContents_existingObjects contents (sourceOfflineTarjanRun_originalObjects live run)

end LNF.Reducible.DfsD3
