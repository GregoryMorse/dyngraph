module

public import LNF.Reducible.SourceDfsRestorePrivateFrame

public section

/-! Saved snapshot roles/cells derive from the ACTUAL capture allocations.
    Roles only annotate the existing logical heap; no new runtime layer.
    Private-frame transport applies to proved source frames, not certificates
    accepted as a whole caller/rejection theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotLevelOwned (owners : StorageOwners) : Value → Prop
  | .none => True
  | .reference address => owners address = some (.privateStorage 30)
  | _ => False

structure SnapshotSavedMemory (state : OwnedHeap) (snapshot : DfsRestoreInputs) : Prop where
  childrenOwned : state.owners snapshot.children = some restoreTemporaryRole
  childCells : ArrayCellRegistry state snapshot.children (fun _ => .privateStorage 33)
  parentsOwned : state.owners snapshot.parents = some (.privateStorage 30)
  rootsOwned : state.owners snapshot.roots = some (.privateStorage 31)
  levelOwned : SnapshotLevelOwned state.owners snapshot.level
  intervalsOwned : state.owners snapshot.intervals = some restoreTemporaryRole
  intervalCells : ArrayCellRegistry state snapshot.intervals (fun _ => .privateStorage 34)
  reverseOwned : state.owners snapshot.reverse = some (.privateStorage 30)

theorem snapshotRegistry_existingFrameOwners {before after : OwnedHeap} {dictionary : Nat} {family : Int → StorageRole}
    (registry : ArrayCellRegistry before dictionary family) (frame : ExistingObjectFrame before.heap after.heap)
    (owners : ∀ address role, before.owners address = some role → after.owners address = some role) :
    ArrayCellRegistry after dictionary family := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have dictionaryFrame := frame _ _ typed
  refine ⟨⟨entries, order, dictionaryFrame.trans typed⟩, ?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript, dictionaryFrame] using read
  obtain ⟨cell, values, reference, owned, array⟩ := registry.cells key value old
  exact ⟨cell, values, reference, owners _ _ owned, (frame _ _ array).trans array⟩

theorem snapshotRegistry_privateFrame {before after : OwnedHeap} {dictionary dictionaryToken cellToken : Nat}
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken)) (frame : PrivateStorageFrame before after) :
    ArrayCellRegistry after dictionary (fun _ => .privateStorage cellToken) := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have dictionaryFrame := frame _ _ owned
  refine ⟨⟨entries, order, dictionaryFrame.1.trans typed⟩, ?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript, dictionaryFrame.1] using read
  obtain ⟨cell, values, reference, cellOwned, array⟩ := registry.cells key value old
  have cellFrame := frame _ _ cellOwned
  exact ⟨cell, values, reference, cellFrame.2.trans cellOwned, cellFrame.1.trans array⟩

theorem snapshotLevelOwned_ownerTransport {before after : StorageOwners} {value : Value}
    (owned : SnapshotLevelOwned before value)
    (transport : ∀ address role, before address = some role → after address = some role) : SnapshotLevelOwned after value := by
  cases value <;> try exact owned
  exact transport _ _ owned

theorem snapshotSavedMemory_privateFrame {before after : OwnedHeap} {snapshot : DfsRestoreInputs}
    (saved : SnapshotSavedMemory before snapshot) (frame : PrivateStorageFrame before after) : SnapshotSavedMemory after snapshot := by
  have level : SnapshotLevelOwned after.owners snapshot.level := by
    have original := saved.levelOwned
    cases value : snapshot.level <;> simp [SnapshotLevelOwned, value] at original ⊢
    exact (frame _ 30 original).2.trans original
  exact ⟨(frame _ 7 saved.childrenOwned).2.trans saved.childrenOwned,
    snapshotRegistry_privateFrame saved.childCells saved.childrenOwned frame,
    (frame _ 30 saved.parentsOwned).2.trans saved.parentsOwned,
    (frame _ 31 saved.rootsOwned).2.trans saved.rootsOwned, level,
    (frame _ 7 saved.intervalsOwned).2.trans saved.intervalsOwned,
    snapshotRegistry_privateFrame saved.intervalCells saved.intervalsOwned frame,
    (frame _ 30 saved.reverseOwned).2.trans saved.reverseOwned⟩

theorem snapshotShallow_targetOwner {before after : OwnedHeap} {source target : Nat}
    (run : SourceSnapshotShallowDictionaryRun source target before after) : after.owners target = some (.privateStorage 30) := by
  cases run with
  | copy read allocate => exact (allocateOwned_new_role allocate).1

theorem snapshotList_targetOwner {before after : OwnedHeap} {source target : Nat}
    (run : SourceSnapshotListRun source target before after) : after.owners target = some (.privateStorage 31) := by
  cases run with
  | copy read allocate => exact (allocateOwned_new_role allocate).1

theorem snapshotLevel_targetOwner {before after : OwnedHeap} {tree : Nat} {value : Value}
    (run : SourceSnapshotLevelRun tree before value after) : SnapshotLevelOwned after.owners value := by
  cases run with
  | skipped => trivial
  | enabled flag field copy => exact snapshotShallow_targetOwner copy

theorem sourceDfsSnapshot_savedMemory {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : SnapshotSavedMemory after snapshot := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple =>
    have h1 := snapshotComprehension_history storage child
    have h2 := snapshotShallow_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) parent
    have h3 := snapshotList_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) roots
    have h4 := snapshotLevel_history (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) level
    have start := maintainedBackendHistory_trans h1 (maintainedBackendHistory_trans h2 (maintainedBackendHistory_trans h3 h4))
    have h5 := snapshotComprehension_history (maintainedHistory_projection storage start) clock
    have h6 := snapshotShallow_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) rev
    have h7 : MaintainedBackendHistory tree children intervals reverse graph _ _ := .allocate returnTuple (.done _)
    have late6 := maintainedBackendHistory_trans h6 h7
    have late5 := maintainedBackendHistory_trans h5 late6
    have late4 := maintainedBackendHistory_trans h4 late5
    have late3 := maintainedBackendHistory_trans h3 late4
    have late2 := maintainedBackendHistory_trans h2 late3
    have s1 := maintainedHistory_projection storage h1
    have s2 := maintainedHistory_projection s1 h2
    have s3 := maintainedHistory_projection s2 h3
    have s4 := maintainedHistory_projection s3 h4
    have s5 := maintainedHistory_projection s4 h5
    have s6 := maintainedHistory_projection s5 h6
    have childOutput := sourceListComprehension_maintained storage child
    have intervalOutput := sourceListComprehension_maintained s4 clock
    have childrenLate := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parent)
      (existingObjects_trans (sourceSnapshotList_existingFrame roots) (existingObjects_trans (sourceSnapshotLevel_existingFrame level)
        (existingObjects_trans (sourceListComprehension_existingFrame clock)
          (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame rev) (allocateOwned_existingObjects returnTuple)))))
    have intervalsLate := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame rev) (allocateOwned_existingObjects returnTuple)
    exact ⟨maintainedHistory_oldOwners s1 late2 _ _ childOutput.2.2,
      snapshotRegistry_existingFrameOwners childOutput.2.1 childrenLate (maintainedHistory_oldOwners s1 late2),
      maintainedHistory_oldOwners s2 late3 _ _ (snapshotShallow_targetOwner parent),
      maintainedHistory_oldOwners s3 late4 _ _ (snapshotList_targetOwner roots),
      snapshotLevelOwned_ownerTransport (snapshotLevel_targetOwner level) (maintainedHistory_oldOwners s4 late5),
      maintainedHistory_oldOwners s5 late6 _ _ intervalOutput.2.2,
      snapshotRegistry_existingFrameOwners intervalOutput.2.1 intervalsLate (maintainedHistory_oldOwners s5 late6),
      maintainedHistory_oldOwners s6 h7 _ _ (snapshotShallow_targetOwner rev)⟩

end LNF.Reducible.DfsD3
