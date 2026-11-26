module

public import LNF.Reducible.SourceDfsSnapshotRestoreData

public section

/-! Snapshot source operations PRODUCE maintained history. Temporary type and
    owner derive from successful fresh allocation/write and preceding storage;
    no compiled snapshot history or current/after interface certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotListCopyLoop_history {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {keys : List Int} {family : Int → StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners temporary = some restoreTemporaryRole)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | step item copy tail ih =>
    cases copy with
    | copy reference read allocate assign =>
      have currentOwner := (allocateOwned_old_frame storage.core.live owned allocate).2.trans owned
      obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType assign
      have allowed : MaintainedAuxiliaryRole restoreTemporaryRole := .auxiliary (by decide) (by decide)
      have first : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
        .allocate allocate (.otherWrite typed currentOwner allowed assign (.done _))
      exact maintainedBackendHistory_trans first (ih (maintainedHistory_projection storage first) currentOwner)

theorem snapshotComprehension_history {before after : OwnedHeap} {tree children intervals reverse graph source temporary : Nat}
    {family : Int → StorageRole} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceListComprehensionRun source temporary family before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | build items allocate loop =>
    exact .allocate allocate (snapshotListCopyLoop_history (maintainedStorage_allocate storage allocate)
      (allocateOwned_new_role allocate).1 loop)

theorem snapshotShallow_history {before after : OwnedHeap} {tree children intervals reverse graph source target : Nat}
    (run : SourceSnapshotShallowDictionaryRun source target before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | copy read allocate => exact .allocate allocate (.done _)

theorem snapshotList_history {before after : OwnedHeap} {tree children intervals reverse graph source target : Nat}
    (run : SourceSnapshotListRun source target before after) : MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | copy read allocate => exact .allocate allocate (.done _)

theorem snapshotLevel_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {value : Value}
    (run : SourceSnapshotLevelRun tree before value after) : MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | skipped => exact .done _
  | enabled flag field copy => exact snapshotShallow_history copy

theorem sourceDfsSnapshot_history {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple =>
    have first := snapshotComprehension_history storage child
    have second := snapshotShallow_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) parent
    have third := snapshotList_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) roots
    have fourth := snapshotLevel_history (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) level
    have start := maintainedBackendHistory_trans first (maintainedBackendHistory_trans second (maintainedBackendHistory_trans third fourth))
    have fifth := snapshotComprehension_history (maintainedHistory_projection storage start) clock
    have sixth := snapshotShallow_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) rev
    exact maintainedBackendHistory_trans start (maintainedBackendHistory_trans fifth
      (maintainedBackendHistory_trans sixth (.allocate returnTuple (.done _))))

theorem sourceDfsSnapshot_sourceHistory {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    SourceMaintainedHistory tree children intervals reverse graph before after :=
  sourceMaintainedHistory_ofPrimitives (sourceDfsSnapshot_history storage run)

theorem sourceDfsSnapshot_maintained {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    MaintainedBackendStorage after tree children intervals reverse graph := maintainedHistory_projection storage (sourceDfsSnapshot_history storage run)

end LNF.Reducible.DfsD3
