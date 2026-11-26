Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[571/572] Compile LNF.Reducible.SourceUfFallbackChildEntry
LNF/Reducible/SourceUfFallbackChildEntry.lean:72:5: warning: Variable name `reads` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _reads

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfFallbackChildEntry.lean:73:5: warning: Variable name `items` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _items

Note: This linter can be disabled with `set_option linter.unusedVariables false`
[572/572] Compile LNF.Reducible.SourceUfFallbackIntervalRows
LNF/Reducible/SourceUfFallbackIntervalRows.lean:73:5: error: unsolved goals
before captured registered inserted probed entered failed cleaned after : OwnedHeap
layout : TreeConstructorLayout
sources allsources stack visited intervals reverse parents types lp forest self successors predecessors token : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
data : UfInsertionPayload
x y : Int
parentRole typeRole : StorageRole
attrs : String → Option Value
order : List String
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners targets.parents = some parentRole
typeOwned : before.owners targets.types = some typeRole
selfOwned : before.owners self = some (StorageRole.privateStorage token)
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
lpTyped : before.heap targets.lp = some (Object.attributes attrs order)
different : targets.lp ≠ self
lpOwned : before.owners targets.lp = some (StorageRole.privateStorage 71)
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y registered inserted
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed
count cost : Int
_fallbackRead : readAttribute probed.heap (Value.reference self) "fallback_ops" = some (Value.integer count)
fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (Value.integer (count + 1)) = some entered
_costRead : readAttribute entered.heap (Value.reference self) "last_size" = some (Value.integer cost)
fallback :
  SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse
    parents types lp forest none entered failed
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after
childRows intervalRows : List UfSavedRow
childState interState restored : OwnedHeap
childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored
contents : UfInsertionPayloadContents captured.heap saved data
frames :
  after.heap saved.childRows = captured.heap saved.childRows ∧
    after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
      after.heap saved.dfs.children = captured.heap saved.dfs.children ∧
        after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals ∧
          (∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.children row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source) ∧
            ∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source
inputs :
  UfInsertionSavedMemory after saved ∧
    UfInsertionOuterSavedMemory after saved links ∧
      UfInsertionPayloadContents after.heap saved data ∧
        after.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          after.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            after.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents after.heap links ∧
                readAttribute after.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
                  readAttribute after.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
                    readAttribute after.heap (Value.reference self) "dfs_revint" =
                      some (Value.reference targets.reverse)
childNormalized :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children childRows) after childState ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.children childRows →
        readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.children row.key = some row.values
childSelection :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.children row.key = some row.values
childMemory :
  TreeFieldRegistry childState targets.tree ∧
    UfInsertionSavedMemory childState saved ∧
      (∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → childState.owners address = some role) ∧
        PrivateStorageFrame after childState ∧
          childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
            ∀ (intervalRows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ intervalRows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ intervalRows → childState.heap row.source = captured.heap row.source
childResult :
  childState.heap targets.children = before.heap targets.children ∧
    ∀ (key : Int) (address : Nat),
      data.childRefs key = some (Value.reference address) → childState.heap address = before.heap address
childOwnersCaptured :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      captured.owners row.row = some (StorageRole.childList row.key)
childOwners :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      childState.owners row.row = some (StorageRole.childList row.key)
childDomain :
  UfOriginalRowsReads before.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
    UfSavedRowsContents captured.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
      UfSavedRowsSeparate (ufNormalizeSavedRows data.dfs.children childRows)
childReads : UfOriginalRowsReads childState.heap (ufNormalizeSavedRows data.dfs.children childRows)
savedIntervalOwner : childState.owners saved.dfs.intervals = some restoreTemporaryRole
savedIntervalChild : childState.heap saved.dfs.intervals = captured.heap saved.dfs.intervals
⊢ ¬restoreTemporaryRole = StorageRole.parentDictionary
LNF/Reducible/SourceUfFallbackIntervalRows.lean:73:15: error: unsolved goals
before captured registered inserted probed entered failed cleaned after : OwnedHeap
layout : TreeConstructorLayout
sources allsources stack visited intervals reverse parents types lp forest self successors predecessors token : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
data : UfInsertionPayload
x y : Int
parentRole typeRole : StorageRole
attrs : String → Option Value
order : List String
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners targets.parents = some parentRole
typeOwned : before.owners targets.types = some typeRole
selfOwned : before.owners self = some (StorageRole.privateStorage token)
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
lpTyped : before.heap targets.lp = some (Object.attributes attrs order)
different : targets.lp ≠ self
lpOwned : before.owners targets.lp = some (StorageRole.privateStorage 71)
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y registered inserted
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed
count cost : Int
_fallbackRead : readAttribute probed.heap (Value.reference self) "fallback_ops" = some (Value.integer count)
fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (Value.integer (count + 1)) = some entered
_costRead : readAttribute entered.heap (Value.reference self) "last_size" = some (Value.integer cost)
fallback :
  SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse
    parents types lp forest none entered failed
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after
childRows intervalRows : List UfSavedRow
childState interState restored : OwnedHeap
childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored
contents : UfInsertionPayloadContents captured.heap saved data
frames :
  after.heap saved.childRows = captured.heap saved.childRows ∧
    after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
      after.heap saved.dfs.children = captured.heap saved.dfs.children ∧
        after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals ∧
          (∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.children row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source) ∧
            ∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source
inputs :
  UfInsertionSavedMemory after saved ∧
    UfInsertionOuterSavedMemory after saved links ∧
      UfInsertionPayloadContents after.heap saved data ∧
        after.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          after.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            after.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents after.heap links ∧
                readAttribute after.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
                  readAttribute after.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
                    readAttribute after.heap (Value.reference self) "dfs_revint" =
                      some (Value.reference targets.reverse)
childNormalized :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children childRows) after childState ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.children childRows →
        readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.children row.key = some row.values
childSelection :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.children row.key = some row.values
childMemory :
  TreeFieldRegistry childState targets.tree ∧
    UfInsertionSavedMemory childState saved ∧
      (∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → childState.owners address = some role) ∧
        PrivateStorageFrame after childState ∧
          childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
            ∀ (intervalRows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ intervalRows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ intervalRows → childState.heap row.source = captured.heap row.source
childResult :
  childState.heap targets.children = before.heap targets.children ∧
    ∀ (key : Int) (address : Nat),
      data.childRefs key = some (Value.reference address) → childState.heap address = before.heap address
childOwnersCaptured :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      captured.owners row.row = some (StorageRole.childList row.key)
childOwners :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      childState.owners row.row = some (StorageRole.childList row.key)
childDomain :
  UfOriginalRowsReads before.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
    UfSavedRowsContents captured.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
      UfSavedRowsSeparate (ufNormalizeSavedRows data.dfs.children childRows)
childReads : UfOriginalRowsReads childState.heap (ufNormalizeSavedRows data.dfs.children childRows)
savedIntervalOwner : childState.owners saved.dfs.intervals = some restoreTemporaryRole
savedIntervalChild : childState.heap saved.dfs.intervals = captured.heap saved.dfs.intervals
⊢ ¬restoreTemporaryRole = StorageRole.rootChildren
LNF/Reducible/SourceUfFallbackIntervalRows.lean:73:25: error: unsolved goals
before captured registered inserted probed entered failed cleaned after : OwnedHeap
layout : TreeConstructorLayout
sources allsources stack visited intervals reverse parents types lp forest self successors predecessors token : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
data : UfInsertionPayload
x y : Int
parentRole typeRole : StorageRole
attrs : String → Option Value
order : List String
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners targets.parents = some parentRole
typeOwned : before.owners targets.types = some typeRole
selfOwned : before.owners self = some (StorageRole.privateStorage token)
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
lpTyped : before.heap targets.lp = some (Object.attributes attrs order)
different : targets.lp ≠ self
lpOwned : before.owners targets.lp = some (StorageRole.privateStorage 71)
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y registered inserted
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed
count cost : Int
_fallbackRead : readAttribute probed.heap (Value.reference self) "fallback_ops" = some (Value.integer count)
fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (Value.integer (count + 1)) = some entered
_costRead : readAttribute entered.heap (Value.reference self) "last_size" = some (Value.integer cost)
fallback :
  SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse
    parents types lp forest none entered failed
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after
childRows intervalRows : List UfSavedRow
childState interState restored : OwnedHeap
childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored
contents : UfInsertionPayloadContents captured.heap saved data
frames :
  after.heap saved.childRows = captured.heap saved.childRows ∧
    after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
      after.heap saved.dfs.children = captured.heap saved.dfs.children ∧
        after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals ∧
          (∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.children row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source) ∧
            ∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source
inputs :
  UfInsertionSavedMemory after saved ∧
    UfInsertionOuterSavedMemory after saved links ∧
      UfInsertionPayloadContents after.heap saved data ∧
        after.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          after.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            after.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents after.heap links ∧
                readAttribute after.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
                  readAttribute after.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
                    readAttribute after.heap (Value.reference self) "dfs_revint" =
                      some (Value.reference targets.reverse)
childNormalized :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children childRows) after childState ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.children childRows →
        readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.children row.key = some row.values
childSelection :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.children row.key = some row.values
childMemory :
  TreeFieldRegistry childState targets.tree ∧
    UfInsertionSavedMemory childState saved ∧
      (∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → childState.owners address = some role) ∧
        PrivateStorageFrame after childState ∧
          childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
            ∀ (intervalRows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ intervalRows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ intervalRows → childState.heap row.source = captured.heap row.source
childResult :
  childState.heap targets.children = before.heap targets.children ∧
    ∀ (key : Int) (address : Nat),
      data.childRefs key = some (Value.reference address) → childState.heap address = before.heap address
childOwnersCaptured :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      captured.owners row.row = some (StorageRole.childList row.key)
childOwners :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      childState.owners row.row = some (StorageRole.childList row.key)
childDomain :
  UfOriginalRowsReads before.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
    UfSavedRowsContents captured.heap (ufNormalizeSavedRows data.dfs.children childRows) ∧
      UfSavedRowsSeparate (ufNormalizeSavedRows data.dfs.children childRows)
childReads : UfOriginalRowsReads childState.heap (ufNormalizeSavedRows data.dfs.children childRows)
savedIntervalOwner : childState.owners saved.dfs.intervals = some restoreTemporaryRole
savedIntervalChild : childState.heap saved.dfs.intervals = captured.heap saved.dfs.intervals
⊢ ¬restoreTemporaryRole = StorageRole.levelDictionary

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackIntervalRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackIntervalRows.log
