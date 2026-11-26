Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[576/576] Compile LNF.Reducible.SourceUfFallbackSequenceMemory
LNF/Reducible/SourceUfFallbackSequenceMemory.lean:107:22: error(lean.unknownIdentifier): Unknown identifier `ufInsertionSavedMemory_privateFrame`
LNF/Reducible/SourceUfFallbackSequenceMemory.lean:51:46: error: unsolved goals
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
afterReverse : OwnedHeap
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse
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
savedIntervalInter : interState.heap saved.dfs.intervals = childState.heap saved.dfs.intervals
oldIntervalInter : interState.heap saved.intervalRows = childState.heap saved.intervalRows
protectedDictionary : interState.heap saved.intervalRows = captured.heap saved.intervalRows
intervalNormalized :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals intervalRows) interState restored ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
        readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.intervals row.key = some row.values
intervalSelection :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.intervals row.key = some row.values
history :
  MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse successors before captured
childTargetCaptured : captured.owners targets.children = some StorageRole.childDictionary
interFrame : PrivateStorageFrame childState interState
interRegistry : TreeFieldRegistry interState targets.tree
interOwners : interState.owners = childState.owners
interMemory : SnapshotSavedMemory interState saved.dfs
intervalOwnersCaptured :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      captured.owners row.row = some (StorageRole.intervalList row.key)
intervalOwners :
  ∀ (row : UfSavedRow),
    row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      interState.owners row.row = some (StorageRole.intervalList row.key)
clock : TimestampStorage before.owners before.heap (Value.reference targets.intervals) (Value.reference targets.reverse)
intervalOwnerBefore : before.owners targets.intervals = some StorageRole.intervalDictionary
reverseOwnerBefore : before.owners targets.reverse = some StorageRole.reverseDictionary
intervalOwnerCaptured : captured.owners targets.intervals = some StorageRole.intervalDictionary
reverseOwnerCaptured : captured.owners targets.reverse = some StorageRole.reverseDictionary
intervalTarget : interState.owners targets.intervals = some StorageRole.intervalDictionary
intervalFrame :
  PrivateStorageFrame interState restored ∧
    TreeFieldRegistry restored targets.tree ∧ restored.owners = interState.owners
rowOwners :
  ∀ (address : Nat) (role : StorageRole), captured.owners address = some role → restored.owners address = some role
reverseTarget : restored.owners targets.reverse = some StorageRole.reverseDictionary
reverseFrame : PrivateStorageFrame restored afterReverse
suffixFrame : PrivateStorageFrame childState afterReverse
⊢ TreeFieldRegistry afterReverse targets.tree ∧
    UfInsertionSavedMemory afterReverse saved ∧
      (∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → afterReverse.owners address = some role) ∧
        PrivateStorageFrame after afterReverse
LNF/Reducible/SourceUfFallbackSequenceMemory.lean:76:14: warning: This simp argument is unused:
  restoreTemporaryRole

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfFallbackSequenceMemory.lean:76:47: warning: This simp argument is unused:
  restoreTemporaryRole

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfFallbackSequenceMemory.lean:76:80: warning: This simp argument is unused:
  restoreTemporaryRole

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackSequenceMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackSequenceMemory.log
