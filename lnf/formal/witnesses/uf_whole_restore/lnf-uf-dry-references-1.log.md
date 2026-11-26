Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[338/338] Compile LNF.Reducible.SourceUfDryCallRestoreReferences
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:85:7: error: unexpected token 'prefix'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:85:7: error: Missing cases:
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:83:99: error: unsolved goals
before captured registered inserted probed dryAfter prefixState : OwnedHeap
self successors predecessors token : Nat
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
body : Nat
result : UfDryRunOutcome
dry :
  SourceUfDryCallRun { self := self, tree := targets.tree, intervals := targets.intervals } x y probed dryAfter result
    body
outer : List Value
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState
childRows intervalRows : List UfSavedRow
childState interState rowState after : OwnedHeap
childSelection :
  ∀ (row : UfSavedRow),
    row ∈ childRows →
      readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.children row.key = some row.values
intervalSelection :
  ∀ (row : UfSavedRow),
    row ∈ intervalRows →
      readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.intervals row.key = some row.values
childComplete : ∀ (key : Int), data.childRefs key ≠ none → key ∈ data.childOrder
intervalComplete : ∀ (key : Int), data.intervalRefs key ≠ none → key ∈ data.intervalOrder
childRestore :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after
forestAfter : OwnedHeap
forestRun : SourceUfForestRestoreRun self outer after forestAfter
final : OwnedHeap
loopRun : SourceUfLoopRestoreRun self outer forestAfter final
inputs :
  UfInsertionSavedMemory dryAfter saved ∧
    UfInsertionOuterSavedMemory dryAfter saved links ∧
      UfInsertionPayloadContents dryAfter.heap saved data ∧
        dryAfter.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          dryAfter.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            dryAfter.heap saved.linksList =
                some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents dryAfter.heap links
⊢ readAttribute final.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
    readAttribute final.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
      readAttribute final.heap (Value.reference self) "dfs_revint" = some (Value.reference targets.reverse)
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:85:13: error: unexpected token ':='; expected ':'
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:87:45: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:90:45: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryCallRestoreReferences.lean:93:45: error: unexpected token '.'; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallRestoreReferences; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallRestoreReferences.log
