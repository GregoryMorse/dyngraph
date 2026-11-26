Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[337/337] Compile LNF.Reducible.SourceUfDryCallLoopFields
LNF/Reducible/SourceUfDryCallLoopFields.lean:63:46: error: Application type mismatch: The argument
  probedField
has type
  readAttribute probed.heap (Value.reference targets.tree) name = some (Value.reference target)
but is expected to have type
  ?m.137 ≠ "parent"
in the application
  sourceUfDryCall_namedField probedField
LNF/Reducible/SourceUfDryCallLoopFields.lean:59:182: error: unsolved goals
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
name : String
target : Nat
field : readAttribute before.heap (Value.reference targets.tree) name = some (Value.reference target)
nonParent : name ≠ "parent"
nonRank : name ≠ "rank"
nonTree : name ≠ "dfs_tree"
nonIntervals : name ≠ "dfs_int"
nonReverse : name ≠ "dfs_revint"
nonLp : name ≠ "lp"
nonLoopParent : name ≠ "loopParent"
nonType : name ≠ "looptype"
nonCount : name ≠ "loopcounts"
nonWork : name ≠ "work"
nonSize : name ≠ "last_size"
caller : probed.heap targets.tree = before.heap targets.tree
probedField : readAttribute probed.heap (Value.reference targets.tree) name = some (Value.reference target)
⊢ readAttribute final.heap (Value.reference targets.tree) name = some (Value.reference target)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallLoopFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallLoopFields.log
