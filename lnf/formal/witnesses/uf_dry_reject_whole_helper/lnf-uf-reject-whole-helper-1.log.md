Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[349/349] Compile LNF.Reducible.SourceUfDryRejectWholeHelper
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:108:5: warning: Variable name `childComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _childComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:470:86: error: don't know how to synthesize placeholder
context:
before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
outer : List Value
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState
childRows intervalRows : List UfSavedRow
childState interState rowState after : OwnedHeap
childRestore :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after
caller : readAttribute probed.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
dryField : readAttribute dryAfter.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.lp = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.lp = dryAfter.heap targets.lp
⊢ Option Value
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:465:104: error: unsolved goals
before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
outer : List Value
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState
childRows intervalRows : List UfSavedRow
childState interState rowState after : OwnedHeap
childRestore :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after
caller : readAttribute probed.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
dryField : readAttribute dryAfter.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.lp = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.lp = dryAfter.heap targets.lp
⊢ outer[6]? = some (Value.reference targets.lp) ∧
    outer[7]? = some (Value.reference saved.forestValues) ∧
      outer[8]? = some (Value.reference saved.linksList) ∧
        readAttribute after.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:524:5: warning: Variable name `childComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _childComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:525:5: warning: Variable name `intervalComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _intervalComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:816:21: warning: This simp argument is unused:
  OwnedHeap.mk.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:816:41: warning: This simp argument is unused:
  true_and

Hint: Omit it from the simp argument list.
  [apply] simp_all only [OwnedHeap.mk.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:919:5: warning: Variable name `childComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _childComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:920:5: warning: Variable name `intervalComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _intervalComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1200:80: error: don't know how to synthesize placeholder
context:
before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
outer : List Value
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState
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
dryFrame : readAttribute dryAfter.heap (Value.reference targets.tree) name = some (Value.reference target)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ Option Value
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1193:182: error: unsolved goals
before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
outer : List Value
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState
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
dryFrame : readAttribute dryAfter.heap (Value.reference targets.tree) name = some (Value.reference target)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ readAttribute final.heap (Value.reference targets.tree) name = some (Value.reference target)
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1496:5: warning: Variable name `lpOwned` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _lpOwned

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1509:5: warning: Variable name `outerUnpack` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _outerUnpack

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1512:5: warning: Variable name `childSelection` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _childSelection

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1516:5: warning: Variable name `intervalSelection` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _intervalSelection

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1520:5: warning: Variable name `childComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _childComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1521:5: warning: Variable name `intervalComplete` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _intervalComplete

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1632:82: error: don't know how to synthesize placeholder
context:
before captured registered inserted probed dryAfter cleaned : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
childRows intervalRows : List UfSavedRow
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
final : OwnedHeap
forestComplete : ∀ (key : Int), data.forest key ≠ none → key ∈ data.forestOrder
run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final
inputs :
  UfInsertionSavedMemory cleaned saved ∧
    UfInsertionOuterSavedMemory cleaned saved links ∧
      UfInsertionPayloadContents cleaned.heap saved data ∧
        cleaned.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          cleaned.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            cleaned.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents cleaned.heap links
originalChild :
  readAttribute before.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
callerFrame : probed.heap targets.tree = before.heap targets.tree
probedChild : readAttribute probed.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
dryChild : readAttribute dryAfter.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ Option Value
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1623:88: error: unsolved goals
before captured registered inserted probed dryAfter cleaned : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
childRows intervalRows : List UfSavedRow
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
final : OwnedHeap
forestComplete : ∀ (key : Int), data.forest key ≠ none → key ∈ data.forestOrder
run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final
inputs :
  UfInsertionSavedMemory cleaned saved ∧
    UfInsertionOuterSavedMemory cleaned saved links ∧
      UfInsertionPayloadContents cleaned.heap saved data ∧
        cleaned.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          cleaned.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            cleaned.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents cleaned.heap links
originalChild :
  readAttribute before.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
callerFrame : probed.heap targets.tree = before.heap targets.tree
probedChild : readAttribute probed.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
dryChild : readAttribute dryAfter.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ (readAttribute final.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
      readAttribute final.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
        readAttribute final.heap (Value.reference self) "dfs_revint" = some (Value.reference targets.reverse)) ∧
    (final.heap targets.parents = before.heap targets.parents ∧
        final.heap targets.types = before.heap targets.types ∧
          final.heap targets.counts = before.heap targets.counts ∧
            readAttribute final.heap (Value.reference self) "work" = some (Value.integer targets.work) ∧
              readAttribute final.heap (Value.reference self) "last_size" = some (Value.integer targets.lastSize) ∧
                readAttribute final.heap (Value.reference self) "loopParent" = some (Value.reference targets.parents) ∧
                  readAttribute final.heap (Value.reference self) "looptype" = some (Value.reference targets.types) ∧
                    readAttribute final.heap (Value.reference self) "loopcounts" =
                      some (Value.reference targets.counts)) ∧
      (UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
          final.heap targets.reverse = before.heap targets.reverse ∧
            final.heap targets.children = before.heap targets.children ∧
              (∀ (key : Int) (address : Nat),
                  data.childRefs key = some (Value.reference address) → final.heap address = before.heap address) ∧
                final.heap targets.intervals = before.heap targets.intervals ∧
                  ∀ (key : Int) (address : Nat),
                    data.intervalRefs key = some (Value.reference address) → final.heap address = before.heap address) ∧
        final.heap targets.forest = before.heap targets.forest ∧
          readAttribute final.heap (Value.reference self) "lp" = some (Value.reference targets.lp) ∧
            ∀ (key : Int) (item : Nat),
              data.forest key = some (Value.reference item) →
                sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
                  sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1723:82: error: don't know how to synthesize placeholder
context:
before captured registered inserted probed dryAfter cleaned : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
childRows intervalRows : List UfSavedRow
final : OwnedHeap
forestComplete : ∀ (key : Int), data.forest key ≠ none → key ∈ data.forestOrder
run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final
inputs :
  UfInsertionSavedMemory cleaned saved ∧
    UfInsertionOuterSavedMemory cleaned saved links ∧
      UfInsertionPayloadContents cleaned.heap saved data ∧
        cleaned.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          cleaned.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            cleaned.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents cleaned.heap links
originalChild :
  readAttribute before.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
callerFrame : probed.heap targets.tree = before.heap targets.tree
probedChild : readAttribute probed.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
dryChild : readAttribute dryAfter.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ Option Value
LNF/Reducible/SourceUfDryRejectWholeHelper.lean:1714:88: error: unsolved goals
before captured registered inserted probed dryAfter cleaned : OwnedHeap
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
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned
childRows intervalRows : List UfSavedRow
final : OwnedHeap
forestComplete : ∀ (key : Int), data.forest key ≠ none → key ∈ data.forestOrder
run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final
inputs :
  UfInsertionSavedMemory cleaned saved ∧
    UfInsertionOuterSavedMemory cleaned saved links ∧
      UfInsertionPayloadContents cleaned.heap saved data ∧
        cleaned.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          cleaned.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            cleaned.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents cleaned.heap links
originalChild :
  readAttribute before.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
callerFrame : probed.heap targets.tree = before.heap targets.tree
probedChild : readAttribute probed.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
dryChild : readAttribute dryAfter.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
cleanAttrs : String → Option Value
cleanOrder : List String
cleanTyped : dryAfter.heap targets.tree = some (Object.attributes cleanAttrs cleanOrder)
cleanHeap : cleaned.heap targets.tree = dryAfter.heap targets.tree
⊢ (readAttribute final.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
      readAttribute final.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
        readAttribute final.heap (Value.reference self) "dfs_revint" = some (Value.reference targets.reverse)) ∧
    (final.heap targets.parents = before.heap targets.parents ∧
        final.heap targets.types = before.heap targets.types ∧
          final.heap targets.counts = before.heap targets.counts ∧
            readAttribute final.heap (Value.reference self) "work" = some (Value.integer targets.work) ∧
              readAttribute final.heap (Value.reference self) "last_size" = some (Value.integer targets.lastSize) ∧
                readAttribute final.heap (Value.reference self) "loopParent" = some (Value.reference targets.parents) ∧
                  readAttribute final.heap (Value.reference self) "looptype" = some (Value.reference targets.types) ∧
                    readAttribute final.heap (Value.reference self) "loopcounts" =
                      some (Value.reference targets.counts)) ∧
      (UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
          final.heap targets.reverse = before.heap targets.reverse ∧
            final.heap targets.children = before.heap targets.children ∧
              (∀ (key : Int) (address : Nat),
                  data.childRefs key = some (Value.reference address) → final.heap address = before.heap address) ∧
                final.heap targets.intervals = before.heap targets.intervals ∧
                  ∀ (key : Int) (address : Nat),
                    data.intervalRefs key = some (Value.reference address) → final.heap address = before.heap address) ∧
        final.heap targets.forest = before.heap targets.forest ∧
          readAttribute final.heap (Value.reference self) "lp" = some (Value.reference targets.lp) ∧
            ∀ (key : Int) (item : Nat),
              data.forest key = some (Value.reference item) →
                sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
                  sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryRejectWholeHelper; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryRejectWholeHelper.log
