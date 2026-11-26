Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[316/316] Compile LNF.Reducible.SourceUfDryCallRestoreRows
LNF/Reducible/SourceUfDryCallRestoreRows.lean:42:5: warning: Variable name `reads` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _reads

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryCallRestoreRows.lean:43:5: warning: Variable name `items` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _items

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfDryCallRestoreRows.lean:133:58: error: unsolved goals
before captured registered inserted probed dryAfter after : OwnedHeap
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
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after
caller :
  SnapshotPayloadFrame captured probed ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors
memory : UfInsertionSavedMemory captured saved
contents : UfInsertionPayloadContents captured.heap saved data
dictionary :
  ∀ (address : Nat) (entries : Int → Option Value) (order : List Int),
    captured.heap address = some (Object.dictionary entries order) →
      captured.owners address = some (StorageRole.privateStorage 30) → after.heap address = captured.heap address
array :
  ∀ (address : Nat) (values : List Value) (key : Nat),
    captured.heap address = some (Object.array values) →
      captured.owners address = some (StorageRole.privateStorage key) →
        SnapshotPayloadRegion (StorageRole.privateStorage key) → after.heap address = captured.heap address
⊢ match restoreTemporaryRole with
  | StorageRole.privateStorage token => token = 7 ∨ token = 30 ∨ token = 31 ∨ token = 32 ∨ token = 33 ∨ token = 34
  | x => False
LNF/Reducible/SourceUfDryCallRestoreRows.lean:137:59: error: unsolved goals
before captured registered inserted probed dryAfter after : OwnedHeap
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
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after
caller :
  SnapshotPayloadFrame captured probed ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors
memory : UfInsertionSavedMemory captured saved
contents : UfInsertionPayloadContents captured.heap saved data
dictionary :
  ∀ (address : Nat) (entries : Int → Option Value) (order : List Int),
    captured.heap address = some (Object.dictionary entries order) →
      captured.owners address = some (StorageRole.privateStorage 30) → after.heap address = captured.heap address
array :
  ∀ (address : Nat) (values : List Value) (key : Nat),
    captured.heap address = some (Object.array values) →
      captured.owners address = some (StorageRole.privateStorage key) →
        SnapshotPayloadRegion (StorageRole.privateStorage key) → after.heap address = captured.heap address
childDictionary : after.heap saved.dfs.children = captured.heap saved.dfs.children
⊢ match restoreTemporaryRole with
  | StorageRole.privateStorage token => token = 7 ∨ token = 30 ∨ token = 31 ∨ token = 32 ∨ token = 33 ∨ token = 34
  | x => False

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallRestoreRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallRestoreRows.log
