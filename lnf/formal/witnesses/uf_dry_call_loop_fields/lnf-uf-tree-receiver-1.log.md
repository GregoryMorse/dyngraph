Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[336/336] Compile LNF.Reducible.SourceUfTreeReceiver
LNF/Reducible/SourceUfTreeReceiver.lean:61:48: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self successors predecessors token : Nat
targets : UfInsertionTargets
nodes : List Int
parentRole typeRole : StorageRole
attrs : String → Option Value
order : List String
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
different : targets.lp ≠ self
node✝ : Int
nodes✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
head :
  SourceUfAddNodeRun self successors predecessors targets.tree targets.children targets.intervals targets.reverse
    targets.parents targets.types targets.lp node✝ before✝ middle✝
tail : SourceUfRegisterNodesRun self successors predecessors targets nodes✝ middle✝ after✝
ih :
  MaintainedBackendStorage middle✝ targets.tree targets.children targets.intervals targets.reverse successors →
    GraphCellRegistry middle✝ predecessors →
      middle✝.owners targets.parents = some parentRole →
        middle✝.owners targets.types = some typeRole →
          middle✝.owners self = some (StorageRole.privateStorage token) →
            middle✝.heap targets.lp = some (Object.attributes attrs order) →
              sourceOfflineDsuForest middle✝.heap targets.lp = some targets.forest →
                middle✝.owners targets.forest = some (StorageRole.privateStorage 72) →
                  after✝.heap targets.tree = middle✝.heap targets.tree
storage : MaintainedBackendStorage before✝ targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before✝ predecessors
parentOwned : before✝.owners targets.parents = some parentRole
typeOwned : before✝.owners targets.types = some typeRole
selfOwned : before✝.owners self = some (StorageRole.privateStorage token)
lpTyped : before✝.heap targets.lp = some (Object.attributes attrs order)
forestRead : sourceOfflineDsuForest before✝.heap targets.lp = some targets.forest
forestOwned : before✝.owners targets.forest = some (StorageRole.privateStorage 72)
domain :
  MaintainedBackendStorage middle✝ targets.tree targets.children targets.intervals targets.reverse successors ∧
    GraphCellRegistry middle✝ predecessors ∧
      middle✝.heap targets.lp = before✝.heap targets.lp ∧
        ∀ (address : Nat) (role : StorageRole), before✝.owners address = some role → middle✝.owners address = some role
⊢ Heap
LNF/Reducible/SourceUfTreeReceiver.lean:82:5: warning: Variable name `lpOwned` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _lpOwned

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfTreeReceiver.lean:84:5: warning: Variable name `reads` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _reads

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfTreeReceiver.lean:85:5: warning: Variable name `items` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _items

Note: This linter can be disabled with `set_option linter.unusedVariables false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfTreeReceiver; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfTreeReceiver.log
