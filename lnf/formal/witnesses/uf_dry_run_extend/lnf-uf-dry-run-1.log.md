Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[312/312] Compile LNF.Reducible.SourceUfDryRunExtend
LNF/Reducible/SourceUfDryRunExtend.lean:30:84: error: unexpected token '='; expected ')', ',' or ':'
LNF/Reducible/SourceUfDryRunExtend.lean:306:7: error: unexpected token 'prefix'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfDryRunExtend.lean:306:7: error: Missing cases:
LNF/Reducible/SourceUfDryRunExtend.lean:305:45: error: unsolved goals
before captured registered inserted probed after : OwnedHeap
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
head : Int
seeds body : Nat
result : UfDryRunOutcome
dry :
  SourceUfDryRunExtendRun { self := self, tree := targets.tree, intervals := targets.intervals } head seeds probed after
    result body
⊢ UfInsertionPayloadContents after.heap saved data ∧
    after.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
      after.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
        UfSavedLinksContents after.heap links
LNF/Reducible/SourceUfDryRunExtend.lean:306:13: error: unexpected token ':='; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:309:52: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:310:43: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:310:73: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:311:43: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:311:75: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:312:63: error: unexpected token '.'; expected ':'
LNF/Reducible/SourceUfDryRunExtend.lean:313:13: error: unexpected token '.'; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryRunExtend; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryRunExtend.log
