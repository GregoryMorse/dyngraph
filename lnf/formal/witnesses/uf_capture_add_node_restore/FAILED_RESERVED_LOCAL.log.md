Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[305/305] Compile LNF.Reducible.SourceUfCaptureAddNodeRestore
LNF/Reducible/SourceUfCaptureAddNodeRestore.lean:66:7: error: unexpected token 'protected'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfCaptureAddNodeRestore.lean:66:7: error: Missing cases:
LNF/Reducible/SourceUfCaptureAddNodeRestore.lean:54:52: error: unsolved goals
before captured registered : OwnedHeap
self successors predecessors : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
node : Int
parentRole typeRole selfRole : StorageRole
attrs : String → Option Value
attrOrder : List String
data : UfInsertionPayload
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners targets.parents = some parentRole
typeOwned : before.owners targets.types = some typeRole
selfOwned : before.owners self = some selfRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion selfRole
lpTyped : before.heap targets.lp = some (Object.attributes attrs attrOrder)
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration :
  SourceUfAddNodeRun self successors predecessors targets.tree targets.children targets.intervals targets.reverse
    targets.parents targets.types targets.lp node captured registered
history :
  MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse successors before captured
current : MaintainedBackendStorage captured targets.tree targets.children targets.intervals targets.reverse successors
owners : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → captured.owners address = some role
frame : ExistingObjectFrame before.heap captured.heap
pred : GraphCellRegistry captured predecessors
lpCurrent : captured.heap targets.lp = some (Object.attributes attrs attrOrder)
forestRead : sourceOfflineDsuForest captured.heap targets.lp = some targets.forest
memory : UfInsertionSavedMemory captured saved
outer : UfInsertionOuterSavedMemory captured saved links
payload : UfInsertionPayloadContents captured.heap saved data
linksData :
  UfCapturedLinksReads before.heap links ∧
    captured.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
      UfSavedLinksContents captured.heap links ∧
        UfCapturedForestRefs before.heap targets.forest links ∧ List.map UfSavedLink.key links = data.forestOrder
⊢ UfInsertionSavedMemory registered saved ∧
    registered.heap saved.forestValues = some (Object.dictionary data.forest data.forestOrder) ∧
      registered.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
        UfSavedLinksContents registered.heap links ∧
          UfCapturedLinksReads before.heap links ∧
            UfCapturedForestRefs before.heap targets.forest links ∧ List.map UfSavedLink.key links = data.forestOrder
LNF/Reducible/SourceUfCaptureAddNodeRestore.lean:66:16: error: unexpected token ':='; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfCaptureAddNodeRestore.lean:80:14: error: unexpected token '_'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfCaptureAddNodeRestore; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfCaptureAddNodeRestore.log
