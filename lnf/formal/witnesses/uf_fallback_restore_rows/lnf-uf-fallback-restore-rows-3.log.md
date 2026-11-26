Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[566/567] Compile LNF.Reducible.SourceUfRestoreRuntimeTypes
[567/567] Compile LNF.Reducible.SourceUfFallbackRestoreRows
LNF/Reducible/SourceUfFallbackRestoreRows.lean:86:112: error: don't know how to synthesize placeholder for argument `right`
context:
before captured registered inserted probed : OwnedHeap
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
history :
  MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse successors before captured
current : MaintainedBackendStorage captured targets.tree targets.children targets.intervals targets.reverse successors
owners : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → captured.owners address = some role
predStorage :
  MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors
currentPred : GraphCellRegistry captured predecessors
frame : ExistingObjectFrame before.heap captured.heap
reg :
  MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
    GraphCellRegistry registered predecessors ∧
      SnapshotPayloadFrame captured registered ∧
        ∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → registered.owners address = some role
registeredStorage :
  CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors
insertedStorage :
  CallerGraphStorage inserted targets.tree targets.children targets.intervals targets.reverse successors predecessors
actual :
  CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    SnapshotPayloadFrame inserted probed ∧
      GraphPayloadFrame inserted probed ∧ probed.heap targets.tree = inserted.heap targets.tree
⊢ probed.owners self = some (StorageRole.privateStorage token)
LNF/Reducible/SourceUfFallbackRestoreRows.lean:63:57: error: unsolved goals
before captured registered inserted probed : OwnedHeap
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
history :
  MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse successors before captured
current : MaintainedBackendStorage captured targets.tree targets.children targets.intervals targets.reverse successors
owners : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → captured.owners address = some role
predStorage :
  MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors
currentPred : GraphCellRegistry captured predecessors
frame : ExistingObjectFrame before.heap captured.heap
reg :
  MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
    GraphCellRegistry registered predecessors ∧
      SnapshotPayloadFrame captured registered ∧
        ∀ (address : Nat) (role : StorageRole),
          captured.owners address = some role → registered.owners address = some role
registeredStorage :
  CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors
insertedStorage :
  CallerGraphStorage inserted targets.tree targets.children targets.intervals targets.reverse successors predecessors
actual :
  CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    SnapshotPayloadFrame inserted probed ∧
      GraphPayloadFrame inserted probed ∧ probed.heap targets.tree = inserted.heap targets.tree
⊢ SnapshotPayloadFrame captured probed ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      probed.owners self = some (StorageRole.privateStorage token)
LNF/Reducible/SourceUfFallbackRestoreRows.lean:164:9: error: unexpected token 'prefix'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfFallbackRestoreRows.lean:164:9: error: Missing cases:
LNF/Reducible/SourceUfFallbackRestoreRows.lean:136:79: error: unsolved goals
before captured registered inserted probed✝ entered failed cleaned after : OwnedHeap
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
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y registered inserted
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed✝
count cost : Int
_fallbackRead : readAttribute probed✝.heap (Value.reference self) "fallback_ops" = some (Value.integer count)
fallbackWrite : ownedTreeAttributeAssign probed✝ self "fallback_ops" (Value.integer (count + 1)) = some entered
_costRead : readAttribute entered.heap (Value.reference self) "last_size" = some (Value.integer cost)
fallback :
  SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse
    parents types lp forest none entered failed
hadSucc hadPred : Bool
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after
caller :
  SnapshotPayloadFrame captured probed✝ ∧
    CallerGraphStorage probed✝ targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      probed✝.owners self = some (StorageRole.privateStorage token)
probed :
  UfInsertionSavedMemory probed✝ saved ∧
    UfInsertionOuterSavedMemory probed✝ saved links ∧
      UfInsertionPayloadContents probed✝.heap saved data ∧
        probed✝.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          probed✝.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            probed✝.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents probed✝.heap links ∧
                CallerGraphStorage probed✝ targets.tree targets.children targets.intervals targets.reverse successors
                  predecessors
probedStorage :
  CallerGraphStorage probed✝ targets.tree targets.children targets.intervals targets.reverse successors predecessors
enteredLive : StorageLive entered
enteredRegistry : GraphCellRegistry entered successors
enteredOwner : entered.owners self = some (StorageRole.privateStorage token)
memory : UfInsertionSavedMemory captured saved
contents : UfInsertionPayloadContents captured.heap saved data
dictionary :
  ∀ (address : Nat) (entries : Int → Option Value) (order : List Int) (key : Nat),
    captured.heap address = some (Object.dictionary entries order) →
      captured.owners address = some (StorageRole.privateStorage key) →
        SnapshotPayloadRegion (StorageRole.privateStorage key) → after.heap address = captured.heap address
⊢ after.heap saved.childRows = captured.heap saved.childRows ∧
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
LNF/Reducible/SourceUfFallbackRestoreRows.lean:164:15: error: unexpected token ':='; expected ':'
LNF/Reducible/SourceUfFallbackRestoreRows.lean:180:15: error: unexpected token ':='; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackRestoreRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackRestoreRows.log
