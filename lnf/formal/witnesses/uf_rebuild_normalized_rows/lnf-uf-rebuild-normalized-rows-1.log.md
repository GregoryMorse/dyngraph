Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[584/584] Compile LNF.Reducible.SourceUfRebuildNormalizedRows
LNF/Reducible/SourceUfRebuildNormalizedRows.lean:113:4: error: Type mismatch
  (Object.dictionary.inj (Option.some.inj (Eq.trans (Eq.symm reads.intervals) reads.dfs.intervalData.typed))).right
has type
  data.intervalOrder = data.dfs.intervalOrder
but is expected to have type
  data.intervalOrder = data.dfs.childOrder
LNF/Reducible/SourceUfRebuildNormalizedRows.lean:117:4: error: Tactic `apply` failed: could not unify the conclusion of `reads.dfs.intervalKeysComplete key`
  key ∈ data.dfs.intervalOrder
with the goal
  key ∈ data.dfs.childOrder

Note: The full type of `reads.dfs.intervalKeysComplete key` is
  data.dfs.intervals key ≠ none → key ∈ data.dfs.intervalOrder

before swept rebuilt captured registered inserted probed dryAfter after : OwnedHeap
self successors predecessors token tuple counter : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
initialDfs : DfsSnapshotPayload
x y : Int
storage :
  CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors
owned : before.owners self = some (StorageRole.privateStorage token)
excluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs
sweep :
  SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse targets.parents targets.types
    targets.lp targets.forest tuple before swept
suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt
capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured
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
rows : List UfSavedRow
restored : OwnedHeap
restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows after restored
caller :
  CallerGraphStorage rebuilt targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    rebuilt.owners self = some (StorageRole.privateStorage token) ∧
      DfsSnapshotReads rebuilt.heap targets.tree targets.children targets.intervals targets.reverse initialDfs
owners :
  StorageLive rebuilt ∧
    rebuilt.owners targets.parents = some (StorageRole.privateStorage 0) ∧
      rebuilt.owners targets.types = some (StorageRole.privateStorage 0) ∧
        rebuilt.owners targets.lp = some (StorageRole.privateStorage 71) ∧
          rebuilt.owners targets.forest = some (StorageRole.privateStorage 72)
attrs : String → Option Value
attrOrder : List String
lpTyped : rebuilt.heap targets.lp = some (Object.attributes attrs attrOrder)
different : targets.lp ≠ self
data : UfInsertionPayload
same : data.dfs = initialDfs
reads : UfInsertionPayloadReads rebuilt.heap targets data
entries : Int → Option Value
order : List Int
typed : rebuilt.heap targets.forest = some (Object.dictionary entries order)
complete : ∀ (key : Int), entries key ≠ none → key ∈ order
items :
  ∀ (key : Int) (item : Nat), entries key = some (Value.reference item) → ∃ object, rebuilt.heap item = some object
equality : data.forest = entries ∧ data.forestOrder = order
dataItems :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, rebuilt.heap item = some object
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
zeroExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage 0)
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
            (∀ (rows : List UfSavedRow),
                (∀ (row : UfSavedRow),
                    row ∈ rows →
                      readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                          some (Value.reference row.row) ∧
                        readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                            some (Value.reference row.source) ∧
                          data.dfs.intervals row.key = some row.values) →
                  ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source) ∧
              (∃ entries order, after.heap targets.children = some (Object.dictionary entries order)) ∧
                ∃ entries order, after.heap targets.intervals = some (Object.dictionary entries order)
domains :
  (∀ (rows : List UfSavedRow),
      (∀ (row : UfSavedRow),
          row ∈ rows →
            readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                some (Value.reference row.row) ∧
              readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                  some (Value.reference row.source) ∧
                data.dfs.children row.key = some row.values) →
        UfOriginalRowsReads rebuilt.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) ∧
    ∀ (rows : List UfSavedRow),
      (∀ (row : UfSavedRow),
          row ∈ rows →
            readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                some (Value.reference row.row) ∧
              readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                  some (Value.reference row.source) ∧
                data.dfs.intervals row.key = some row.values) →
        UfOriginalRowsReads rebuilt.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows
contents : UfInsertionPayloadContents captured.heap saved data
normalized :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals rows) after restored ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.intervals rows →
        readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.intervals row.key = some row.values
domain :
  UfOriginalRowsReads rebuilt.heap (ufNormalizeSavedRows data.dfs.intervals rows) ∧
    UfSavedRowsContents after.heap (ufNormalizeSavedRows data.dfs.intervals rows) ∧
      UfSavedRowsSeparate (ufNormalizeSavedRows data.dfs.intervals rows)
childOrder : data.intervalOrder = data.dfs.childOrder
key : Int
nonempty : data.intervalRefs key ≠ none
⊢ key ∈ data.dfs.childOrder
LNF/Reducible/SourceUfRebuildNormalizedRows.lean:237:4: error: Type mismatch
  (Object.dictionary.inj (Option.some.inj (Eq.trans (Eq.symm reads.intervals) reads.dfs.intervalData.typed))).right
has type
  data.intervalOrder = data.dfs.intervalOrder
but is expected to have type
  data.intervalOrder = data.dfs.childOrder
LNF/Reducible/SourceUfRebuildNormalizedRows.lean:241:4: error: Tactic `apply` failed: could not unify the conclusion of `reads.dfs.intervalKeysComplete key`
  key ∈ data.dfs.intervalOrder
with the goal
  key ∈ data.dfs.childOrder

Note: The full type of `reads.dfs.intervalKeysComplete key` is
  data.dfs.intervals key ≠ none → key ∈ data.dfs.intervalOrder

before swept rebuilt captured registered inserted probed dryAfter cleaned after : OwnedHeap
self successors predecessors token tuple counter : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
initialDfs : DfsSnapshotPayload
x y : Int
storage :
  CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors
owned : before.owners self = some (StorageRole.privateStorage token)
excluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs
sweep :
  SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse targets.parents targets.types
    targets.lp targets.forest tuple before swept
suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt
capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured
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
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after
rows : List UfSavedRow
restored : OwnedHeap
restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows after restored
caller :
  CallerGraphStorage rebuilt targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    rebuilt.owners self = some (StorageRole.privateStorage token) ∧
      DfsSnapshotReads rebuilt.heap targets.tree targets.children targets.intervals targets.reverse initialDfs
owners :
  StorageLive rebuilt ∧
    rebuilt.owners targets.parents = some (StorageRole.privateStorage 0) ∧
      rebuilt.owners targets.types = some (StorageRole.privateStorage 0) ∧
        rebuilt.owners targets.lp = some (StorageRole.privateStorage 71) ∧
          rebuilt.owners targets.forest = some (StorageRole.privateStorage 72)
attrs : String → Option Value
attrOrder : List String
lpTyped : rebuilt.heap targets.lp = some (Object.attributes attrs attrOrder)
different : targets.lp ≠ self
data : UfInsertionPayload
same : data.dfs = initialDfs
reads : UfInsertionPayloadReads rebuilt.heap targets data
entries : Int → Option Value
order : List Int
typed : rebuilt.heap targets.forest = some (Object.dictionary entries order)
complete : ∀ (key : Int), entries key ≠ none → key ∈ order
items :
  ∀ (key : Int) (item : Nat), entries key = some (Value.reference item) → ∃ object, rebuilt.heap item = some object
equality : data.forest = entries ∧ data.forestOrder = order
dataItems :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, rebuilt.heap item = some object
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
zeroExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage 0)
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
            (∀ (rows : List UfSavedRow),
                (∀ (row : UfSavedRow),
                    row ∈ rows →
                      readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                          some (Value.reference row.row) ∧
                        readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                            some (Value.reference row.source) ∧
                          data.dfs.intervals row.key = some row.values) →
                  ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source) ∧
              (∃ entries order, after.heap targets.children = some (Object.dictionary entries order)) ∧
                ∃ entries order, after.heap targets.intervals = some (Object.dictionary entries order)
domains :
  (∀ (rows : List UfSavedRow),
      (∀ (row : UfSavedRow),
          row ∈ rows →
            readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                some (Value.reference row.row) ∧
              readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                  some (Value.reference row.source) ∧
                data.dfs.children row.key = some row.values) →
        UfOriginalRowsReads rebuilt.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) ∧
    ∀ (rows : List UfSavedRow),
      (∀ (row : UfSavedRow),
          row ∈ rows →
            readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                some (Value.reference row.row) ∧
              readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                  some (Value.reference row.source) ∧
                data.dfs.intervals row.key = some row.values) →
        UfOriginalRowsReads rebuilt.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows
contents : UfInsertionPayloadContents captured.heap saved data
normalized :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals rows) after restored ∧
    ∀ (row : UfSavedRow),
      row ∈ ufNormalizeSavedRows data.dfs.intervals rows →
        readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
            some (Value.reference row.row) ∧
          readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
              some (Value.reference row.source) ∧
            data.dfs.intervals row.key = some row.values
domain :
  UfOriginalRowsReads rebuilt.heap (ufNormalizeSavedRows data.dfs.intervals rows) ∧
    UfSavedRowsContents after.heap (ufNormalizeSavedRows data.dfs.intervals rows) ∧
      UfSavedRowsSeparate (ufNormalizeSavedRows data.dfs.intervals rows)
childOrder : data.intervalOrder = data.dfs.childOrder
key : Int
nonempty : data.intervalRefs key ≠ none
⊢ key ∈ data.dfs.childOrder

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRebuildNormalizedRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRebuildNormalizedRows.log
