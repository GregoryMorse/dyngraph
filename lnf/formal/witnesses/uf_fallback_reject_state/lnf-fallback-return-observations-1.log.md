Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[591/592] Compile LNF.Reducible.SourceUfFallbackHelperObservations
[592/592] Compile LNF.Reducible.SourceUfFallbackReturnObservations
LNF/Reducible/SourceUfFallbackReturnObservations.lean:82:97: error: unsolved goals
before captured registered inserted probed entered failed cleaned : OwnedHeap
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
restored : OwnedHeap
childRows intervalRows : List UfSavedRow
forestComplete : ∀ (key : Int), data.forest key ≠ none → key ∈ data.forestOrder
run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored
final : OwnedHeap
error : Bool
completion : UfRejectCompletion
finish : SourceUfRejectReturnRun self error restored final completion
observations :
  (readAttribute restored.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
      readAttribute restored.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
        readAttribute restored.heap (Value.reference self) "dfs_revint" = some (Value.reference targets.reverse)) ∧
    (restored.heap targets.parents = before.heap targets.parents ∧
        restored.heap targets.types = before.heap targets.types ∧
          restored.heap targets.counts = before.heap targets.counts ∧
            readAttribute restored.heap (Value.reference self) "work" = some (Value.integer targets.work) ∧
              readAttribute restored.heap (Value.reference self) "last_size" = some (Value.integer targets.lastSize) ∧
                readAttribute restored.heap (Value.reference self) "loopParent" =
                    some (Value.reference targets.parents) ∧
                  readAttribute restored.heap (Value.reference self) "looptype" = some (Value.reference targets.types) ∧
                    readAttribute restored.heap (Value.reference self) "loopcounts" =
                      some (Value.reference targets.counts)) ∧
      (UfDfsAuxiliaryRestored restored.heap targets.tree data.dfs ∧
          restored.heap targets.reverse = before.heap targets.reverse ∧
            restored.heap targets.children = before.heap targets.children ∧
              (∀ (key : Int) (address : Nat),
                  data.childRefs key = some (Value.reference address) → restored.heap address = before.heap address) ∧
                restored.heap targets.intervals = before.heap targets.intervals ∧
                  ∀ (key : Int) (address : Nat),
                    data.intervalRefs key = some (Value.reference address) →
                      restored.heap address = before.heap address) ∧
        restored.heap targets.forest = before.heap targets.forest ∧
          readAttribute restored.heap (Value.reference self) "lp" = some (Value.reference targets.lp) ∧
            ∀ (key : Int) (item : Nat),
              data.forest key = some (Value.reference item) →
                sourceOfflineDsuParent restored.heap item = sourceOfflineDsuParent before.heap item ∧
                  sourceOfflineDsuRank restored.heap item = sourceOfflineDsuRank before.heap item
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
LNF/Reducible/SourceUfFallbackReturnObservations.lean:85:4: error: unexpected token 'have'; expected command

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackReturnObservations; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackReturnObservations.log
