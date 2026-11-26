Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[582/582] Compile LNF.Reducible.SourceUfRebuildRegistrationRestore
LNF/Reducible/SourceUfRebuildRegistrationRestore.lean:21:30: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
role : StorageRole
live : StorageLive before
owned : before.owners targets.lp = some role
object : Object
typed : before.heap targets.lp = some object
d✝ c✝ i✝ f✝ l✝ p✝ t✝ n✝ : OwnedHeap
treeRead : readAttribute before.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree)
intRead : readAttribute before.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals)
revRead : readAttribute before.heap (Value.reference self) "dfs_revint" = some (Value.reference targets.reverse)
dfs :
  SourceDfsSnapshotRun targets.tree targets.children targets.intervals targets.reverse before saved.dfs saved.dfsTuple
    d✝
childRead : readAttribute d✝.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
childCopy : SourceSnapshotShallowDictionaryRun targets.children saved.childRows d✝ c✝
intCopy : SourceSnapshotShallowDictionaryRun targets.intervals saved.intervalRows c✝ i✝
lpRead : readAttribute i✝.heap (Value.reference self) "lp" = some (Value.reference targets.lp)
forestRead : sourceOfflineDsuForest i✝.heap targets.lp = some targets.forest
forestCopy : SourceSnapshotShallowDictionaryRun targets.forest saved.forestValues i✝ f✝
lpAgain : readAttribute f✝.heap (Value.reference self) "lp" = some (Value.reference targets.lp)
forestAgain : sourceOfflineDsuForest f✝.heap targets.lp = some targets.forest
parentsRead : readAttribute l✝.heap (Value.reference self) "loopParent" = some (Value.reference targets.parents)
parentsCopy : SourceSnapshotShallowDictionaryRun targets.parents saved.parentValues l✝ p✝
typesRead : readAttribute p✝.heap (Value.reference self) "looptype" = some (Value.reference targets.types)
typesCopy : SourceSnapshotShallowDictionaryRun targets.types saved.typeValues p✝ t✝
countsRead : readAttribute t✝.heap (Value.reference self) "loopcounts" = some (Value.reference targets.counts)
countsCopy : SourceSnapshotListRun targets.counts saved.countValues t✝ n✝
workRead : readAttribute n✝.heap (Value.reference self) "work" = some (Value.integer targets.work)
sizeRead : readAttribute n✝.heap (Value.reference self) "last_size" = some (Value.integer targets.lastSize)
linkCopy : SourceUfLinksCaptureRun targets.forest saved.linksList f✝ links l✝
returnTuple :
  allocateOwned n✝ saved.tuple (StorageRole.privateStorage 92) (Object.array (ufInsertionTupleValues targets saved)) =
    some after
frame : ExistingObjectFrame before.heap i✝.heap
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRebuildRegistrationRestore; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRebuildRegistrationRestore.log
