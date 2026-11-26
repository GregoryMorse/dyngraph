Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[238/238] Compile LNF.Reducible.SourceUfCaptureSavedMemory
LNF/Reducible/SourceUfCaptureSavedMemory.lean:82:44: error: don't know how to synthesize placeholder for argument `before`
context:
before after : OwnedHeap
self graph : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph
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
hDfs : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph before d✝
sDfs : MaintainedBackendStorage d✝ targets.tree targets.children targets.intervals targets.reverse graph
hChild : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph d✝ c✝
hInt : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph c✝ i✝
hForest : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph i✝ f✝
hLinks : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph f✝ l✝
hParents : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph l✝ p✝
hTypes : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph p✝ t✝
hCounts : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph t✝ n✝
hReturn : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph n✝ after
lateInt : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph i✝ after
lateChild : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph c✝ after
suffix : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph d✝ after
frame : ExistingObjectFrame d✝.heap after.heap
⊢ OwnedHeap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfCaptureSavedMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfCaptureSavedMemory.log
