Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[468/468] Compile LNF.Reducible.SourceRebuildPendingPosts
LNF/Reducible/SourceRebuildPendingPosts.lean:118:19: error: A placeholder `_` cannot be used where a function is expected
LNF/Reducible/SourceRebuildPendingPosts.lean:118:34: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.array` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Subarray.array`
  [apply] `ByteArray.Iterator.array`
  [apply] `ChildRegistryRun.array`
  [apply] `ClockWindowMemory.array`
  [apply] `JointBackendHistory.array`
  [apply] `MaintainedBackendHistory.array`
  [apply] `Object.array`
  [apply] `OwnedStorageStep.array`
  [apply] `PrivateStackMemory.array`
  [apply] `SourceLnfEffectHistory.array`
  [apply] `TreeFieldHistory.array`
  [apply] `Std.Slice.Internal.SubarrayData.array`
  [apply] `ChildRegistryRun.below.array`
  [apply] `JointBackendHistory.below.array`
  [apply] `MaintainedBackendHistory.below.array`
  [apply] `SourceLnfEffectHistory.below.array`
  [apply] `TreeFieldHistory.below.array`
LNF/Reducible/SourceRebuildPendingPosts.lean:172:38: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph stack visited cursor localIndex : Nat
node time finalTime : Int
receiver : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack node child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
cursorIndex : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
pending : SourceRebuildPendingStack before✝ stack rows
cursorOwned : before✝.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : before✝.heap cursor = some (Object.array [receiver, Value.integer cursorIndex])
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
shape : SourceIntervalPayloadShape before✝.heap intervals
coverage :
  ∀ (candidate : Int),
    SourceRebuildUnfinishedPost before✝.heap intervals candidate →
      candidate = node ∨ ∃ row, row ∈ rows ∧ row.snd.fst = candidate
history :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := nextHeap✝, owners := before✝.owners }
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
currentPending : SourceRebuildPendingStack { heap := nextHeap✝, owners := before✝.owners } stack rows
currentCursor :
  nextHeap✝ cursor =
    some (Object.array [receiver, Value.integer (if some child✝ = none then cursorIndex else cursorIndex + 1)])
attributes : String → Option Value
order : List String
attributeTyped : before✝.heap tree = some (Object.attributes attributes order)
frame : nextHeap✝ tree = before✝.heap tree
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingPosts; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingPosts.log
