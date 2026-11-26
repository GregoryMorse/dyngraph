Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[495/495] Compile LNF.Reducible.SourceRebuildChildFreshHistory
LNF/Reducible/SourceRebuildChildFreshHistory.lean:94:24: warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRebuildChildFreshHistory.lean:123:58: error: don't know how to synthesize implicit argument `key`
  @storedOccupancy baseline before middle (Value.reference children) ?m.246 address✝ key (StorageRole.childList key)
    values extension head
context:
baseline : Heap
before✝ after✝ : OwnedHeap
tree children intervals reverse graph : Nat
before middle after : OwnedHeap
key : Int
address✝ : Nat
values : List Value
head : OwnedArrayStoreRun before (Value.reference children) key address✝ (StorageRole.childList key) values middle
tail : MaintainedBackendHistory tree children intervals reverse graph middle after
ih :
  MaintainedBackendStorage middle tree children intervals reverse graph →
    SourceHeapOccupancyExtension baseline middle.heap →
      SourceRebuildChildCellFreshDomain baseline middle.heap children →
        SourceHeapOccupancyExtension baseline after.heap ∧
          SourceRebuildChildCellFreshDomain baseline after.heap children
storage : MaintainedBackendStorage before tree children intervals reverse graph
extension : SourceHeapOccupancyExtension baseline before.heap
domain : SourceRebuildChildCellFreshDomain baseline before.heap children
address : Nat
entries : Int → Option Value
order : List Int
reference : Value.reference children = Value.reference address
typed : before.heap address = some (Object.dictionary entries order)
owned : before.owners address = some StorageRole.childDictionary
currentTyped : ∃ entries order, before.heap children = some (Object.dictionary entries order)
⊢ Nat
LNF/Reducible/SourceRebuildChildFreshHistory.lean:182:26: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.intervalDictionary` could not be determined

Hint: Using `StorageRole.intervalDictionary would be unambiguous:
  [apply] `StorageRole.intervalDictionary`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildFreshHistory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildFreshHistory.log
