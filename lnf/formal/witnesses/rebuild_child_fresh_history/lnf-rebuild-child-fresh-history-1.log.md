Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[495/495] Compile LNF.Reducible.SourceRebuildChildFreshHistory
LNF/Reducible/SourceRebuildChildFreshHistory.lean:91:57: error: Application type mismatch: The argument
  separate
has type
  children ≠ address
but is expected to have type
  dictionaryDelete before.heap (Value.reference ?m.24) ?m.26 = some after
in the application
  dictionaryDelete_addressFrame separate
LNF/Reducible/SourceRebuildChildFreshHistory.lean:89:65: error: unsolved goals
baseline : Heap
before : OwnedHeap
after : Heap
children address : Nat
role : StorageRole
key : Int
childOwned : before.owners children = some StorageRole.childDictionary
owned : before.owners address = some role
different : role ≠ StorageRole.childDictionary
domain : SourceRebuildChildCellFreshDomain baseline before.heap children
run : dictionaryDelete before.heap (Value.reference address) key = some after
separate : children ≠ address
⊢ SourceRebuildChildCellFreshDomain baseline after children
LNF/Reducible/SourceRebuildChildFreshHistory.lean:94:24: warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRebuildChildFreshHistory.lean:115:70: error: Application type mismatch: The argument
  typed
has type
  before✝.heap address = some (Object.dictionary entries order)
but is expected to have type
  before.heap address = some (Object.dictionary entries order)
in the application
  Exists.intro order typed
LNF/Reducible/SourceRebuildChildFreshHistory.lean:117:41: error: Application type mismatch: The argument
  domain
has type
  SourceRebuildChildCellFreshDomain baseline before✝.heap children
but is expected to have type
  SourceRebuildChildCellFreshDomain baseline before.heap children
in the application
  allocatedFreshDomain currentTyped domain
LNF/Reducible/SourceRebuildChildFreshHistory.lean:120:41: error: A placeholder `_` cannot be used where a function is expected
LNF/Reducible/SourceRebuildChildFreshHistory.lean:120:60: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.dictionary` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `ChildCellRegistry.dictionary`
  [apply] `ChildLayout.dictionary`
  [apply] `ChildRegistryRun.dictionary`
  [apply] `ChildStorageFrame.dictionary`
  [apply] `GraphInputReads.dictionary`
  [apply] `GraphSourceLayout.dictionary`
  [apply] `Object.dictionary`
  [apply] `OwnedStorageStep.dictionary`
  [apply] `ParentDictionaryView.dictionary`
  [apply] `SourceLnfEffectHistory.dictionary`
  [apply] `TreeChildrenMemory.dictionary`
  [apply] `TreeFieldHistory.dictionary`
  [apply] `TreeParentMemory.dictionary`
  [apply] `ChildRegistryRun.below.dictionary`
  [apply] `SourceLnfEffectHistory.below.dictionary`
  [apply] `TreeFieldHistory.below.dictionary`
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
