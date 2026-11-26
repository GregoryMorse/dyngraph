Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[237/237] Compile LNF.Reducible.SourceUfRestoreInterleave
LNF/Reducible/SourceUfRestoreInterleave.lean:70:37: error: don't know how to synthesize placeholder for argument `before`
context:
before after : OwnedHeap
tree : Nat
snapshot : DfsRestoreInputs
registry : TreeFieldRegistry before tree
entries : String → Option Value
order : List String
treeTyped : before.heap tree = some (Object.attributes entries order)
parent root : Nat
parentRestored : OwnedHeap
sliced : Heap
parentField : readAttribute before.heap (Value.reference tree) "pred" = some (Value.reference parent)
pred : SourceShallowDictionaryRestoreRun parent snapshot.parents before parentRestored
rootField : readAttribute parentRestored.heap (Value.reference tree) "root_succ" = some (Value.reference root)
roots : arraySliceAssign parentRestored.heap (Value.reference root) (Value.reference snapshot.roots) = some sliced
level : SourceOptionalLevelRestoreRun tree snapshot.level { heap := sliced, owners := parentRestored.owners } after
parentOwned : before.owners parent = some StorageRole.parentDictionary
first : PrivateStorageFrame before parentRestored
treeFrame : parentRestored.heap tree = before.heap tree
rootAtBefore : readAttribute before.heap (Value.reference tree) "root_succ" = some (Value.reference root)
rootOwned : before.owners root = some StorageRole.rootChildren
owners : parentRestored.owners = before.owners
currentRootOwned : parentRestored.owners root = some StorageRole.rootChildren
second : PrivateStorageFrame parentRestored { heap := sliced, owners := parentRestored.owners }
sliceTree : sliced tree = parentRestored.heap tree
currentRegistry : TreeFieldRegistry { heap := sliced, owners := before.owners } tree
registryAfter : TreeFieldRegistry { heap := sliced, owners := parentRestored.owners } tree
⊢ OwnedHeap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRestoreInterleave; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRestoreInterleave.log
