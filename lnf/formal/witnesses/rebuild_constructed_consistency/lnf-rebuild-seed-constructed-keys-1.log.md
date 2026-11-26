Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[456/456] Compile LNF.Reducible.SourceRebuildSeedConstructedKeys
LNF/Reducible/SourceRebuildSeedConstructedKeys.lean:32:6: error: unsolved goals
case seed.dictionaries.refine_1
before after : OwnedHeap
layout : TreeConstructorLayout
root : Int
check depth : Bool
intervals reverse : Nat
order : List String
attributes : after.heap layout.tree = some (Object.attributes (constructorAttributes layout root check depth) order)
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout root check depth before constructed✝
view :
  SnapshotDictionaryLists constructed✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents :
  constructed✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
consistent :
  SnapshotChildParentConsistency (fun key => if key = root then some [] else none) fun key =>
    if key = root then some Value.none else none
unique : SnapshotUniqueChildLists fun key => if key = root then some [] else none
roots : constructed✝.heap layout.rootChildren = some (Object.array [])
middle✝ : OwnedHeap
interval :
  allocateOwned constructed✝ intervals StorageRole.intervalDictionary (Object.dictionary (fun x => none) []) =
    some middle✝
rev : allocateOwned middle✝ reverse StorageRole.reverseDictionary (Object.dictionary (fun x => none) []) = some after
view1 : SnapshotDictionaryLists middle✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
view2 : SnapshotDictionaryLists after.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents1 :
  middle✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
parents2 :
  after.heap layout.parents = some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
roots1 : middle✝.heap layout.rootChildren = some (Object.array [])
roots2 : after.heap layout.rootChildren = some (Object.array [])
⊢ (if depth = true then
        attributePut
          (attributePut
            (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
              (Value.reference layout.successors))
            "pred" (Value.reference layout.parents))
          "level" (Value.reference layout.levels)
      else
        attributePut
          (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
            (Value.reference layout.successors))
          "pred" (Value.reference layout.parents))
      "virtual_root" =
    some (Value.integer root)
LNF/Reducible/SourceRebuildSeedConstructedKeys.lean:33:6: error: unsolved goals
case seed.dictionaries.refine_2
before after : OwnedHeap
layout : TreeConstructorLayout
root : Int
check depth : Bool
intervals reverse : Nat
order : List String
attributes : after.heap layout.tree = some (Object.attributes (constructorAttributes layout root check depth) order)
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout root check depth before constructed✝
view :
  SnapshotDictionaryLists constructed✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents :
  constructed✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
consistent :
  SnapshotChildParentConsistency (fun key => if key = root then some [] else none) fun key =>
    if key = root then some Value.none else none
unique : SnapshotUniqueChildLists fun key => if key = root then some [] else none
roots : constructed✝.heap layout.rootChildren = some (Object.array [])
middle✝ : OwnedHeap
interval :
  allocateOwned constructed✝ intervals StorageRole.intervalDictionary (Object.dictionary (fun x => none) []) =
    some middle✝
rev : allocateOwned middle✝ reverse StorageRole.reverseDictionary (Object.dictionary (fun x => none) []) = some after
view1 : SnapshotDictionaryLists middle✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
view2 : SnapshotDictionaryLists after.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents1 :
  middle✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
parents2 :
  after.heap layout.parents = some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
roots1 : middle✝.heap layout.rootChildren = some (Object.array [])
roots2 : after.heap layout.rootChildren = some (Object.array [])
⊢ (if depth = true then
        attributePut
          (attributePut
            (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
              (Value.reference layout.successors))
            "pred" (Value.reference layout.parents))
          "level" (Value.reference layout.levels)
      else
        attributePut
          (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
            (Value.reference layout.successors))
          "pred" (Value.reference layout.parents))
      "succ" =
    some (Value.reference layout.successors)
LNF/Reducible/SourceRebuildSeedConstructedKeys.lean:34:6: error: unsolved goals
case seed.dictionaries.refine_3
before after : OwnedHeap
layout : TreeConstructorLayout
root : Int
check depth : Bool
intervals reverse : Nat
order : List String
attributes : after.heap layout.tree = some (Object.attributes (constructorAttributes layout root check depth) order)
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout root check depth before constructed✝
view :
  SnapshotDictionaryLists constructed✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents :
  constructed✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
consistent :
  SnapshotChildParentConsistency (fun key => if key = root then some [] else none) fun key =>
    if key = root then some Value.none else none
unique : SnapshotUniqueChildLists fun key => if key = root then some [] else none
roots : constructed✝.heap layout.rootChildren = some (Object.array [])
middle✝ : OwnedHeap
interval :
  allocateOwned constructed✝ intervals StorageRole.intervalDictionary (Object.dictionary (fun x => none) []) =
    some middle✝
rev : allocateOwned middle✝ reverse StorageRole.reverseDictionary (Object.dictionary (fun x => none) []) = some after
view1 : SnapshotDictionaryLists middle✝.heap layout.successors (fun key => if key = root then some [] else none) [root]
view2 : SnapshotDictionaryLists after.heap layout.successors (fun key => if key = root then some [] else none) [root]
parents1 :
  middle✝.heap layout.parents =
    some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
parents2 :
  after.heap layout.parents = some (Object.dictionary (fun key => if key = root then some Value.none else none) [root])
roots1 : middle✝.heap layout.rootChildren = some (Object.array [])
roots2 : after.heap layout.rootChildren = some (Object.array [])
⊢ (if depth = true then
        attributePut
          (attributePut
            (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
              (Value.reference layout.successors))
            "pred" (Value.reference layout.parents))
          "level" (Value.reference layout.levels)
      else
        attributePut
          (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
            (Value.reference layout.successors))
          "pred" (Value.reference layout.parents))
      "pred" =
    some (Value.reference layout.parents)
LNF/Reducible/SourceRebuildSeedConstructedKeys.lean:80:2: error: unsolved goals
case neg
before controls constructed : OwnedHeap
layout : TreeConstructorLayout
sources graph allsources stack visited intervals reverse : Nat
live : StorageLive before
setup : SourceRebuildSetupRun sources graph allsources stack visited before controls
seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed
controlsLive : StorageLive controls
rootOwned : controls.owners allsources = some (StorageRole.privateStorage 8)
tuple : Nat
tupleOwner : controls.owners tuple = some (StorageRole.privateStorage 12)
tupleTyped : controls.heap tuple = some (Object.array [Value.integer 0, Value.none])
stackOwner : controls.owners stack = some (StorageRole.privateStorage 2)
stackTyped : controls.heap stack = some (Object.array [Value.reference tuple])
different : stack ≠ tuple
rootDifferent : stack ≠ allsources
constructedLive : StorageLive constructed
frame : PrivateStorageFrame controls constructed
finalTupleOwner : constructed.owners tuple = some (StorageRole.privateStorage 12)
finalTupleTyped : constructed.heap tuple = some (Object.array [Value.integer 0, Value.none])
finalStackOwner : constructed.owners stack = some (StorageRole.privateStorage 2)
finalStackTyped : constructed.heap stack = some (Object.array [Value.reference tuple])
visitedOwner : controls.owners visited = some (StorageRole.privateStorage 3)
header : SourceRebuildNativeHeader constructed layout.tree layout.successors layout.parents layout.rootChildren 0
view : SnapshotDictionaryLists constructed.heap layout.successors (fun key => if key = 0 then some [] else none) [0]
parents :
  constructed.heap layout.parents = some (Object.dictionary (fun key => if key = 0 then some Value.none else none) [0])
sameKeys :
  SnapshotSameChildParentKeys (fun key => if key = 0 then some [] else none) fun key =>
    if key = 0 then some Value.none else none
key : Int
same : ¬key = 0
⊢ ¬0 = key

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSeedConstructedKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSeedConstructedKeys.log
