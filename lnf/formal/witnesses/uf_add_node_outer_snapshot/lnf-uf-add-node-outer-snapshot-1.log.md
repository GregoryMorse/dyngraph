Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[302/302] Compile LNF.Reducible.SourceUfAddNodeOuterSnapshot
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:55:39: error: don't know how to synthesize placeholder for argument `after`
context:
before after : OwnedHeap
self successors predecessors tree children intervals reverse parents types lp forest : Nat
node : Int
parentRole typeRole selfRole : StorageRole
fields : String → Option Value
order : List String
storage : MaintainedBackendStorage before tree children intervals reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners parents = some parentRole
typeOwned : before.owners types = some typeRole
selfOwned : before.owners self = some selfRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion selfRole
lpTyped : before.heap lp = some (Object.attributes fields order)
forestRead : sourceOfflineDsuForest before.heap lp = some forest
forestOwned : before.owners forest = some (StorageRole.privateStorage 72)
succState✝ predState✝ dfsState✝ made✝ : OwnedHeap
succCell✝ predCell✝ childCell✝ intervalCell✝ : Nat
succRead : readAttribute before.heap (Value.reference self) "succ" = some (Value.reference successors)
succ : SourceGraphCellStoreRun successors node succCell✝ [] before succState✝
predRead : readAttribute succState✝.heap (Value.reference self) "pred" = some (Value.reference predecessors)
pred : SourceGraphCellStoreRun predecessors node predCell✝ [] succState✝ predState✝
treeRead : readAttribute predState✝.heap (Value.reference self) "dfs_tree" = some (Value.reference tree)
intervalRead : readAttribute predState✝.heap (Value.reference self) "dfs_int" = some (Value.reference intervals)
reverseRead : readAttribute predState✝.heap (Value.reference self) "dfs_revint" = some (Value.reference reverse)
dfs : SourceAddNodeDfsRun tree children intervals reverse node childCell✝ intervalCell✝ predState✝ dfsState✝
work : SourceUfRegistrationWorkRun self made✝ after
s1 : MaintainedBackendStorage succState✝ tree children intervals reverse successors
p1 : GraphCellRegistry succState✝ predecessors
s2 : MaintainedBackendStorage predState✝ tree children intervals reverse successors
m1 : SnapshotPayloadFrame before succState✝
m2 : SnapshotPayloadFrame before predState✝
m3 : SnapshotPayloadFrame before dfsState✝
h3 : MaintainedBackendHistory tree children intervals reverse successors predState✝ dfsState✝
s3 : MaintainedBackendStorage dfsState✝ tree children intervals reverse successors
o1 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → succState✝.owners address = some role
o2 :
  ∀ (address : Nat) (role : StorageRole), succState✝.owners address = some role → predState✝.owners address = some role
o3 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → dfsState✝.owners address = some role
lp1 : succState✝.heap lp = before.heap lp
lp2 : predState✝.heap lp = succState✝.heap lp
lp3 : dfsState✝.heap lp = predState✝.heap lp
lpBefore : dfsState✝.heap lp = before.heap lp
parentHeap typeHeap : Heap
parentRead : readAttribute dfsState✝.heap (Value.reference self) "loopParent" = some (Value.reference parents)
parentWrite : dictionaryWrite dfsState✝.heap (Value.reference parents) node (Value.integer 0) = some parentHeap
typeRead : readAttribute parentHeap (Value.reference self) "looptype" = some (Value.reference types)
typeWrite : dictionaryWrite parentHeap (Value.reference types) node (Value.integer 0) = some typeHeap
lpRead :
  readAttribute { heap := typeHeap, owners := dfsState✝.owners }.heap (Value.reference self) "lp" =
    some (Value.reference lp)
makeSet : SourceUfMakeSetRun lp node { heap := typeHeap, owners := dfsState✝.owners } made✝
m4 : SnapshotPayloadFrame before { heap := typeHeap, owners := dfsState✝.owners }
live4 : StorageLive { heap := typeHeap, owners := { heap := parentHeap, owners := dfsState✝.owners }.owners }
lp4 : parentHeap lp = dfsState✝.heap lp
lp5 : typeHeap lp = parentHeap lp
lpFrame : typeHeap lp = before.heap lp
currentForest : sourceOfflineDsuForest typeHeap lp = some forest
⊢ OwnedHeap
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:55:37: error: don't know how to synthesize placeholder for argument `before`
context:
before after : OwnedHeap
self successors predecessors tree children intervals reverse parents types lp forest : Nat
node : Int
parentRole typeRole selfRole : StorageRole
fields : String → Option Value
order : List String
storage : MaintainedBackendStorage before tree children intervals reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners parents = some parentRole
typeOwned : before.owners types = some typeRole
selfOwned : before.owners self = some selfRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion selfRole
lpTyped : before.heap lp = some (Object.attributes fields order)
forestRead : sourceOfflineDsuForest before.heap lp = some forest
forestOwned : before.owners forest = some (StorageRole.privateStorage 72)
succState✝ predState✝ dfsState✝ made✝ : OwnedHeap
succCell✝ predCell✝ childCell✝ intervalCell✝ : Nat
succRead : readAttribute before.heap (Value.reference self) "succ" = some (Value.reference successors)
succ : SourceGraphCellStoreRun successors node succCell✝ [] before succState✝
predRead : readAttribute succState✝.heap (Value.reference self) "pred" = some (Value.reference predecessors)
pred : SourceGraphCellStoreRun predecessors node predCell✝ [] succState✝ predState✝
treeRead : readAttribute predState✝.heap (Value.reference self) "dfs_tree" = some (Value.reference tree)
intervalRead : readAttribute predState✝.heap (Value.reference self) "dfs_int" = some (Value.reference intervals)
reverseRead : readAttribute predState✝.heap (Value.reference self) "dfs_revint" = some (Value.reference reverse)
dfs : SourceAddNodeDfsRun tree children intervals reverse node childCell✝ intervalCell✝ predState✝ dfsState✝
work : SourceUfRegistrationWorkRun self made✝ after
s1 : MaintainedBackendStorage succState✝ tree children intervals reverse successors
p1 : GraphCellRegistry succState✝ predecessors
s2 : MaintainedBackendStorage predState✝ tree children intervals reverse successors
m1 : SnapshotPayloadFrame before succState✝
m2 : SnapshotPayloadFrame before predState✝
m3 : SnapshotPayloadFrame before dfsState✝
h3 : MaintainedBackendHistory tree children intervals reverse successors predState✝ dfsState✝
s3 : MaintainedBackendStorage dfsState✝ tree children intervals reverse successors
o1 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → succState✝.owners address = some role
o2 :
  ∀ (address : Nat) (role : StorageRole), succState✝.owners address = some role → predState✝.owners address = some role
o3 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → dfsState✝.owners address = some role
lp1 : succState✝.heap lp = before.heap lp
lp2 : predState✝.heap lp = succState✝.heap lp
lp3 : dfsState✝.heap lp = predState✝.heap lp
lpBefore : dfsState✝.heap lp = before.heap lp
parentHeap typeHeap : Heap
parentRead : readAttribute dfsState✝.heap (Value.reference self) "loopParent" = some (Value.reference parents)
parentWrite : dictionaryWrite dfsState✝.heap (Value.reference parents) node (Value.integer 0) = some parentHeap
typeRead : readAttribute parentHeap (Value.reference self) "looptype" = some (Value.reference types)
typeWrite : dictionaryWrite parentHeap (Value.reference types) node (Value.integer 0) = some typeHeap
lpRead :
  readAttribute { heap := typeHeap, owners := dfsState✝.owners }.heap (Value.reference self) "lp" =
    some (Value.reference lp)
makeSet : SourceUfMakeSetRun lp node { heap := typeHeap, owners := dfsState✝.owners } made✝
m4 : SnapshotPayloadFrame before { heap := typeHeap, owners := dfsState✝.owners }
live4 : StorageLive { heap := typeHeap, owners := { heap := parentHeap, owners := dfsState✝.owners }.owners }
lp4 : parentHeap lp = dfsState✝.heap lp
lp5 : typeHeap lp = parentHeap lp
lpFrame : typeHeap lp = before.heap lp
currentForest : sourceOfflineDsuForest typeHeap lp = some forest
⊢ OwnedHeap
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:88:5: warning: Variable name `parentOwned` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _parentOwned

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:89:5: warning: Variable name `typeOwned` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _typeOwned

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:90:5: warning: Variable name `selfOwned` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _selfOwned

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:91:5: warning: Variable name `parentExcluded` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _parentExcluded

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:92:5: warning: Variable name `typeExcluded` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _typeExcluded

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfAddNodeOuterSnapshot.lean:93:5: warning: Variable name `selfExcluded` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _selfExcluded

Note: This linter can be disabled with `set_option linter.unusedVariables false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfAddNodeOuterSnapshot; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfAddNodeOuterSnapshot.log
