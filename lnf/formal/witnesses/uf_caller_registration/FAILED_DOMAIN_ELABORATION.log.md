Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[306/306] Compile LNF.Reducible.SourceUfRegistrationDomain
LNF/Reducible/SourceUfRegistrationDomain.lean:27:9: error: Type mismatch: After simplification, term
  ownedTreeAttributeAssign_live storage.core.live run
 has type
  StorageLive after
but is expected to have type
  StorageLive { heap := after.heap, owners := before.owners }
LNF/Reducible/SourceUfRegistrationDomain.lean:36:19: warning: This simp argument is unused:
  OwnedHeap.mk.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationDomain.lean:36:38: warning: This simp argument is unused:
  true_and

Hint: Omit it from the simp argument list.
  [apply] simp_all only [OwnedHeap.mk.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationDomain.lean:57:16: error: failed to infer `have` declaration type
LNF/Reducible/SourceUfRegistrationDomain.lean:113:50: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self successors predecessors tree children intervals reverse parents types lp forest token : Nat
node : Int
parentRole typeRole : StorageRole
attrs : String → Option Value
attrOrder : List String
storage : MaintainedBackendStorage before tree children intervals reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners parents = some parentRole
typeOwned : before.owners types = some typeRole
selfOwned : before.owners self = some (StorageRole.privateStorage token)
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
notGraph : token ≠ 5
notSet : token ≠ 6
lpTyped : before.heap lp = some (Object.attributes attrs attrOrder)
different : lp ≠ self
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
p2 : MaintainedBackendStorage predState✝ tree children intervals reverse predecessors
s2 : MaintainedBackendStorage predState✝ tree children intervals reverse successors
h3 : MaintainedBackendHistory tree children intervals reverse successors predState✝ dfsState✝
s3 : MaintainedBackendStorage dfsState✝ tree children intervals reverse successors
p3 : MaintainedBackendStorage dfsState✝ tree children intervals reverse predecessors
o1 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → succState✝.owners address = some role
o2 :
  ∀ (address : Nat) (role : StorageRole), succState✝.owners address = some role → predState✝.owners address = some role
o3 : ∀ (address : Nat) (role : StorageRole), before.owners address = some role → dfsState✝.owners address = some role
a1 : succState✝.heap lp = before.heap lp
a2 : predState✝.heap lp = succState✝.heap lp
a3 : dfsState✝.heap lp = predState✝.heap lp
oldLp : dfsState✝.heap lp = before.heap lp
parentHeap typeHeap : Heap
parentRead : readAttribute dfsState✝.heap (Value.reference self) "loopParent" = some (Value.reference parents)
parentWrite : dictionaryWrite dfsState✝.heap (Value.reference parents) node (Value.integer 0) = some parentHeap
typeRead : readAttribute parentHeap (Value.reference self) "looptype" = some (Value.reference types)
typeWrite : dictionaryWrite parentHeap (Value.reference types) node (Value.integer 0) = some typeHeap
lpRead :
  readAttribute { heap := typeHeap, owners := dfsState✝.owners }.heap (Value.reference self) "lp" =
    some (Value.reference lp)
makeSet : SourceUfMakeSetRun lp node { heap := typeHeap, owners := dfsState✝.owners } made✝
parentEntries : Int → Option Value
parentOrder : List Int
parentTyped : dfsState✝.heap parents = some (Object.dictionary parentEntries parentOrder)
s4 :
  MaintainedBackendStorage { heap := parentHeap, owners := dfsState✝.owners } tree children intervals reverse successors
p4 :
  MaintainedBackendStorage { heap := parentHeap, owners := dfsState✝.owners } tree children intervals reverse
    predecessors
typeEntries : Int → Option Value
typeOrder : List Int
typeTyped : parentHeap types = some (Object.dictionary typeEntries typeOrder)
s5 :
  MaintainedBackendStorage { heap := typeHeap, owners := { heap := parentHeap, owners := dfsState✝.owners }.owners }
    tree children intervals reverse successors
p5 :
  MaintainedBackendStorage { heap := typeHeap, owners := { heap := parentHeap, owners := dfsState✝.owners }.owners }
    tree children intervals reverse predecessors
a4 : parentHeap lp = dfsState✝.heap lp
a5 : typeHeap lp = parentHeap lp
lpFrame : typeHeap lp = before.heap lp
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRegistrationDomain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRegistrationDomain.log
