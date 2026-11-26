Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[379/379] Compile LNF.Reducible.SourceDfsSuffixDictionaryFrame
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:99:90: error: don't know how to synthesize placeholder for argument `val`
context:
N : Type u
inst✝ : DecidableEq N
layout : SourceLoopLayout N
root target : N
successors : N → List N
before : HeapHybridState N
after : OwnedHeap
env next : Environment
tree : HybridTree N
top : PrivateFrameSlot N
rest : List (PrivateFrameSlot N)
nodes : List N
dictionary : Nat
role : StorageRole
entries : Int → Option Value
order : List Int
typed : before.storage.heap dictionary = some (Object.dictionary entries order)
owned : before.storage.owners dictionary = some role
notReverse : role ≠ StorageRole.reverseDictionary
notParent : role ≠ StorageRole.parentDictionary
notLevel : role ≠ StorageRole.levelDictionary
notWindow : role ≠ privateWindowRole
memory : SourceLoopMemory layout root target successors before env tree (top :: rest)
frameRead : env "f" = some (Value.reference top.address)
nodeRead : env "u" = some (Value.integer (layout.children.label top.frame.node))
initialized : top.frame.children = some nodes
selectedHeap reparented widened : Heap
address : Nat
node child✝ oldParent : N
finished : sourceFrameFinished before.storage.heap env = some false
select : sourceSelectAndAdvance before.storage.heap env = some (selectedHeap, next)
mode : sourceFrameMode selectedHeap next = some true
allowed : sourceCandidateFilter selectedHeap next = some true
reparent : SourceEncodedReparentRun layout root node child✝ oldParent selectedHeap next reparented
widen : sourceWidenStatement reparented next = some widened
push : sourcePushStatement { heap := widened, owners := before.storage.owners } next address = some after
first : selectedHeap dictionary = before.storage.heap dictionary
child : N
selected : nodes[top.frame.index]? = some child
childRead : next "v" = some (Value.integer (layout.children.label child))
selectedMemory :
  SourceLoopMemory layout root target successors (advancedHeapHybrid before top rest selectedHeap) next tree
    (advancedPrivateSlot top :: rest)
filter : sourceCandidateFilter selectedHeap next = some (decide (graphCandidateAllowed before.control top.frame child))
nodeFrame : next "u" = env "u"
actualChild : next "v" = some (Value.integer (layout.children.label child✝))
second : reparented dictionary = (advancedHeapHybrid before top rest selectedHeap).storage.heap dictionary
reparentMemory :
  SourceLoopMemory layout root target successors
    { storage := { heap := reparented, owners := (advancedHeapHybrid before top rest selectedHeap).storage.owners },
      control := (advancedHeapHybrid before top rest selectedHeap).control,
      buffers := (advancedHeapHybrid before top rest selectedHeap).buffers }
    next (reparentedHierarchy tree root oldParent node child✝) (advancedPrivateSlot top :: rest)
⊢ Heap
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:99:80: error: don't know how to synthesize placeholder
context:
N : Type u
inst✝ : DecidableEq N
layout : SourceLoopLayout N
root target : N
successors : N → List N
before : HeapHybridState N
after : OwnedHeap
env next : Environment
tree : HybridTree N
top : PrivateFrameSlot N
rest : List (PrivateFrameSlot N)
nodes : List N
dictionary : Nat
role : StorageRole
entries : Int → Option Value
order : List Int
typed : before.storage.heap dictionary = some (Object.dictionary entries order)
owned : before.storage.owners dictionary = some role
notReverse : role ≠ StorageRole.reverseDictionary
notParent : role ≠ StorageRole.parentDictionary
notLevel : role ≠ StorageRole.levelDictionary
notWindow : role ≠ privateWindowRole
memory : SourceLoopMemory layout root target successors before env tree (top :: rest)
frameRead : env "f" = some (Value.reference top.address)
nodeRead : env "u" = some (Value.integer (layout.children.label top.frame.node))
initialized : top.frame.children = some nodes
selectedHeap reparented widened : Heap
address : Nat
node child✝ oldParent : N
finished : sourceFrameFinished before.storage.heap env = some false
select : sourceSelectAndAdvance before.storage.heap env = some (selectedHeap, next)
mode : sourceFrameMode selectedHeap next = some true
allowed : sourceCandidateFilter selectedHeap next = some true
reparent : SourceEncodedReparentRun layout root node child✝ oldParent selectedHeap next reparented
widen : sourceWidenStatement reparented next = some widened
push : sourcePushStatement { heap := widened, owners := before.storage.owners } next address = some after
first : selectedHeap dictionary = before.storage.heap dictionary
child : N
selected : nodes[top.frame.index]? = some child
childRead : next "v" = some (Value.integer (layout.children.label child))
selectedMemory :
  SourceLoopMemory layout root target successors (advancedHeapHybrid before top rest selectedHeap) next tree
    (advancedPrivateSlot top :: rest)
filter : sourceCandidateFilter selectedHeap next = some (decide (graphCandidateAllowed before.control top.frame child))
nodeFrame : next "u" = env "u"
actualChild : next "v" = some (Value.integer (layout.children.label child✝))
second : reparented dictionary = (advancedHeapHybrid before top rest selectedHeap).storage.heap dictionary
reparentMemory :
  SourceLoopMemory layout root target successors
    { storage := { heap := reparented, owners := (advancedHeapHybrid before top rest selectedHeap).storage.owners },
      control := (advancedHeapHybrid before top rest selectedHeap).control,
      buffers := (advancedHeapHybrid before top rest selectedHeap).buffers }
    next (reparentedHierarchy tree root oldParent node child✝) (advancedPrivateSlot top :: rest)
⊢ N
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:99:46: error: don't know how to synthesize placeholder for argument `env`
context:
N : Type u
inst✝ : DecidableEq N
layout : SourceLoopLayout N
root target : N
successors : N → List N
before : HeapHybridState N
after : OwnedHeap
env next : Environment
tree : HybridTree N
top : PrivateFrameSlot N
rest : List (PrivateFrameSlot N)
nodes : List N
dictionary : Nat
role : StorageRole
entries : Int → Option Value
order : List Int
typed : before.storage.heap dictionary = some (Object.dictionary entries order)
owned : before.storage.owners dictionary = some role
notReverse : role ≠ StorageRole.reverseDictionary
notParent : role ≠ StorageRole.parentDictionary
notLevel : role ≠ StorageRole.levelDictionary
notWindow : role ≠ privateWindowRole
memory : SourceLoopMemory layout root target successors before env tree (top :: rest)
frameRead : env "f" = some (Value.reference top.address)
nodeRead : env "u" = some (Value.integer (layout.children.label top.frame.node))
initialized : top.frame.children = some nodes
selectedHeap reparented widened : Heap
address : Nat
node child✝ oldParent : N
finished : sourceFrameFinished before.storage.heap env = some false
select : sourceSelectAndAdvance before.storage.heap env = some (selectedHeap, next)
mode : sourceFrameMode selectedHeap next = some true
allowed : sourceCandidateFilter selectedHeap next = some true
reparent : SourceEncodedReparentRun layout root node child✝ oldParent selectedHeap next reparented
widen : sourceWidenStatement reparented next = some widened
push : sourcePushStatement { heap := widened, owners := before.storage.owners } next address = some after
first : selectedHeap dictionary = before.storage.heap dictionary
child : N
selected : nodes[top.frame.index]? = some child
childRead : next "v" = some (Value.integer (layout.children.label child))
selectedMemory :
  SourceLoopMemory layout root target successors (advancedHeapHybrid before top rest selectedHeap) next tree
    (advancedPrivateSlot top :: rest)
filter : sourceCandidateFilter selectedHeap next = some (decide (graphCandidateAllowed before.control top.frame child))
nodeFrame : next "u" = env "u"
actualChild : next "v" = some (Value.integer (layout.children.label child✝))
second : reparented dictionary = (advancedHeapHybrid before top rest selectedHeap).storage.heap dictionary
reparentMemory :
  SourceLoopMemory layout root target successors
    { storage := { heap := reparented, owners := (advancedHeapHybrid before top rest selectedHeap).storage.owners },
      control := (advancedHeapHybrid before top rest selectedHeap).control,
      buffers := (advancedHeapHybrid before top rest selectedHeap).buffers }
    next (reparentedHierarchy tree root oldParent node child✝) (advancedPrivateSlot top :: rest)
⊢ Environment
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:99:44: error: don't know how to synthesize placeholder for argument `heap`
context:
N : Type u
inst✝ : DecidableEq N
layout : SourceLoopLayout N
root target : N
successors : N → List N
before : HeapHybridState N
after : OwnedHeap
env next : Environment
tree : HybridTree N
top : PrivateFrameSlot N
rest : List (PrivateFrameSlot N)
nodes : List N
dictionary : Nat
role : StorageRole
entries : Int → Option Value
order : List Int
typed : before.storage.heap dictionary = some (Object.dictionary entries order)
owned : before.storage.owners dictionary = some role
notReverse : role ≠ StorageRole.reverseDictionary
notParent : role ≠ StorageRole.parentDictionary
notLevel : role ≠ StorageRole.levelDictionary
notWindow : role ≠ privateWindowRole
memory : SourceLoopMemory layout root target successors before env tree (top :: rest)
frameRead : env "f" = some (Value.reference top.address)
nodeRead : env "u" = some (Value.integer (layout.children.label top.frame.node))
initialized : top.frame.children = some nodes
selectedHeap reparented widened : Heap
address : Nat
node child✝ oldParent : N
finished : sourceFrameFinished before.storage.heap env = some false
select : sourceSelectAndAdvance before.storage.heap env = some (selectedHeap, next)
mode : sourceFrameMode selectedHeap next = some true
allowed : sourceCandidateFilter selectedHeap next = some true
reparent : SourceEncodedReparentRun layout root node child✝ oldParent selectedHeap next reparented
widen : sourceWidenStatement reparented next = some widened
push : sourcePushStatement { heap := widened, owners := before.storage.owners } next address = some after
first : selectedHeap dictionary = before.storage.heap dictionary
child : N
selected : nodes[top.frame.index]? = some child
childRead : next "v" = some (Value.integer (layout.children.label child))
selectedMemory :
  SourceLoopMemory layout root target successors (advancedHeapHybrid before top rest selectedHeap) next tree
    (advancedPrivateSlot top :: rest)
filter : sourceCandidateFilter selectedHeap next = some (decide (graphCandidateAllowed before.control top.frame child))
nodeFrame : next "u" = env "u"
actualChild : next "v" = some (Value.integer (layout.children.label child✝))
second : reparented dictionary = (advancedHeapHybrid before top rest selectedHeap).storage.heap dictionary
reparentMemory :
  SourceLoopMemory layout root target successors
    { storage := { heap := reparented, owners := (advancedHeapHybrid before top rest selectedHeap).storage.owners },
      control := (advancedHeapHybrid before top rest selectedHeap).control,
      buffers := (advancedHeapHybrid before top rest selectedHeap).buffers }
    next (reparentedHierarchy tree root oldParent node child✝) (advancedPrivateSlot top :: rest)
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsSuffixDictionaryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsSuffixDictionaryFrame.log
