Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[415/415] Compile LNF.Reducible.SourceRedSeqDeletionNonTreeFields
LNF/Reducible/SourceRedSeqDeletionNonTreeFields.lean:187:6: error: unsolved goals
case accepted.refine_2.inl
V : Type
layout : SourceLoopLayout (Option V)
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
root source target : V
C : Configuration V
successors : Option V → List (Option V)
before : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
callerMemory : SourceJointCallerMemory before caller
domain : SourceCallerGraphDomain before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock
parents : tree.parent = jungleSourceParent C.jungle
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
nonTree : tree.parent (some target) ≠ some (some source)
semanticNonTree : C.jungle.parent target ≠ some source
reads : GraphInputReads before.heap (loopGraphLayout layout) none successors
retained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∧
                (node ≠ (loopGraphLayout layout).label (some source) ∨
                  neighbor ≠ (loopGraphLayout layout).label (some target)) ∨
              dictionary = caller.predecessors ∧
                (node ≠ (loopGraphLayout layout).label (some target) ∨
                  neighbor ≠ (loopGraphLayout layout).label (some source))) ∧
            readSubscript before.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before.heap cell neighbor
deleted✝ bound✝ : OwnedHeap
data✝ : DfsSnapshotPayload
childField :
  readAttribute before.heap (Value.reference caller.dfs.tree) "succ" = some (Value.reference caller.dfs.successors)
snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data✝
remove :
  SourceCallerEdgeRun NativeGraphSetMethod.remove caller.successors caller.predecessors
    (layout.children.label (some source)) (layout.children.label (some target)) before deleted✝
binder :
  SourceRedSeqDeletionBinderRun caller capture (layout.children.label (some source))
    (layout.children.label (some target)) deleted✝ bound✝ SourceLnfDeletionOutcome.returnedNone
outcomeEq : SourceRedSeqDeletionOutcome.returned true = SourceRedSeqDeletionOutcome.returned true
current : Option V → List (Option V)
deletedMemory : SourceOuterMemory layout none (some source) (some target) current deleted✝ env tree clock
storage :
  CallerGraphStorage deleted✝ layout.children.tree layout.children.dictionary layout.intervals layout.reverse
    layout.graph caller.predecessors
members :
  ∀ (a b : V),
    some b ∈ current (some a) ↔
      if NativeGraphSetMethod.remove = NativeGraphSetMethod.add then
        a = source ∧ b = target ∨ some b ∈ successors (some a)
      else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)
deletedCaller : SourceJointCallerMemory deleted✝ caller
bound :
  SourceOuterMemory layout none (some source) (some target) current bound✝ env tree clock ∧
    SourceJointCallerMemory bound✝ caller
frame : GraphPayloadFrame deleted✝ bound✝
deletedRetained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
            readSubscript deleted✝.heap (Value.reference dictionary) (Value.integer node) =
                some (Value.reference cell) ∧
              nativeSetMembers deleted✝.heap cell neighbor
boundRetained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
            readSubscript bound✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers bound✝.heap cell neighbor
cleanup :
  SourceCallerDeletionCleanupLoop caller (layout.children.label (some root))
    [layout.children.label (some source), layout.children.label (some target)] bound✝ bound✝
prefixTree : OwnedTreeFrame before deleted✝
prefixClock : CallerClockPayloadFrame before deleted✝
suffix : OwnedTreeFrame deleted✝ bound✝ ∧ CallerClockPayloadFrame deleted✝ bound✝
trees : OwnedTreeFrame before bound✝
clocks : StoredRegionFrame before bound✝ CallerClockPayloadRegion
address : Nat
role : StorageRole
owner : before.owners address = some role
key : Value
treeRole : role.isTree = true
⊢ (match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match bound✝.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none) =
    match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match before.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none
LNF/Reducible/SourceRedSeqDeletionNonTreeFields.lean:188:6: error: unsolved goals
case accepted.refine_2.inr
V : Type
layout : SourceLoopLayout (Option V)
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
root source target : V
C : Configuration V
successors : Option V → List (Option V)
before : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
callerMemory : SourceJointCallerMemory before caller
domain : SourceCallerGraphDomain before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock
parents : tree.parent = jungleSourceParent C.jungle
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
nonTree : tree.parent (some target) ≠ some (some source)
semanticNonTree : C.jungle.parent target ≠ some source
reads : GraphInputReads before.heap (loopGraphLayout layout) none successors
retained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∧
                (node ≠ (loopGraphLayout layout).label (some source) ∨
                  neighbor ≠ (loopGraphLayout layout).label (some target)) ∨
              dictionary = caller.predecessors ∧
                (node ≠ (loopGraphLayout layout).label (some target) ∨
                  neighbor ≠ (loopGraphLayout layout).label (some source))) ∧
            readSubscript before.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before.heap cell neighbor
deleted✝ bound✝ : OwnedHeap
data✝ : DfsSnapshotPayload
childField :
  readAttribute before.heap (Value.reference caller.dfs.tree) "succ" = some (Value.reference caller.dfs.successors)
snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data✝
remove :
  SourceCallerEdgeRun NativeGraphSetMethod.remove caller.successors caller.predecessors
    (layout.children.label (some source)) (layout.children.label (some target)) before deleted✝
binder :
  SourceRedSeqDeletionBinderRun caller capture (layout.children.label (some source))
    (layout.children.label (some target)) deleted✝ bound✝ SourceLnfDeletionOutcome.returnedNone
outcomeEq : SourceRedSeqDeletionOutcome.returned true = SourceRedSeqDeletionOutcome.returned true
current : Option V → List (Option V)
deletedMemory : SourceOuterMemory layout none (some source) (some target) current deleted✝ env tree clock
storage :
  CallerGraphStorage deleted✝ layout.children.tree layout.children.dictionary layout.intervals layout.reverse
    layout.graph caller.predecessors
members :
  ∀ (a b : V),
    some b ∈ current (some a) ↔
      if NativeGraphSetMethod.remove = NativeGraphSetMethod.add then
        a = source ∧ b = target ∨ some b ∈ successors (some a)
      else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)
deletedCaller : SourceJointCallerMemory deleted✝ caller
bound :
  SourceOuterMemory layout none (some source) (some target) current bound✝ env tree clock ∧
    SourceJointCallerMemory bound✝ caller
frame : GraphPayloadFrame deleted✝ bound✝
deletedRetained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
            readSubscript deleted✝.heap (Value.reference dictionary) (Value.integer node) =
                some (Value.reference cell) ∧
              nativeSetMembers deleted✝.heap cell neighbor
boundRetained :
  ∀ (node : Int),
    node ∈ [(loopGraphLayout layout).label (some source), (loopGraphLayout layout).label (some target)] →
      node = (loopGraphLayout layout).label (some root) ∨
        ∃ dictionary cell neighbor,
          (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
            readSubscript bound✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers bound✝.heap cell neighbor
cleanup :
  SourceCallerDeletionCleanupLoop caller (layout.children.label (some root))
    [layout.children.label (some source), layout.children.label (some target)] bound✝ bound✝
prefixTree : OwnedTreeFrame before deleted✝
prefixClock : CallerClockPayloadFrame before deleted✝
suffix : OwnedTreeFrame deleted✝ bound✝ ∧ CallerClockPayloadFrame deleted✝ bound✝
trees : OwnedTreeFrame before bound✝
clocks : StoredRegionFrame before bound✝ CallerClockPayloadRegion
address : Nat
role : StorageRole
owner : before.owners address = some role
key : Value
clockRole : CallerClockPayloadRegion role
⊢ (match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match bound✝.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none) =
    match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match before.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none
LNF/Reducible/SourceRedSeqDeletionNonTreeFields.lean:187:33: warning: This simp argument is unused:
  (trees _ _ owner treeRole).1

Hint: Omit it from the simp argument list.
  [apply] simp only [readSubscript]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRedSeqDeletionNonTreeFields.lean:188:33: warning: This simp argument is unused:
  (clocks _ _ owner clockRole).1

Hint: Omit it from the simp argument list.
  [apply] simp only [readSubscript]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqDeletionNonTreeFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqDeletionNonTreeFields.log
