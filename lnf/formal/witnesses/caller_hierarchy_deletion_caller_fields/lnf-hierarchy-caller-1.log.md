Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[427/427] Compile LNF.Reducible.SourceCallerHierarchyDeletionCallerFields
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:91:7: error: unexpected token 'protected'; expected '(', ':=', '|' or term
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:91:7: error: Missing cases:
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:90:76: error: unsolved goals
N : Type
layout : SourceLoopLayout N
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
source target : N
before after : OwnedHeap
parentAddress : Nat
tree : HybridTree N
outcome : SourceLnfDeletionOutcome
callerMemory : SourceJointCallerMemory before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : HierarchyMemory before layout.children parentAddress tree
nonTree : tree.parent target ≠ some source
run :
  SourceRedSeqDeletionBinderRun caller capture (layout.children.label source) (layout.children.label target) before
    after outcome
⊢ SourceJointCallerMemory after caller ∧
    GraphPayloadFrame before after ∧ OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:91:16: error: unexpected token ':='; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:104:94: error: unexpected token '⟩'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:113:94: error: unexpected token '⟩'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerHierarchyDeletionCallerFields.lean:171:38: error: don't know how to synthesize placeholder for argument `state`
context:
V : Type
layout : SourceLoopLayout (Option V)
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
root source target : V
C : Configuration V
successors : Option V → List (Option V)
before : OwnedHeap
tree : HybridTree (Option V)
parentAddress : Nat
callerMemory : SourceJointCallerMemory before caller
domain : SourceCallerGraphDomain before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : HierarchyMemory before layout.children parentAddress tree
reads : GraphInputReads before.heap (loopGraphLayout layout) none successors
parents : tree.parent = jungleSourceParent C.jungle
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
nonTree : tree.parent (some target) ≠ some (some source)
semanticNonTree : C.jungle.parent target ≠ some source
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
prefixTree : OwnedTreeFrame before deleted✝
deletedMemory : HierarchyMemory deleted✝ layout.children parentAddress tree
deletedCaller : SourceJointCallerMemory deleted✝ caller
bound :
  SourceJointCallerMemory bound✝ caller ∧
    GraphPayloadFrame deleted✝ bound✝ ∧ OwnedTreeFrame deleted✝ bound✝ ∧ CallerClockPayloadFrame deleted✝ bound✝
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
prefixClock : CallerClockPayloadFrame before deleted✝
trees : OwnedTreeFrame before bound✝
clocks : StoredRegionFrame before bound✝ CallerClockPayloadRegion
current : Option V → List (Option V)
currentReads : GraphInputReads deleted✝.heap (loopGraphLayout layout) none current
members :
  ∀ (a b : V),
    some b ∈ current (some a) ↔
      if NativeGraphSetMethod.remove = NativeGraphSetMethod.add then
        a = source ∧ b = target ∨ some b ∈ successors (some a)
      else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)
⊢ OwnedHeap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerHierarchyDeletionCallerFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerHierarchyDeletionCallerFields.log
