Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[545/545] Compile LNF.Reducible.SourceCallerConstructedOuterHeap
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:48:58: error: unsolved goals
case mk
V : Type u
origin initialized registered seeded sourced after : OwnedHeap
layout : SourceRedSeqStateLayout
treeLayout : TreeConstructorLayout
nodes : List V
edges : List (V × V)
label : Option V → Int
root : V
sources allsources stack visited intervals reverse : Nat
live : StorageLive origin
rootLabel : label (some root) = 1
virtualLabel : label none = 0
injective : Function.Injective label
covered : ∀ (node : V), node ∈ nodes ∨ node = root
init : SourceRedSeqStateRun layout 1 origin initialized
registration :
  SourceCallerInsertionRegisterLoop layout (List.map (fun node => label (some node)) nodes) initialized registered
seed : SourceCallerSeedEdges label layout edges registered seeded
sourceArgument :
  allocateOwned seeded sources (StorageRole.privateStorage 7) (Object.array [Value.integer 1]) = some sourced
run :
  SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced
    after
children : ChildLayout (Option V)
parents : Nat
tree : HybridTree (Option V)
childLabel : children.label = label
treeSame : children.tree = treeLayout.tree
childDictionary : children.dictionary = treeLayout.successors
hierarchy : GraphHierarchy after children parents none tree
nilOnlyRoot : ∀ (node : Option V), tree.parent node = none ↔ node = none
clock : HybridClock (Option V)
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
graphLabel : graph.label = label
graphAddress : graph.dictionary = layout.successors
afterLive : StorageLive after
graphMemory : GraphSourceMemory after graph none successors
members : ∀ (a b : V), some b ∈ successors (some a) ↔ (a, b) ∈ edges
label✝ : Option V → Int
injective✝ : Function.Injective label✝
intervals✝ reverse✝ : Nat
cell✝ : Option V → Nat
clockLabel :
  { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.label =
    label
intervalSame :
  { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.intervals =
    intervals
reverseSame :
  { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.reverse =
    reverse
events :
  ClockEventMemory after
    { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ } clock
right✝ :
  ∀ (node : Option V),
    after.owners
        ({ label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.cell
          node) =
      some (StorageRole.intervalList (label node))
outer : SourceLoopLayout (Option V) :=
  { children := children, parent := parents,
    intervals :=
      { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝,
          cell := cell✝ }.intervals,
    reverse :=
      { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.reverse,
    intervalCell :=
      { label := label✝, injective := injective✝, intervals := intervals✝, reverse := reverse✝, cell := cell✝ }.cell,
    window := 0, graph := graph.dictionary, graphCell := graph.cell, stack := stack, visited := visited }
⊢ label = label✝
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:51:52: error: unsolved goals
case mk
V : Type u
origin initialized registered seeded sourced after : OwnedHeap
layout : SourceRedSeqStateLayout
treeLayout : TreeConstructorLayout
nodes : List V
edges : List (V × V)
label : Option V → Int
root : V
sources allsources stack visited intervals reverse : Nat
live : StorageLive origin
rootLabel : label (some root) = 1
virtualLabel : label none = 0
injective : Function.Injective label
covered : ∀ (node : V), node ∈ nodes ∨ node = root
init : SourceRedSeqStateRun layout 1 origin initialized
registration :
  SourceCallerInsertionRegisterLoop layout (List.map (fun node => label (some node)) nodes) initialized registered
seed : SourceCallerSeedEdges label layout edges registered seeded
sourceArgument :
  allocateOwned seeded sources (StorageRole.privateStorage 7) (Object.array [Value.integer 1]) = some sourced
run :
  SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced
    after
children : ChildLayout (Option V)
parents : Nat
tree : HybridTree (Option V)
childLabel : children.label = label
treeSame : children.tree = treeLayout.tree
childDictionary : children.dictionary = treeLayout.successors
hierarchy : GraphHierarchy after children parents none tree
nilOnlyRoot : ∀ (node : Option V), tree.parent node = none ↔ node = none
clockLayout : ClockLayout (Option V)
clock : HybridClock (Option V)
clockLabel : clockLayout.label = label
intervalSame : clockLayout.intervals = intervals
reverseSame : clockLayout.reverse = reverse
events : ClockEventMemory after clockLayout clock
right✝ : ∀ (node : Option V), after.owners (clockLayout.cell node) = some (StorageRole.intervalList (label node))
successors : Option V → List (Option V)
afterLive : StorageLive after
members : ∀ (a b : V), some b ∈ successors (some a) ↔ (a, b) ∈ edges
label✝ : Option V → Int
injective✝ : Function.Injective label✝
dictionary✝ : Nat
cell✝ : Option V → Nat
graphLabel : { label := label✝, injective := injective✝, dictionary := dictionary✝, cell := cell✝ }.label = label
graphAddress :
  { label := label✝, injective := injective✝, dictionary := dictionary✝, cell := cell✝ }.dictionary = layout.successors
graphMemory :
  GraphSourceMemory after { label := label✝, injective := injective✝, dictionary := dictionary✝, cell := cell✝ } none
    successors
outer : SourceLoopLayout (Option V) :=
  { children := children, parent := parents, intervals := clockLayout.intervals, reverse := clockLayout.reverse,
    intervalCell := clockLayout.cell, window := 0,
    graph := { label := label✝, injective := injective✝, dictionary := dictionary✝, cell := cell✝ }.dictionary,
    graphCell := { label := label✝, injective := injective✝, dictionary := dictionary✝, cell := cell✝ }.cell,
    stack := stack, visited := visited }
clockSame : loopClockLayout outer = clockLayout
⊢ label = label✝
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:50:43: warning: This simp argument is unused:
  clockLabel

Hint: Omit it from the simp argument list.
  [apply] simp [loopClockLayout, outer, childLabel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:53:43: warning: This simp argument is unused:
  graphLabel

Hint: Omit it from the simp argument list.
  [apply] simp [loopGraphLayout, outer, childLabel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedOuterHeap; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedOuterHeap.log
