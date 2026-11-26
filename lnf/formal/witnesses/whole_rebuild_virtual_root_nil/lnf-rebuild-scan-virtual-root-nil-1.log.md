Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[506/506] Compile LNF.Reducible.SourceRebuildScanVirtualRootNil
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:31:62: error: Application type mismatch: The argument
  virtualLabel
has type
  layout.label none = 0
but is expected to have type
  { heap := nextHeap✝, owners := before✝.owners }.owners cursor = some (StorageRole.privateStorage 11)
in the application
  ih (maintainedHistory_projection storage history) (sourceRebuildNext_virtualRootNil domain next)
    (sourceRebuildNativeNext_semanticGraphReads reads next) virtualLabel
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:41:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
before after : OwnedHeap
tree children intervals reverse stack visited cursor localIndex : Nat
node : V
time finalTime : Int
virtualLabel : layout.label none = 0
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack (layout.label (some node)) child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
index : Int
storage : MaintainedBackendStorage before✝ tree children intervals reverse layout.dictionary
domain : SourceRebuildVirtualRootNil before✝.heap tree
reads : GraphInputReads before✝.heap layout none successors
owned : before✝.owners cursor = some (StorageRole.privateStorage 11)
typed : before✝.heap cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
child : V
member : some child ∈ successors (some node)
label : layout.label (some child) = child✝
history :
  MaintainedBackendHistory tree children intervals reverse layout.dictionary before✝
    { heap := nextHeap✝, owners := before✝.owners }
same : 0 = layout.label ?m.180
⊢ False
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:42:10: error: Type mismatch: After simplification, term
  descend
 has type
  SourceRebuildDescendRun tree children stack (layout.label (some node)) child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
but is expected to have type
  SourceRebuildDescendRun tree children ?m.150 ?m.151 (layout.label ?m.180) ?m.153
    { heap := nextHeap✝, owners := before✝.owners } after✝
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:79:6: error: Application type mismatch: The argument
  virtualLabel
has type
  label none = 0
but is expected to have type
  { heap := nextHeap, owners := before.owners }.owners cursor = some (StorageRole.privateStorage 11)
in the application
  ih (maintainedHistory_projection storage history) (sourceRebuildNext_virtualRootNil domain next) virtualLabel
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:88:7: error: unsolved goals
V : Type u
label : Option V → Int
before after : OwnedHeap
tree children intervals reverse graph stack visited cursor allsources localIndex : Nat
time finalTime : Int
values : List Value
virtualLabel : label none = 0
injective : Function.Injective label
real : ∀ (value : Value), value ∈ values → ∃ node, value = Value.integer (label (some node))
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack 0 child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
index : Int
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
domain : SourceRebuildVirtualRootNil before✝.heap tree
owned : before✝.owners cursor = some (StorageRole.privateStorage 11)
typed : before✝.heap cursor = some (Object.array [Value.reference allsources, Value.integer index])
rootOwned : before✝.owners allsources = some (StorageRole.privateStorage 8)
roots : before✝.heap allsources = some (Object.array values)
child : V
equal : label (some child) = child✝
history :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := nextHeap✝, owners := before✝.owners }
same : 0 = label ?m.338
⊢ False
LNF/Reducible/SourceRebuildScanVirtualRootNil.lean:89:10: error: Type mismatch: After simplification, term
  descend
 has type
  SourceRebuildDescendRun tree children stack 0 child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
but is expected to have type
  SourceRebuildDescendRun tree children ?m.309 ?m.310 (label ?m.338) ?m.312
    { heap := nextHeap✝, owners := before✝.owners } after✝

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanVirtualRootNil; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanVirtualRootNil.log
