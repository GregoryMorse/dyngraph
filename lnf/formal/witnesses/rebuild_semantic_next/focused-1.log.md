Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[407/407] Compile LNF.Reducible.SourceRebuildSemanticNext
LNF/Reducible/SourceRebuildSemanticNext.lean:20:11: error(lean.unknownIdentifier): Unknown identifier `arrayMutation_setObjectFrame`
LNF/Reducible/SourceRebuildSemanticNext.lean:48:5: error: unsolved goals
V : Type u
heap after : Heap
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
cursor : Value
localIndex : Nat
node : V
nativeChild : Int
reads : GraphInputReads heap layout none successors
source : readSubscript heap cursor (Value.integer 0) = some (Value.reference (layout.cell (some node)))
run : SourceRebuildNextRun none cursor localIndex heap (some nativeChild) after
zero : SourceRebuildNextRun none cursor 0 heap (some nativeChild) after
⊢ encodeNodes layout.label (successors (some node)) = encodeNodes ?m.170 ?m.171
LNF/Reducible/SourceRebuildSemanticNext.lean:49:2: error: Tactic `cases` failed: major premise type is not an inductive type
  ?m.165

Explanation: the `cases` tactic is for constructor-based reasoning as well as for applying custom cases principles with a 'using' clause or a registered '@[cases_eliminator]' theorem. The above type neither is an inductive type nor has a registered theorem.

V : Type u
heap after : Heap
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
cursor : Value
localIndex : Nat
node : V
nativeChild : Int
reads : GraphInputReads heap layout none successors
source : readSubscript heap cursor (Value.integer 0) = some (Value.reference (layout.cell (some node)))
run : SourceRebuildNextRun none cursor localIndex heap (some nativeChild) after
zero : SourceRebuildNextRun none cursor 0 heap (some nativeChild) after
decoded : ?m.165
member : decoded ∈ ?m.171
label : ?m.170 decoded = nativeChild
⊢ ∃ child, some child ∈ successors (some node) ∧ layout.label (some child) = nativeChild
LNF/Reducible/SourceRebuildSemanticNext.lean:60:16: error: don't know how to synthesize placeholder
context:
heap after : Heap
address : Nat
receiver : Value
index : Int
localIndex : Nat
typed : heap address = some (Object.array [receiver, Value.integer index])
source✝ : Value
index✝ node✝ : Int
values✝ : List Value
mode : none = none
sourceRead : readSubscript heap (Value.reference address) (Value.integer 0) = some source✝
indexRead : readSubscript heap (Value.reference address) (Value.integer 1) = some (Value.integer index✝)
nonnegative : 0 ≤ index✝
valuesRead : sourceRebuildIterable heap source✝ = some values✝
yieldRead : values✝[index✝.toNat]? = some (Value.integer node✝)
advance : arraySet heap (Value.reference address) 1 (Value.integer (index✝ + 1)) = some after
⊢ Int
LNF/Reducible/SourceRebuildSemanticNext.lean:85:27: error: Type mismatch: After simplification, term
  nextTyped
 has type
  nextHeap✝ address = some (Object.array [Value.reference (layout.cell (some node)), Value.integer (index + 1)])
but is expected to have type
  nextHeap✝ address = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
LNF/Reducible/SourceRebuildSemanticNext.lean:88:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited address : Nat
node : V
time finalTime index : Int
localIndex✝ : Nat
before✝ after✝ : OwnedHeap
localIndex : Nat
before after : OwnedHeap
nextHeap : Heap
child : Int
next : SourceRebuildNextRun none (Value.reference address) localIndex before.heap (some child) nextHeap
guard : nativeIntSetContains nextHeap (Value.reference visited) child = some false
descend :
  SourceRebuildDescendRun tree children stack (layout.label (some node)) child (Value.reference address)
    { heap := nextHeap, owners := before.owners } after
reads : GraphInputReads before.heap layout none successors
typed : before.heap address = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
⊢ layout.cell (some node) = layout.cell (some ?m.123)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticNext; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticNext.log
