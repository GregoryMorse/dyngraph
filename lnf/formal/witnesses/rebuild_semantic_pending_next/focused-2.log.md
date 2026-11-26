Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[448/448] Compile LNF.Reducible.SourceRebuildSemanticPendingNext
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:102:16: error: don't know how to synthesize implicit argument `row`
  @sourceRebuildSemanticPendingDebt_nativeNext V layout successors rootValues previous before after cursor allsources
    visited localIndex receiver index child ?m.38 reads roots typed visitedTyped run
context:
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
rootValues previous : List Value
before : OwnedHeap
after : Heap
cursor allsources visited localIndex : Nat
receiver : Value
index child : Int
row : RebuildPendingRow
reads : GraphInputReads before.heap layout none successors
roots : before.heap allsources = some (Object.array rootValues)
typed : before.heap cursor = some (Object.array [receiver, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
run : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) after
guard : nativeIntSetContains after (Value.reference visited) child = some true
⊢ RebuildPendingRow
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:102:7: error: failed to infer `have` declaration type
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:101:111: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
rootValues previous : List Value
before : OwnedHeap
after : Heap
cursor allsources visited localIndex : Nat
receiver : Value
index child : Int
row : RebuildPendingRow
reads : GraphInputReads before.heap layout none successors
roots : before.heap allsources = some (Object.array rootValues)
typed : before.heap cursor = some (Object.array [receiver, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
run : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) after
guard : nativeIntSetContains after (Value.reference visited) child = some true
⊢ ∀ (candidate : Int),
    SourceRebuildSemanticPendingDebt { heap := after, owners := before.owners } layout successors rootValues allsources
        visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticPendingNext; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticPendingNext.log
