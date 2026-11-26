Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[448/448] Compile LNF.Reducible.SourceRebuildSemanticPendingNext
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:10:44: warning: Variable name `values` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _values

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:68:11: error: don't know how to synthesize implicit argument `values`
  @nativeNext_otherArray before.heap after cursor address localIndex receiver index child ?m.432 typed same run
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
valid : SourceRebuildPendingCursor before row.snd.snd
typed : before.heap cursor = some (Object.array [receiver, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
run : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) after
contents :
  ∀ (node : Option V),
    sourceRebuildIterable before.heap (sourceRebuildSemanticReceiver layout allsources node) =
      some (sourceRebuildSemanticValues layout successors rootValues node)
visitedFrame : after visited = before.heap visited
advanced : after cursor = some (Object.array [receiver, Value.integer (index + 1)])
candidate : Int
node : Option V
label : row.snd.fst = layout.label node
address : Nat
rowIndex : Int
equal : row.snd.snd = Value.reference address
owned : before.owners address = some (StorageRole.privateStorage 11)
rowTyped :
  before.heap address =
    some (Object.array [sourceRebuildSemanticReceiver layout allsources node, Value.integer rowIndex])
suffix :
  SourceRebuildSuffixDebt before.heap visited (sourceRebuildSemanticValues layout successors rootValues node) rowIndex
    candidate
same : ¬address = cursor
⊢ List Value
LNF/Reducible/SourceRebuildSemanticPendingNext.lean:123:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  nativeIntSetContains before.heap (Value.reference visited) child
in the target expression
  SourceRebuildSuffixDebt before.heap visited (sourceRebuildSemanticValues layout successors rootValues node) rowIndex
    child

case mpr.inr.inr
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
valid : SourceRebuildPendingCursor before row.snd.snd
typed : before.heap cursor = some (Object.array [receiver, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
run : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) after
guard : nativeIntSetContains after (Value.reference visited) child = some true
split :
  ∀ (candidate : Int),
    SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt { heap := after, owners := before.owners } layout successors rootValues
          allsources visited row candidate ∨
        row.snd.snd = Value.reference cursor ∧
          candidate = child ∧
            SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate
visitedFrame : after visited = before.heap visited
present : nativeIntSetContains before.heap (Value.reference visited) child = some true
equal✝ : row.snd.snd = Value.reference cursor
debt : SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row child
node : Option V
label : row.snd.fst = layout.label node
address : Nat
rowIndex : Int
equal : row.snd.snd = Value.reference address
owned : before.owners address = some (StorageRole.privateStorage 11)
rowTyped :
  before.heap address =
    some (Object.array [sourceRebuildSemanticReceiver layout allsources node, Value.integer rowIndex])
suffix :
  SourceRebuildSuffixDebt before.heap visited (sourceRebuildSemanticValues layout successors rootValues node) rowIndex
    child
⊢ SourceRebuildSemanticPendingDebt { heap := after, owners := before.owners } layout successors rootValues allsources
    visited row child

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticPendingNext; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticPendingNext.log
