Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[447/447] Compile LNF.Reducible.SourceRebuildSemanticPendingPreparation
LNF/Reducible/SourceRebuildSemanticPendingPreparation.lean:102:40: error(lean.inferBinderTypeFailed): Failed to infer type of binder `index`
LNF/Reducible/SourceRebuildSemanticPendingPreparation.lean:102:31: error(lean.inferBinderTypeFailed): Failed to infer type of binder `receiver`
LNF/Reducible/SourceRebuildSemanticPendingPreparation.lean:92:130: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
rootValues previous : List Value
before after : OwnedHeap
intervals reverse graph allsources visited : Nat
node time nextTime : Int
prepared : Value
row : RebuildPendingRow
valid : SourceRebuildPendingCursor before row.snd.snd
visitedTyped : before.heap visited = some (Object.set previous)
run :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time Value.none before prepared nextTime
    after
current : List Value
currentTyped : after.heap visited = some (Object.set current)
membership :
  ∀ (candidate : Value),
    candidate ∈ current ↔ candidate ∈ previous ∨ Value.none = Value.none ∧ candidate = Value.integer node
clock : nextTime = time + if Value.none = Value.none then 1 else 0
falseRelation :
  ∀ (candidate : Int),
    nativeIntSetContains after.heap (Value.reference visited) candidate = some false ↔
      candidate ≠ node ∧ nativeIntSetContains before.heap (Value.reference visited) candidate = some false
⊢ ∀ (candidate : Int),
    SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      candidate ≠ node ∧
        SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticPendingPreparation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticPendingPreparation.log
