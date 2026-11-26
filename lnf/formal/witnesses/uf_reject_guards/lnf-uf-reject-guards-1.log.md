Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[350/350] Compile LNF.Reducible.SourceUfRejectGuardBinding
LNF/Reducible/SourceUfRejectGuardBinding.lean:77:22: error: don't know how to synthesize implicit argument `value`
  @native_guard captured.heap succ succCell x ?m.246 succEntries succOrder succValues (Eq.trans succFrame succTyped)
    currentX (Eq.trans (frame succCell (Object.set (List.map Value.integer succValues)) succRow) succRow)
context:
before captured registered : OwnedHeap
self succ pred succCell predCell : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
x y : Int
hadSucc hadPred : Bool
succEntries predEntries : Int → Option Value
succOrder predOrder succValues predValues : List Int
yReceiver : Value
succTyped : before.heap succ = some (Object.dictionary succEntries succOrder)
predTyped : before.heap pred = some (Object.dictionary predEntries predOrder)
xRead : readSubscript before.heap (Value.reference succ) (Value.integer x) = some (Value.reference succCell)
yRead : readSubscript before.heap (Value.reference succ) (Value.integer y) = some yReceiver
predRead : readSubscript before.heap (Value.reference pred) (Value.integer y) = some (Value.reference predCell)
succRow : before.heap succCell = some (Object.set (List.map Value.integer succValues))
predRow : before.heap predCell = some (Object.set (List.map Value.integer predValues))
capture : SourceUfInsertionCaptureRun self targets saved before links captured
successor : sourceUfEdgeWasPresent captured.heap succ x y = some hadSucc
predecessor : sourceUfEdgeWasPresent captured.heap pred y x = some hadPred
registration : SourceUfCallerRegistrationRun self succ pred targets x y captured registered
frame : ExistingObjectFrame before.heap captured.heap
succFrame : captured.heap succ = before.heap succ
predFrame : captured.heap pred = before.heap pred
currentX : readSubscript captured.heap (Value.reference succ) (Value.integer x) = some (Value.reference succCell)
currentY : readSubscript captured.heap (Value.reference succ) (Value.integer y) = some yReceiver
currentPred : readSubscript captured.heap (Value.reference pred) (Value.integer y) = some (Value.reference predCell)
empty : sourceUfNewlyAdded captured.heap succ x y = []
identity : registered = captured
⊢ Int
LNF/Reducible/SourceUfRejectGuardBinding.lean:77:9: error: failed to infer `have` declaration type
LNF/Reducible/SourceUfRejectGuardBinding.lean:99:6: error: Type mismatch
  sets
has type
  Object.set (List.map Value.integer previous) = Object.set (List.map Value.integer original)
but is expected to have type
  List.map Value.integer previous = List.map Value.integer original
LNF/Reducible/SourceUfRejectGuardBinding.lean:100:10: error(lean.unknownIdentifier): Unknown constant `List.map_injective`
LNF/Reducible/SourceUfRejectGuardBinding.lean:103:48: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
LNF/Reducible/SourceUfRejectGuardBinding.lean:107:16: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
LNF/Reducible/SourceUfRejectGuardBinding.lean:111:18: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceUfRejectGuardBinding.lean:119:8: error: Type mismatch
  sets
has type
  Object.set (List.map Value.integer prior) = Object.set (List.map Value.integer current)
but is expected to have type
  List.map Value.integer prior = List.map Value.integer current
LNF/Reducible/SourceUfRejectGuardBinding.lean:120:12: error(lean.unknownIdentifier): Unknown constant `List.map_injective`
LNF/Reducible/SourceUfRejectGuardBinding.lean:125:49: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
LNF/Reducible/SourceUfRejectGuardBinding.lean:125:59: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
LNF/Reducible/SourceUfRejectGuardBinding.lean:125:15: warning: This simp argument is unused:
  NativeGraphSetMethod.noConfusion

Hint: Omit it from the simp argument list.
  [apply] simp only [if_false, if_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRejectGuardBinding.lean:125:49: warning: This simp argument is unused:
  if_false

Hint: Omit it from the simp argument list.
  [apply] simp only [NativeGraphSetMethod.noConfusion, if_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectGuardBinding; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectGuardBinding.log
