Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[352/352] Compile LNF.Reducible.SourceUfRejectPairedRollback
LNF/Reducible/SourceUfRejectPairedRollback.lean:151:33: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
succ pred successor predecessor : Nat
x y : Int
hadSucc hadPred : Bool
registry : GraphCellRegistry before pred
succRead : readSubscript before.heap (Value.reference succ) (Value.integer x) = some (Value.reference successor)
predRead : readSubscript before.heap (Value.reference pred) (Value.integer y) = some (Value.reference predecessor)
middle✝ : OwnedHeap
first : SourceUfRejectDiscardRun succ x y hadSucc before middle✝
second : SourceUfRejectDiscardRun pred y x hadPred middle✝ after
entries : Int → Option Value
order : List Int
typed : before.heap pred = some (Object.dictionary entries order)
frame : middle✝.heap pred = before.heap pred
⊢ Heap
LNF/Reducible/SourceUfRejectPairedRollback.lean:189:71: error: `simp` made no progress
LNF/Reducible/SourceUfRejectPairedRollback.lean:190:71: error: `simp` made no progress
LNF/Reducible/SourceUfRejectPairedRollback.lean:219:24: error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
LNF/Reducible/SourceUfRejectPairedRollback.lean:221:34: error: No goals to be solved
LNF/Reducible/SourceUfRejectPairedRollback.lean:220:2: error: Type mismatch
  Eq.trans (congrArg (fun values => values cell) cleaned)
    (Eq.trans atCell
      (Eq.mpr
        (id
          (congrArg
            (fun _a =>
              conditionalDiscard hadPred predecessor x (conditionalDiscard hadSucc successor y _a) cell =
                conditionalDiscard hadPred predecessor x
                  (conditionalDiscard hadSucc successor y
                    (nativeGraphSetUpdate NativeGraphSetMethod.add predecessor x
                      (nativeGraphSetUpdate NativeGraphSetMethod.add successor y (nativeSetMembers before.heap))))
                  cell)
            added))
        (Eq.refl
          (conditionalDiscard hadPred predecessor x
            (conditionalDiscard hadSucc successor y
              (nativeGraphSetUpdate NativeGraphSetMethod.add predecessor x
                (nativeGraphSetUpdate NativeGraphSetMethod.add successor y (nativeSetMembers before.heap))))
            cell))))
has type
  nativeSetMembers final.heap cell =
    conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y
        (nativeGraphSetUpdate NativeGraphSetMethod.add predecessor x
          (nativeGraphSetUpdate NativeGraphSetMethod.add successor y (nativeSetMembers before.heap))))
      cell
but is expected to have type
  nativeSetMembers final.heap cell = nativeSetMembers before.heap cell
LNF/Reducible/SourceUfRejectPairedRollback.lean:218:34: warning: This simp argument is unused:
  nativeGraphSetUpdate

Hint: Omit it from the simp argument list.
  [apply] simp only [conditionalDiscard]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectPairedRollback; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectPairedRollback.log
