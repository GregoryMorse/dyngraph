Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[352/352] Compile LNF.Reducible.SourceUfRejectPairedRollback
LNF/Reducible/SourceUfRejectPairedRollback.lean:216:88: error: unsolved goals
before inserted probed dryAfter final : OwnedHeap
tree children intervals reverse succ pred successor predecessor : Nat
x y : Int
layout : UfDryRunLayout
body : Nat
result : UfDryRunOutcome
hadSucc hadPred : Bool
storage : CallerGraphStorage before tree children intervals reverse succ pred
succRead : readSubscript before.heap (Value.reference succ) (Value.integer x) = some (Value.reference successor)
predRead : readSubscript before.heap (Value.reference pred) (Value.integer y) = some (Value.reference predecessor)
succFlag : hadSucc = true ↔ nativeSetMembers before.heap successor y
predFlag : hadPred = true ↔ nativeSetMembers before.heap predecessor x
insert : SourceCallerEdgeRun NativeGraphSetMethod.add succ pred x y before inserted
dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed
dry : SourceUfDryCallRun layout x y probed dryAfter result body
cleanup : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred dryAfter final
insertedStorage : CallerGraphStorage inserted tree children intervals reverse succ pred
graph :
  GraphCellRegistry dryAfter succ ∧
    GraphCellRegistry dryAfter pred ∧
      dryAfter.heap succ = inserted.heap succ ∧
        dryAfter.heap pred = inserted.heap pred ∧
          ∀ (dictionary : Nat),
            dictionary = succ ∨ dictionary = pred →
              ∀ (key : Int) (cell : Nat),
                readSubscript inserted.heap (Value.reference dictionary) (Value.integer key) =
                    some (Value.reference cell) →
                  readSubscript dryAfter.heap (Value.reference dictionary) (Value.integer key) =
                      some (Value.reference cell) ∧
                    dryAfter.heap cell = inserted.heap cell ∧ dryAfter.owners cell = inserted.owners cell
succEntries : Int → Option Value
succOrder : List Int
succTyped : before.heap succ = some (Object.dictionary succEntries succOrder)
predEntries : Int → Option Value
predOrder : List Int
predTyped : before.heap pred = some (Object.dictionary predEntries predOrder)
insertSucc : inserted.heap succ = before.heap succ
insertPred : inserted.heap pred = before.heap pred
succFrame : dryAfter.heap succ = before.heap succ
predFrame : dryAfter.heap pred = before.heap pred
currentSucc : readSubscript dryAfter.heap (Value.reference succ) (Value.integer x) = some (Value.reference successor)
currentPred : readSubscript dryAfter.heap (Value.reference pred) (Value.integer y) = some (Value.reference predecessor)
cleanupFrame : final.owners = dryAfter.owners ∧ NonSetHeapFrame dryAfter.heap final.heap
finalSucc : final.heap succ = dryAfter.heap succ
finalPred : final.heap pred = dryAfter.heap pred
fullSucc : final.heap succ = before.heap succ
fullPred : final.heap pred = before.heap pred
cleaned :
  nativeSetMembers final.heap =
    conditionalDiscard hadPred predecessor x (conditionalDiscard hadSucc successor y (nativeSetMembers dryAfter.heap))
added :
  nativeSetMembers inserted.heap =
    nativeGraphSetUpdate NativeGraphSetMethod.add predecessor x
      (nativeGraphSetUpdate NativeGraphSetMethod.add successor y (nativeSetMembers before.heap))
cancelled :
  conditionalDiscard hadPred predecessor x
      (conditionalDiscard hadSucc successor y
        (nativeGraphSetUpdate NativeGraphSetMethod.add predecessor x
          (nativeGraphSetUpdate NativeGraphSetMethod.add successor y (nativeSetMembers before.heap)))) =
    nativeSetMembers before.heap
dictionary : Nat
selected : dictionary = succ ∨ dictionary = pred
key : Int
cell : Nat
read : readSubscript before.heap (Value.reference dictionary) (Value.integer key) = some (Value.reference cell)
insertDict : inserted.heap dictionary = before.heap dictionary
insertedRead :
  readSubscript inserted.heap (Value.reference dictionary) (Value.integer key) = some (Value.reference cell)
rowFrame : dryAfter.heap cell = inserted.heap cell
members : nativeSetMembers dryAfter.heap cell = nativeSetMembers inserted.heap cell
finalDict : final.heap dictionary = before.heap dictionary
candidate : Int
⊢ (if hadPred = true then
        if hadSucc = true then nativeSetMembers dryAfter.heap
        else nativeGraphSetUpdate NativeGraphSetMethod.discard successor y (nativeSetMembers dryAfter.heap)
      else
        nativeGraphSetUpdate NativeGraphSetMethod.discard predecessor x
          (if hadSucc = true then nativeSetMembers dryAfter.heap
          else nativeGraphSetUpdate NativeGraphSetMethod.discard successor y (nativeSetMembers dryAfter.heap)))
      cell candidate =
    (if hadPred = true then
        if hadSucc = true then nativeSetMembers inserted.heap
        else nativeGraphSetUpdate NativeGraphSetMethod.discard successor y (nativeSetMembers inserted.heap)
      else
        nativeGraphSetUpdate NativeGraphSetMethod.discard predecessor x
          (if hadSucc = true then nativeSetMembers inserted.heap
          else nativeGraphSetUpdate NativeGraphSetMethod.discard successor y (nativeSetMembers inserted.heap)))
      cell candidate
LNF/Reducible/SourceUfRejectPairedRollback.lean:218:34: warning: This simp argument is unused:
  nativeGraphSetUpdate

Hint: Omit it from the simp argument list.
  [apply] simp only [conditionalDiscard, members]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRejectPairedRollback.lean:218:55: warning: This simp argument is unused:
  members

Hint: Omit it from the simp argument list.
  [apply] simp only [conditionalDiscard, nativeGraphSetUpdate]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectPairedRollback; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectPairedRollback.log
