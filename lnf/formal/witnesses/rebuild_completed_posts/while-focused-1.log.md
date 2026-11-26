Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[470/470] Compile LNF.Reducible.SourceRebuildCompletedPosts
LNF/Reducible/SourceRebuildCompletedPosts.lean:149:47: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph allsources visited : Nat
order : Option Nat
node time : Int
pre prepared : Value
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse graph
shape : SourceIntervalPayloadShape before.heap intervals
coverage :
  ∀ (candidate : Int),
    SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row, row ∈ rows ∧ row.snd.fst = candidate
entered✝ : OwnedHeap
pending : pre = Value.none
clock : SourceRebuildEnterClockRun intervals reverse visited node time before entered✝
iterator : SourceRebuildPreRun graph allsources order node entered✝ prepared after
enteredShape : SourceIntervalPayloadShape entered✝.heap intervals
enteredStorage : MaintainedBackendStorage entered✝ tree children intervals reverse graph
timestamp : TimestampStorage entered✝.owners entered✝.heap (Value.reference intervals) (Value.reference reverse)
same : intervals = timestamp.intervalAddress
typed : entered✝.heap intervals = some (Object.dictionary timestamp.intervalEntries timestamp.intervalOrder)
candidate : Int
unfinished : SourceRebuildUnfinishedPost after.heap intervals candidate
equal : ¬candidate = node
⊢ Heap
LNF/Reducible/SourceRebuildCompletedPosts.lean:218:30: error(lean.unknownIdentifier): Unknown constant `List.length_eq_zero.mp`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildCompletedPosts; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildCompletedPosts.log
