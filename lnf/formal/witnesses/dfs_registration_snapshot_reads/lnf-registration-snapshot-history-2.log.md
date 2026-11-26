Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[277/277] Compile LNF.Reducible.SourceDfsRegistrationSnapshotHistory
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:75:6: error: unsolved goals
case pos
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node : Int
vertices : List Int
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
invariant : DfsRegistrationSnapshotInvariant data vertices
nonzero : node ≠ 0
fresh : ¬node ∈ vertices
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer 0)
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
childAbsent : data.children node = none
parentAbsent : data.parents node = none
intervalAbsent : data.intervals node = none
rootValues : List Value
ending : Int
childRoot : data.children 0 = some rootValues
intervalRoot : data.intervals 0 = some [Value.integer 1, Value.integer ending]
reverseEnd : data.reverse ending = some (Value.integer 0)
reverseAbove : ∀ (key : Int), ending < key → data.reverse key = none
step :
  have updated := registeredDfsSnapshotPayload data node 0 1 ending rootValues;
  DfsSnapshotReads after.heap tree children intervals reverse updated ∧
    (∀ (key : Int), key ∈ updated.childOrder → updated.children key ≠ none) ∧
      ∀ (key : Int), key ∈ updated.intervalOrder → updated.intervals key ≠ none
key : Int
zero : ¬key = 0
same : key = node
⊢ ¬(if node = 0 then some (rootValues ++ [Value.integer node]) else some []) = none
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:85:6: error: unsolved goals
case pos
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node : Int
vertices : List Int
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
invariant : DfsRegistrationSnapshotInvariant data vertices
nonzero : node ≠ 0
fresh : ¬node ∈ vertices
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer 0)
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
childAbsent : data.children node = none
parentAbsent : data.parents node = none
intervalAbsent : data.intervals node = none
rootValues : List Value
ending : Int
childRoot : data.children 0 = some rootValues
intervalRoot : data.intervals 0 = some [Value.integer 1, Value.integer ending]
reverseEnd : data.reverse ending = some (Value.integer 0)
reverseAbove : ∀ (key : Int), ending < key → data.reverse key = none
step :
  have updated := registeredDfsSnapshotPayload data node 0 1 ending rootValues;
  DfsSnapshotReads after.heap tree children intervals reverse updated ∧
    (∀ (key : Int), key ∈ updated.childOrder → updated.children key ≠ none) ∧
      ∀ (key : Int), key ∈ updated.intervalOrder → updated.intervals key ≠ none
key : Int
zero : ¬key = 0
same : key = node
⊢ ¬(if node = 0 then some [Value.integer 1, Value.integer (ending + 2)]
      else some [Value.integer ending, Value.integer (ending + 1)]) =
      none
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:75:65: warning: This simp argument is unused:
  zero

Hint: Omit it from the simp argument list.
  [apply] simp [registeredDfsSnapshotPayload, snapshotListDataSet, same]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:85:65: warning: This simp argument is unused:
  zero

Hint: Omit it from the simp argument list.
  [apply] simp [registeredDfsSnapshotPayload, snapshotListDataSet, same]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsRegistrationSnapshotHistory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsRegistrationSnapshotHistory.log
