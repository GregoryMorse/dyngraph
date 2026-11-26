Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[273/273] Compile LNF.Reducible.SourceDfsRegistrationSnapshotStep
LNF/Reducible/SourceDfsRegistrationSnapshotStep.lean:33:32: error(lean.invalidField): Invalid field `concat`: The environment does not contain `List.Pairwise.concat`, so it is not possible to project the field `concat` from an expression
  unique
of type
  List.Pairwise (fun x1 x2 => x1 ≠ x2) order
LNF/Reducible/SourceDfsRegistrationSnapshotStep.lean:71:76: error: unsolved goals
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node root low ending : Int
rootValues : List Value
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer root)
disabled : data.level = none
childSound : ∀ (key : Int), key ∈ data.childOrder → data.children key ≠ none
intervalSound : ∀ (key : Int), key ∈ data.intervalOrder → data.intervals key ≠ none
childAbsent : data.children node = none
parentAbsent : data.parents node = none
intervalAbsent : data.intervals node = none
childRoot : data.children root = some rootValues
intervalRoot : data.intervals root = some [Value.integer low, Value.integer ending]
reverseEnd : data.reverse ending = some (Value.integer root)
reverseNext : data.reverse (ending + 1) = none
reverseLast : data.reverse (ending + 2) = none
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
parents : Nat
parentRead : readAttribute before.heap (Value.reference tree) "pred" = some (Value.reference parents)
parentTyped : before.heap parents = some (Object.dictionary data.parents data.parentOrder)
roots : Nat
rootsRead : readAttribute before.heap (Value.reference tree) "root_succ" = some (Value.reference roots)
rootsTyped : before.heap roots = some (Object.array data.roots)
treeData :
  SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (snapshotListDataSet data.children node []) root (rootValues ++ [Value.integer node]))
      (data.childOrder ++ [node]) ∧
    after.heap parents =
        some
          (Object.dictionary (fun current => if current = node then some (Value.integer root) else data.parents current)
            (data.parentOrder ++ [node])) ∧
      after.heap roots = some (Object.array (data.roots ++ [Value.integer node])) ∧ after.heap tree = before.heap tree
clockData :
  SnapshotDictionaryLists after.heap intervals
      (snapshotListDataSet (snapshotListDataSet data.intervals node [Value.integer ending, Value.integer (ending + 1)])
        root [Value.integer low, Value.integer (ending + 2)])
      (data.intervalOrder ++ [node]) ∧
    after.heap reverse =
      some
        (Object.dictionary
          (fun key =>
            if key = ending + 2 then some (Value.integer root)
            else
              if key = ending + 1 then some (Value.integer node)
              else if key = ending then some (Value.integer node) else data.reverse key)
          (data.reverseOrder ++ [ending + 1] ++ [ending + 2]))
⊢ ¬data.children ?m.182 = none
LNF/Reducible/SourceDfsRegistrationSnapshotStep.lean:63:77: error: unsolved goals
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node root low ending : Int
rootValues : List Value
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer root)
disabled : data.level = none
childSound : ∀ (key : Int), key ∈ data.childOrder → data.children key ≠ none
intervalSound : ∀ (key : Int), key ∈ data.intervalOrder → data.intervals key ≠ none
childAbsent : data.children node = none
parentAbsent : data.parents node = none
intervalAbsent : data.intervals node = none
childRoot : data.children root = some rootValues
intervalRoot : data.intervals root = some [Value.integer low, Value.integer ending]
reverseEnd : data.reverse ending = some (Value.integer root)
reverseNext : data.reverse (ending + 1) = none
reverseLast : data.reverse (ending + 2) = none
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
parents : Nat
parentRead : readAttribute before.heap (Value.reference tree) "pred" = some (Value.reference parents)
parentTyped : before.heap parents = some (Object.dictionary data.parents data.parentOrder)
roots : Nat
rootsRead : readAttribute before.heap (Value.reference tree) "root_succ" = some (Value.reference roots)
rootsTyped : before.heap roots = some (Object.array data.roots)
treeData :
  SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (snapshotListDataSet data.children node []) root (rootValues ++ [Value.integer node]))
      (data.childOrder ++ [node]) ∧
    after.heap parents =
        some
          (Object.dictionary (fun current => if current = node then some (Value.integer root) else data.parents current)
            (data.parentOrder ++ [node])) ∧
      after.heap roots = some (Object.array (data.roots ++ [Value.integer node])) ∧ after.heap tree = before.heap tree
clockData :
  SnapshotDictionaryLists after.heap intervals
      (snapshotListDataSet (snapshotListDataSet data.intervals node [Value.integer ending, Value.integer (ending + 1)])
        root [Value.integer low, Value.integer (ending + 2)])
      (data.intervalOrder ++ [node]) ∧
    after.heap reverse =
      some
        (Object.dictionary
          (fun key =>
            if key = ending + 2 then some (Value.integer root)
            else
              if key = ending + 1 then some (Value.integer node)
              else if key = ending then some (Value.integer node) else data.reverse key)
          (data.reverseOrder ++ [ending + 1] ++ [ending + 2]))
⊢ let updated := registeredDfsSnapshotPayload data node root low ending rootValues;
  DfsSnapshotReads after.heap tree children intervals reverse updated ∧
    (∀ (key : Int), key ∈ updated.childOrder → updated.children key ≠ none) ∧
      ∀ (key : Int), key ∈ updated.intervalOrder → updated.intervals key ≠ none
LNF/Reducible/SourceDfsRegistrationSnapshotStep.lean:71:85: warning: This simp argument is unused:
  childRoot

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsRegistrationSnapshotStep; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsRegistrationSnapshotStep.log
