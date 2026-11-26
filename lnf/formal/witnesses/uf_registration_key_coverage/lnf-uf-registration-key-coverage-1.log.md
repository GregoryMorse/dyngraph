Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[306/306] Compile LNF.Reducible.SourceUfRegistrationKeyCoverage
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:2: error: unsolved goals
case pos
before after : OwnedHeap
self successors predecessors tree children intervals reverse parents types lp forest : Nat
node : Int
parentRole typeRole : StorageRole
lpEntries : String → Option Value
lpOrder : List String
storage : MaintainedBackendStorage before tree children intervals reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners parents = some parentRole
typeOwned : before.owners types = some typeRole
different : successors ≠ predecessors
parentGraph : graphDictionaryRole ≠ parentRole
typeGraph : graphDictionaryRole ≠ typeRole
parentChild : StorageRole.childDictionary ≠ parentRole
parentInterval : StorageRole.intervalDictionary ≠ parentRole
typeChild : StorageRole.childDictionary ≠ typeRole
typeInterval : StorageRole.intervalDictionary ≠ typeRole
lpTyped : before.heap lp = some (Object.attributes lpEntries lpOrder)
forestRead : sourceOfflineDsuForest before.heap lp = some forest
forestOwned : before.owners forest = some (StorageRole.privateStorage 72)
coverage :
  ∀ (key : Int),
    (readSubscript before.heap (Value.reference successors) (Value.integer key) ≠ none ↔
        readSubscript before.heap (Value.reference children) (Value.integer key) ≠ none) ∧
      (readSubscript before.heap (Value.reference successors) (Value.integer key) ≠ none ↔
          readSubscript before.heap (Value.reference intervals) (Value.integer key) ≠ none) ∧
        (readSubscript before.heap (Value.reference successors) (Value.integer key) ≠ none ↔
          readSubscript before.heap (Value.reference predecessors) (Value.integer key) ≠ none)
run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after
succCell predCell : Nat
graphKeys :
  ∀ (key : Int),
    (readSubscript after.heap (Value.reference successors) (Value.integer key) =
        if key = node then some (Value.reference succCell)
        else readSubscript before.heap (Value.reference successors) (Value.integer key)) ∧
      readSubscript after.heap (Value.reference predecessors) (Value.integer key) =
        if key = node then some (Value.reference predCell)
        else readSubscript before.heap (Value.reference predecessors) (Value.integer key)
childCell intervalCell : Nat
dfsKeys :
  ∀ (key : Int),
    (readSubscript after.heap (Value.reference children) (Value.integer key) =
        if key = node then some (Value.reference childCell)
        else readSubscript before.heap (Value.reference children) (Value.integer key)) ∧
      readSubscript after.heap (Value.reference intervals) (Value.integer key) =
        if key = node then some (Value.reference intervalCell)
        else readSubscript before.heap (Value.reference intervals) (Value.integer key)
key : Int
graph :
  (readSubscript after.heap (Value.reference successors) (Value.integer key) =
      if key = node then some (Value.reference succCell)
      else readSubscript before.heap (Value.reference successors) (Value.integer key)) ∧
    readSubscript after.heap (Value.reference predecessors) (Value.integer key) =
      if key = node then some (Value.reference predCell)
      else readSubscript before.heap (Value.reference predecessors) (Value.integer key)
dfs :
  (readSubscript after.heap (Value.reference children) (Value.integer key) =
      if key = node then some (Value.reference childCell)
      else readSubscript before.heap (Value.reference children) (Value.integer key)) ∧
    readSubscript after.heap (Value.reference intervals) (Value.integer key) =
      if key = node then some (Value.reference intervalCell)
      else readSubscript before.heap (Value.reference intervals) (Value.integer key)
same : key = node
⊢ (¬readSubscript after.heap (Value.reference successors) (Value.integer node) = none ↔
      ¬readSubscript after.heap (Value.reference children) (Value.integer node) = none) ∧
    (¬readSubscript after.heap (Value.reference successors) (Value.integer node) = none ↔
        ¬readSubscript after.heap (Value.reference intervals) (Value.integer node) = none) ∧
      (¬readSubscript after.heap (Value.reference successors) (Value.integer node) = none ↔
        ¬readSubscript after.heap (Value.reference predecessors) (Value.integer node) = none)
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:15: warning: This simp argument is unused:
  graph.1

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.2, dfs.1, dfs.2, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, iff_self, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:24: warning: This simp argument is unused:
  graph.2

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, dfs.1, dfs.2, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, iff_self, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:33: warning: This simp argument is unused:
  dfs.1

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.2, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, iff_self,
    and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:40: warning: This simp argument is unused:
  dfs.2

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, iff_self,
    and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:48:53: warning: This simp argument is unused:
  ite_true

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, dfs.2, same, ne_eq, reduceCtorEq, not_false_eq_true, iff_self, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:49:6: warning: This simp argument is unused:
  reduceCtorEq

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, dfs.2, same, ite_true, ne_eq, not_false_eq_true, iff_self, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:49:20: warning: This simp argument is unused:
  not_false_eq_true

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, dfs.2, same, ite_true, ne_eq, reduceCtorEq, iff_self, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:49:39: warning: This simp argument is unused:
  iff_self

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, dfs.2, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRegistrationKeyCoverage.lean:49:49: warning: This simp argument is unused:
  and_self

Hint: Omit it from the simp argument list.
  [apply] simp only [graph.1, graph.2, dfs.1, dfs.2, same, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, iff_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRegistrationKeyCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRegistrationKeyCoverage.log
