Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[527/527] Compile LNF.Reducible.SourceUfSweepDisjointSetRows
LNF/Reducible/SourceUfSweepDisjointSetRows.lean:19:4: error: Expected type must not contain free variables
  (if "value" = "rank" then some (Value.integer 0)
      else
        if "value" = "parent" then some (Value.reference item)
        else if True then some (Value.integer key) else readAttribute allocated✝.heap (Value.reference item) "value") =
      some (Value.integer key) ∧
    (if "parent" = "rank" then some (Value.integer 0)
        else
          if True then some (Value.reference item)
          else
            if "parent" = "value" then some (Value.integer key)
            else readAttribute allocated✝.heap (Value.reference item) "parent") =
        some (Value.reference item) ∧
      (if True then some (Value.integer 0)
        else
          if "rank" = "parent" then some (Value.reference item)
          else
            if "rank" = "value" then some (Value.integer key)
            else readAttribute allocated✝.heap (Value.reference item) "rank") =
        some (Value.integer 0)

Hint: Use the `+revert` option to automatically clean up and revert free variables
LNF/Reducible/SourceUfSweepDisjointSetRows.lean:74:61: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [same, List.mem_cons, and_left_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfSweepDisjointSetRows.lean:74:71: warning: This simp argument is unused:
  and_left_comm

Hint: Omit it from the simp argument list.
  [apply] simp [same, List.mem_cons, and_assoc]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfSweepDisjointSetRows.lean:86:31: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self forest : Nat
keys : List Int
allocated✝ empty✝ assigned✝ : OwnedHeap
allocate :
  allocateOwned before self (StorageRole.privateStorage 71) (Object.attributes (fun x => none) []) = some allocated✝
dictionary :
  allocateOwned allocated✝ forest (StorageRole.privateStorage 72) (Object.dictionary (fun x => none) []) = some empty✝
assign : ownedTreeAttributeAssign empty✝ self "djs_forest" (Value.reference forest) = some assigned✝
items : SourceOfflineDsuInitItemsRun self keys assigned✝ after
emptyTyped : empty✝.heap forest = some (Object.dictionary (fun x => none) [])
assignedTyped : assigned✝.heap forest = some (Object.dictionary (fun x => none) [])
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepDisjointSetRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepDisjointSetRows.log
