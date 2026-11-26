Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[393/393] Compile LNF.Reducible.SourceCallerGraphReferenceFrame
LNF/Reducible/SourceCallerGraphReferenceFrame.lean:173:31: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [same]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceCallerGraphReferenceFrame.lean:174:11: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [intervalSame]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceCallerGraphReferenceFrame.lean:222:3: error: unknown tactic
LNF/Reducible/SourceCallerGraphReferenceFrame.lean:219:144: error: unsolved goals
V : Type u
before after : OwnedHeap
layout : SourceRedSeqStateLayout
parent : Nat
calls : SourceRedSeqInsertionCallsHistory layout before after
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
memory : SourceJointCallerMemory before layout
childField :
  readAttribute before.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentField : readAttribute before.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parent)
parentTyped : ∃ entries order, before.heap parent = some (Object.dictionary entries order)
address : graph.dictionary = layout.successors
graphReads : GraphInputReads before.heap graph none successors
virtualLabel : graph.label none = 0
coverage :
  ∀ (key : Int),
    (readSubscript before.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
      (readSubscript before.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔
          key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
        (readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔
          readSubscript before.heap (Value.reference layout.predecessors) (Value.integer key) ≠ none)
legal : SourceFixedVertexInsertionCallsDomain layout calls
rows :
  ∀ (node : Option V),
    ∃ child interval,
      readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer (graph.label node)) =
          some (Value.reference child) ∧
        readSubscript after.heap (Value.reference layout.intervals) (Value.integer (graph.label node)) =
            some (Value.reference interval) ∧
          after.owners child = some (StorageRole.childList (graph.label node)) ∧
            after.owners interval = some (StorageRole.intervalList (graph.label node))
⊢ ∃ childCell intervalCell,
    readAttribute after.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors) ∧
      readAttribute after.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parent) ∧
        (∃ entries order, after.heap parent = some (Object.dictionary entries order)) ∧
          (∀ (node : Option V),
              readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer (graph.label node)) =
                some (Value.reference (childCell node))) ∧
            ∀ (node : Option V),
              readSubscript after.heap (Value.reference layout.intervals) (Value.integer (graph.label node)) =
                some (Value.reference (intervalCell node))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerGraphReferenceFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerGraphReferenceFrame.log
