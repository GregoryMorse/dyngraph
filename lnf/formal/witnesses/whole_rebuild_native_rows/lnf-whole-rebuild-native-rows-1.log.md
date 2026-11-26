Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[480/480] Compile LNF.Reducible.SourceWholeRebuildNativeRows
LNF/Reducible/SourceWholeRebuildNativeRows.lean:11:2: error: failed to generate projection `LNF.Reducible.DfsD3.SourceRebuildNativeNodeRows.child` for the 'Prop'-valued type `SourceRebuildNativeNodeRows`, field must be a proof, but it has type
  Nat
LNF/Reducible/SourceWholeRebuildNativeRows.lean:87:3: error: unknown tactic
LNF/Reducible/SourceWholeRebuildNativeRows.lean:79:69: error: unsolved goals
V : Type u
state : OwnedHeap
tree children intervals reverse graph : Nat
label : V → Int
storage : MaintainedBackendStorage state tree children intervals reverse graph
field : readAttribute state.heap (Value.reference tree) "succ" = some (Value.reference children)
injective : Function.Injective label
domains : ∀ (node : V), SourceRebuildTreeRowDomain state.heap tree children (label node)
rows :
  ∀ (node : V),
    ∃ cell values,
      readSubscript state.heap (Value.reference children) (Value.integer (label node)) = some (Value.reference cell) ∧
        state.owners cell = some (StorageRole.childList (label node)) ∧ state.heap cell = some (Object.array values)
⊢ ∃ layout,
    layout.label = label ∧
      layout.tree = tree ∧ layout.dictionary = children ∧ ∃ values, ChildMemory state.owners state.heap layout values

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceWholeRebuildNativeRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceWholeRebuildNativeRows.log
