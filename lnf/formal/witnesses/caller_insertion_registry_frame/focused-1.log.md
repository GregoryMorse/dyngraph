Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[380/380] Compile LNF.Reducible.SourceCallerInsertionRegistryFrame
LNF/Reducible/SourceCallerInsertionRegistryFrame.lean:88:15: error(lean.unknownIdentifier): Unknown identifier `sourceCallerInsertionRegisterLoop_existingKeys`
LNF/Reducible/SourceCallerInsertionRegistryFrame.lean:81:69: error: unsolved goals
before registered inserted : OwnedHeap
layout : SourceRedSeqStateLayout
source target : Int
memory : SourceJointCallerMemory before layout
sourcePresent : readSubscript before.heap (Value.reference layout.successors) (Value.integer source) ≠ none
targetPresent : readSubscript before.heap (Value.reference layout.successors) (Value.integer target) ≠ none
register : SourceCallerInsertionRegisterLoop layout [source, target] before registered
insert :
  SourceCallerEdgeRun NativeGraphSetMethod.add layout.successors layout.predecessors source target registered inserted
present :
  ∀ (node : Int),
    node ∈ [source, target] → readSubscript before.heap (Value.reference layout.successors) (Value.integer node) ≠ none
⊢ inserted.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    inserted.heap layout.intervals = before.heap layout.intervals

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerInsertionRegistryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerInsertionRegistryFrame.log
