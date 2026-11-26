Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[245/245] Compile LNF.Reducible.SourceCallerDeletionRollbackNextMemory
LNF/Reducible/SourceCallerDeletionRollbackNextMemory.lean:44:40: error(lean.invalidField): Invalid field `childField`: The environment does not contain `LNF.Reducible.DfsD3.ChildMemory.childField`, so it is not possible to project the field `childField` from an expression
  memory.hierarchy.hierarchy.children
of type
  ChildMemory before.owners before.heap layout.children (encodedChildren layout.children tree.children)
LNF/Reducible/SourceCallerDeletionRollbackNextMemory.lean:51:132: error: Application type mismatch: The argument
  bindings
has type
  SourceOuterBindings nextEnv layout (some nextSource) (some nextTarget)
but is expected to have type
  SourceOuterBindings nextEnv (relocatedOuterLayout layout childCell intervalCell) (some nextSource) (some nextTarget)
in the application
  { live := finalMemory.live, hierarchy := finalMemory.hierarchy, events := finalMemory.events,
    graph := finalMemory.graph, rootRead := finalMemory.rootRead, nilOnlyRoot := finalMemory.nilOnlyRoot,
    bindings := bindings }
LNF/Reducible/SourceCallerDeletionRollbackNextMemory.lean:54:132: error: Application type mismatch: The argument
  deletionBindings
has type
  SourceOuterBindings (bindEnvironment nextEnv "pred" (Value.reference pred)) layout (some nextSource) (some nextTarget)
but is expected to have type
  SourceOuterBindings (bindEnvironment nextEnv "pred" (Value.reference pred))
    (relocatedOuterLayout layout childCell intervalCell) (some nextSource) (some nextTarget)
in the application
  { live := finalMemory.live, hierarchy := finalMemory.hierarchy, events := finalMemory.events,
    graph := finalMemory.graph, rootRead := finalMemory.rootRead, nilOnlyRoot := finalMemory.nilOnlyRoot,
    bindings := deletionBindings }

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionRollbackNextMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionRollbackNextMemory.log
