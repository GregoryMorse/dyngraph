Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[191/193] Compile LNF.Reducible.SourceCallerRollbackGraphMemory
LNF/Reducible/SourceCallerRollbackGraphMemory.lean:96:25: warning: `dif_neg` has been deprecated: Use `dite_eq_right` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceCallerRollbackGraphMemory.lean:103:87: warning: `dif_neg` has been deprecated: Use `dite_eq_right` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
[192/193] Compile LNF.Reducible.SourceDfsRestoredOuterGraph
[193/193] Compile LNF.Reducible.SourceCallerDeletionRollbackCurrentJungle
LNF/Reducible/SourceCallerDeletionRollbackCurrentJungle.lean:45:55: error: Type mismatch: After simplification, term
  memory.graph.sets node real
 has type
  @Eq (Option Object) (before.heap ((loopGraphLayout layout).cell node))
    (some (Object.set (List.map (fun node => Value.integer ((loopGraphLayout layout).label node)) (successors node))))
but is expected to have type
  @Eq (Option Object) (before.heap ((loopGraphLayout layout).cell node))
    (some (Object.set (List.map (fun x => Value.integer (layout.children.label x)) (successors node))))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionRollbackCurrentJungle; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionRollbackCurrentJungle.log
