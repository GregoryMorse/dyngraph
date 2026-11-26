Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[379/379] Compile LNF.Reducible.SourceDfsSuffixDictionaryFrame
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:97:111: error: Application type mismatch: The argument
  reparent
has type
  SourceEncodedReparentRun layout root node✝ child✝ oldParent✝ selected✝ next reparented✝
but is expected to have type
  SourceEncodedReparentRun ?m.631 ?m.632 ?m.634 ?m.635 ?m.636 before.storage.heap ?m.640 ?m.639
in the application
  encodedReparent_dictionaryFrame ?m.651 owned notParent notLevel ?m.652 reparent
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:160:56: error(lean.invalidField): Invalid field `dictionaryTyped`: The environment does not contain `LNF.Reducible.DfsD3.ChildCellRegistry.dictionaryTyped`, so it is not possible to project the field `dictionaryTyped` from an expression
  storage.core.children
of type
  ChildCellRegistry initial (Value.reference layout.children.dictionary)
LNF/Reducible/SourceDfsSuffixDictionaryFrame.lean:160:9: error: Tactic `rcases` failed: `x✝ : ?m.43` is not an inductive datatype

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsSuffixDictionaryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsSuffixDictionaryFrame.log
