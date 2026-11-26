Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[423/423] Compile LNF.Reducible.SourceRedSeqRejectedCallsMemory
LNF/Reducible/SourceRedSeqRejectedCallsMemory.lean:109:8: error: Application type mismatch: The argument
  currentMemory
has type
  SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some source) (some target) current middle
    currentEnv tree clock
but is expected to have type
  SourceOuterMemory layout none (some ?m.433) (some ?m.434) ?m.436 middle ?m.437 tree clock
in the application
  ih currentCaller currentDomain treeAddress childrenAddress intervalAddress reverseAddress graphAddress currentMemory
LNF/Reducible/SourceRedSeqRejectedCallsMemory.lean:106:11: error: Tactic `rcases` failed: `x✝ : ?m.441` is not an inductive datatype

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqRejectedCallsMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqRejectedCallsMemory.log
