Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[301/301] Compile LNF.Reducible.SourceUfAddNodeMemory
LNF/Reducible/SourceUfAddNodeMemory.lean:80:81: error: Application type mismatch: The argument
  h3
has type
  MaintainedBackendHistory tree children intervals reverse successors predState✝ dfsState✝
but is expected to have type
  MaintainedBackendHistory lp ?m.319 ?m.320 ?m.321 ?m.322 predState✝ ?m.317
in the application
  maintainedHistory_attributeFrame (Eq.trans lp2 (Eq.trans lp1 lpTyped)) h3

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfAddNodeMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfAddNodeMemory.log
