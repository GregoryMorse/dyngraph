Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[231/231] Compile LNF.Reducible.SourceUfCapturedRowFreshness
LNF/Reducible/SourceUfCapturedRowFreshness.lean:36:52: error(lean.unknownIdentifier): Unknown identifier `middle.heap`
LNF/Reducible/SourceUfCapturedRowFreshness.lean:76:9: error: unexpected token 'prefix'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfCapturedRowFreshness.lean:76:9: error: Missing cases:
LNF/Reducible/SourceUfCapturedRowFreshness.lean:76:15: error: unexpected token ':='; expected ':'
LNF/Reducible/SourceUfCapturedRowFreshness.lean:78:118: error: unexpected token ')'; expected ':'
LNF/Reducible/SourceUfCapturedRowFreshness.lean:89:40: error: unexpected token '('; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfCapturedRowFreshness; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfCapturedRowFreshness.log
