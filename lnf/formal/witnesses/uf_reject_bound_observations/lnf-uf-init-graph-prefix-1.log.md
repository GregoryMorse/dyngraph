Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[428/428] Compile LNF.Reducible.SourceUfInitGraphPrefix
LNF/Reducible/SourceUfInitGraphPrefix.lean:33:5: error: unexpected token 'initialize'; expected identifier
LNF/Reducible/SourceUfInitGraphPrefix.lean:33:2: error: Missing alternative name: Expected `initialize`
LNF/Reducible/SourceUfInitGraphPrefix.lean:32:2: error: Alternative `initialize` has not been provided
LNF/Reducible/SourceUfInitGraphPrefix.lean:33:16: error(lean.unknownIdentifier): Unknown identifier `rooted`
LNF/Reducible/SourceUfInitGraphPrefix.lean:33:242: error: unexpected token '=>'; expected command

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfInitGraphPrefix; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfInitGraphPrefix.log
