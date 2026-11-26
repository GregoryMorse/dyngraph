Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[536/536] Compile LNF.Reducible.SourceUfInitNormal
LNF/Reducible/SourceUfInitNormal.lean:56:3: error: unexpected token 'initialize'; expected '_' or identifier
LNF/Reducible/SourceUfInitNormal.lean:56:2: error: Missing alternative name: Expected `initialize`
LNF/Reducible/SourceUfInitNormal.lean:55:2: error: Alternative `initialize` has not been provided
LNF/Reducible/SourceUfInitNormal.lean:56:15: error(lean.unknownIdentifier): Unknown identifier `prefixRun`
LNF/Reducible/SourceUfInitNormal.lean:56:33: error: unexpected token '=>'; expected command
LNF/Reducible/SourceUfInitNormal.lean:75:3: error: unexpected token 'initialize'; expected '_' or identifier
LNF/Reducible/SourceUfInitNormal.lean:75:2: error: Missing alternative name: Expected `initialize`
LNF/Reducible/SourceUfInitNormal.lean:74:2: error: Alternative `initialize` has not been provided
LNF/Reducible/SourceUfInitNormal.lean:75:15: error(lean.unknownIdentifier): Unknown identifier `prefixRun`
LNF/Reducible/SourceUfInitNormal.lean:75:33: error: unexpected token '=>'; expected command

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfInitNormal; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfInitNormal.log
