Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[454/455] Compile LNF.Reducible.SourceCallerRetainedNonTreeFields
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:106:50: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:107:48: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:107:64: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:108:58: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:109:86: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceCallerRetainedNonTreeFields.lean:112:78: error(lean.unknownIdentifier): Unknown identifier `node`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRetainedNonTreeFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRetainedNonTreeFields.log
