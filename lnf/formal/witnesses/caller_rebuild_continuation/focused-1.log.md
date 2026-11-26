Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[429/429] Compile LNF.Reducible.SourceCallerRebuildContinuation
LNF/Reducible/SourceCallerRebuildContinuation.lean:55:48: error(lean.unknownIdentifier): Unknown identifier `graph`

Note: It is not possible to treat `graph` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceCallerRebuildContinuation.lean:57:34: error(lean.invalidField): Invalid field `tree`: The environment does not contain `LNF.Reducible.DfsD3.SourceRedSeqStateLayout.tree`, so it is not possible to project the field `tree` from an expression
  layout
of type `SourceRedSeqStateLayout`
LNF/Reducible/SourceCallerRebuildContinuation.lean:57:75: error(lean.unknownIdentifier): Unknown identifier `graph`

Note: It is not possible to treat `graph` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceCallerRebuildContinuation.lean:59:35: error(lean.invalidField): Invalid field `tree`: The environment does not contain `LNF.Reducible.DfsD3.SourceRedSeqStateLayout.tree`, so it is not possible to project the field `tree` from an expression
  layout
of type `SourceRedSeqStateLayout`
LNF/Reducible/SourceCallerRebuildContinuation.lean:59:76: error(lean.unknownIdentifier): Unknown identifier `graph`

Note: It is not possible to treat `graph` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRebuildContinuation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRebuildContinuation.log
