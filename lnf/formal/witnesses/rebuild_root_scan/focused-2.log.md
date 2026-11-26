Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[420/420] Compile LNF.Reducible.SourceRebuildRootScan
LNF/Reducible/SourceRebuildRootScan.lean:120:12: error: unexpected token 'scoped'; expected '⟩'
LNF/Reducible/SourceRebuildRootScan.lean:120:4: error: `obtain` requires either an expected type or a value.
usage: `obtain ⟨patt⟩? : type (:= val)?` or `obtain ⟨patt⟩? (: type)? := val`
LNF/Reducible/SourceRebuildRootScan.lean:120:18: error: unexpected token ','; expected 'binder_predicate', 'builtin_cbv_simproc', 'builtin_dsimproc', 'builtin_simproc', 'cbv_simproc', 'dsimproc', 'elab', 'elab_rules', 'grind_pattern', 'infix', 'infixl', 'infixr', 'instance', 'macro', 'macro_rules', 'notation', 'postfix', 'prefix', 'simproc', 'syntax' or 'unif_hint'
LNF/Reducible/SourceRebuildRootScan.lean:121:26: error: unexpected token '='; expected 'binder_predicate', 'builtin_cbv_simproc', 'builtin_dsimproc', 'builtin_simproc', 'cbv_simproc', 'dsimproc', 'elab', 'elab_rules', 'grind_pattern', 'infix', 'infixl', 'infixr', 'instance', 'macro', 'macro_rules', 'notation', 'postfix', 'prefix', 'simproc', 'syntax' or 'unif_hint'
LNF/Reducible/SourceRebuildRootScan.lean:122:16: error: unexpected identifier; expected 'binder_predicate', 'builtin_cbv_simproc', 'builtin_dsimproc', 'builtin_simproc', 'cbv_simproc', 'dsimproc', 'elab', 'elab_rules', 'grind_pattern', 'infix', 'infixl', 'infixr', 'instance', 'macro', 'macro_rules', 'notation', 'postfix', 'prefix', 'simproc', 'syntax' or 'unif_hint'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildRootScan; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildRootScan.log
