Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[605/605] Compile LNF.Reducible.SourceRebuildPendingParentChain
LNF/Reducible/SourceRebuildPendingParentChain.lean:40:12: error: unexpected token 'prefix'; expected '⟩'
LNF/Reducible/SourceRebuildPendingParentChain.lean:40:4: error: `obtain` requires either an expected type or a value.
usage: `obtain ⟨patt⟩? : type (:= val)?` or `obtain ⟨patt⟩? (: type)? := val`
LNF/Reducible/SourceRebuildPendingParentChain.lean:40:18: error: unexpected token ','; expected ':'
LNF/Reducible/SourceRebuildPendingParentChain.lean:41:26: error: unexpected token '⟩'; expected ':'
LNF/Reducible/SourceRebuildPendingParentChain.lean:64:2: error: Type mismatch: After simplification, term
  second
 has type
  SourceRebuildPendingParentChainFrom heap parents Value.none
    (rows ++ [(parentTuple, node, Value.reference cursor), (childTuple, child, Value.none)])
but is expected to have type
  SourceRebuildPendingParentChain heap parents
    (rows ++ [(parentTuple, node, Value.reference cursor), (childTuple, child, Value.none)])
LNF/Reducible/SourceRebuildPendingParentChain.lean:87:10: error: unexpected token 'prefix'; expected '⟩'
LNF/Reducible/SourceRebuildPendingParentChain.lean:86:4: error: Type mismatch: After simplification, term
  chain
 has type
  SourceRebuildPendingParentChain before.heap parents (prior ++ [(tuple, node, pre)])
but is expected to have type
  SourceRebuildPendingParentChainFrom before.heap parents Value.none (prior ++ [(tuple, node, pre)])
LNF/Reducible/SourceRebuildPendingParentChain.lean:87:16: error: unexpected token ','; expected ':'
LNF/Reducible/SourceRebuildPendingParentChain.lean:94:52: error: unexpected identifier; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingParentChain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingParentChain.log
