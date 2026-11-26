Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[329/329] Compile LNF.Reducible.SourceCallerFixedVertexEntry
LNF/Reducible/SourceCallerFixedVertexEntry.lean:102:40: error: Type mismatch: After simplification, term
  read
 has type
  successor = cell
but is expected to have type
  cell = successor
LNF/Reducible/SourceCallerFixedVertexEntry.lean:106:42: error: Type mismatch: After simplification, term
  read
 has type
  predecessor = cell
but is expected to have type
  cell = predecessor
LNF/Reducible/SourceCallerFixedVertexEntry.lean:113:5: error: unexpected token 'protected'; expected '_' or identifier
LNF/Reducible/SourceCallerFixedVertexEntry.lean:113:14: error: unexpected token ':'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerFixedVertexEntry.lean:121:49: error: unexpected identifier; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerFixedVertexEntry.lean:123:20: error: unexpected token '_'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerFixedVertexEntry.lean:132:5: error: unexpected token 'protected'; expected '_' or identifier
LNF/Reducible/SourceCallerFixedVertexEntry.lean:132:14: error: unexpected token ':'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerFixedVertexEntry.lean:140:49: error: unexpected identifier; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceCallerFixedVertexEntry.lean:142:20: error: unexpected token '_'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerFixedVertexEntry; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerFixedVertexEntry.log
