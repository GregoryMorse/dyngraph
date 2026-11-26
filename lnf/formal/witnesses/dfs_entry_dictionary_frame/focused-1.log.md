Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[347/347] Compile LNF.Reducible.SourceDfsEntryDictionaryFrame
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:43:65: error: don't know how to synthesize placeholder for argument `val`
context:
N : Type u
inst✝ : DecidableEq N
layout : SourceLoopLayout N
root target : N
successors : N → List N
before : HeapHybridState N
env next : Environment
tree : HybridTree N
top : PrivateFrameSlot N
rest : List (PrivateFrameSlot N)
mode : Bool
dictionary : Nat
role : StorageRole
entries : Int → Option Value
order : List Int
typed : before.storage.heap dictionary = some (Object.dictionary entries order)
owned : before.storage.owners dictionary = some role
different : role ≠ StorageRole.reverseDictionary
memory : SourceLoopMemory layout root target successors before env tree (top :: rest)
frameRead : env "f" = some (Value.reference top.address)
nodeRead : env "u" = some (Value.integer (layout.children.label top.frame.node))
visited✝ timestamp✝ flagged✝ : Heap
visit : sourceVisitedStatement before.storage.heap env = some visited✝
time : sourceEntryTimestamp visited✝ env = some (timestamp✝, next)
flag : SourceModeStatementRun timestamp✝ next mode flagged✝
⊢ Heap
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:107:15: error(lean.unknownIdentifier): Unknown identifier `stringKeyWrite_dictionaryObjectFrame`
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:128:15: error(lean.unknownIdentifier): Unknown identifier `stringKeyWrite_dictionaryObjectFrame`
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:106:55: warning: This simp argument is unused:
  Option.bind_some

Hint: Omit it from the simp argument list.
  [apply] simp only [sourceChildrenStatement, nextFrame] at write

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:127:55: warning: This simp argument is unused:
  Option.bind_some

Hint: Omit it from the simp argument list.
  [apply] simp only [sourceChildrenStatement, nextFrame] at write

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsEntryDictionaryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsEntryDictionaryFrame.log
