Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[155/155] Compile LNF.Reducible.SourceDfsRestoreRowDomains
LNF/Reducible/SourceDfsRestoreRowDomains.lean:22:7: error: unexpected token 'exists'; expected '(', ':=', '_', '|' or identifier
LNF/Reducible/SourceDfsRestoreRowDomains.lean:22:7: error: Missing cases:
LNF/Reducible/SourceDfsRestoreRowDomains.lean:21:67: error: unsolved goals
heap : Heap
address : Nat
data : Int → Option (List Value)
order : List Int
view : SnapshotDictionaryLists heap address data order
key : Int
present : data key ≠ none
⊢ ∃ cell values,
    readSubscript heap (Value.reference address) (Value.integer key) = some (Value.reference cell) ∧
      heap cell = some (Object.array values) ∧ data key = some values

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsRestoreRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsRestoreRowDomains.log
