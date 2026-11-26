Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[586/586] Compile LNF.Reducible.SourceRebuildPendingEntryOrder
LNF/Reducible/SourceRebuildPendingEntryOrder.lean:50:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  List.Pairwise ?m.24 (?m.25 ++ ?m.26)
in the target expression
  SourceRebuildPendingEntryOrder heap intervals (prior ++ [(tuple, node, pre)])

heap : Heap
intervals : Nat
rows prior : List RebuildPendingRow
tuple : Nat
node : Int
pre : Value
split : rows = prior ++ [(tuple, node, pre)]
ordered : SourceRebuildPendingEntryOrder heap intervals rows
pairwise : SourceRebuildPendingEntryOrder heap intervals (prior ++ [(tuple, node, pre)])
⊢ SourceRebuildPendingEntryOrder heap intervals prior ∧
    (pre ≠ Value.none → SourceRebuildActiveEntryAfter heap intervals prior node)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingEntryOrder; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingEntryOrder.log
