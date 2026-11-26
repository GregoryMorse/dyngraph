Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[277/277] Compile LNF.Reducible.SourceDfsRegistrationSnapshotHistory
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:54:5: error: unknown tactic
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:53:50: error: unsolved goals
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node : Int
vertices : List Int
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
invariant : DfsRegistrationSnapshotInvariant data vertices
nonzero : node ≠ 0
fresh : ¬node ∈ vertices
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer 0)
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
⊢ data.children node = none
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:52:69: error: unsolved goals
before after : OwnedHeap
tree children intervals reverse graph childCell intervalCell : Nat
node : Int
vertices : List Int
data : DfsSnapshotPayload
storage : MaintainedBackendStorage before tree children intervals reverse graph
reads : DfsSnapshotReads before.heap tree children intervals reverse data
invariant : DfsRegistrationSnapshotInvariant data vertices
nonzero : node ≠ 0
fresh : ¬node ∈ vertices
rootRead : readAttribute before.heap (Value.reference tree) "virtual_root" = some (Value.integer 0)
run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after
childAbsent : data.children node = none
⊢ ∃ updated,
    DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices)
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:97:5: error: unexpected token 'prefix'; expected '(', '_' or identifier
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:97:12: error: unexpected token ','; expected ':'
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:97:28: error: unexpected token '++'; expected ':'
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:101:18: error: unexpected token ','; expected ':'
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:102:17: error: unexpected token '++'; expected ':'
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:117:12: error: unexpected token 'prefix'; expected '⟩'
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:117:4: error: `obtain` requires either an expected type or a value.
usage: `obtain ⟨patt⟩? : type (:= val)?` or `obtain ⟨patt⟩? (: type)? := val`
LNF/Reducible/SourceDfsRegistrationSnapshotHistory.lean:117:18: error: unexpected token ','; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsRegistrationSnapshotHistory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsRegistrationSnapshotHistory.log
