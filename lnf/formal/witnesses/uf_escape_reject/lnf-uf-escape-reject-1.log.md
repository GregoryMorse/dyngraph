Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[359/359] Compile LNF.Reducible.SourceUfEscapeReject
LNF/Reducible/SourceUfEscapeReject.lean:96:62: error: Application type mismatch: The argument
  reads.dfs.childrenData
has type
  SnapshotDictionaryLists before.heap targets.children data.dfs.children data.dfs.childOrder
but is expected to have type
  SnapshotDictionaryLists before.heap targets.children ?m.630 data.childOrder
in the application
  originalRow_array reads.children reads.dfs.childrenData
LNF/Reducible/SourceUfEscapeReject.lean:99:63: error: Application type mismatch: The argument
  reads.dfs.intervalData
has type
  SnapshotDictionaryLists before.heap targets.intervals data.dfs.intervals data.dfs.intervalOrder
but is expected to have type
  SnapshotDictionaryLists before.heap targets.intervals ?m.659 data.intervalOrder
in the application
  originalRow_array reads.intervals reads.dfs.intervalData
LNF/Reducible/SourceUfEscapeReject.lean:104:83: error: Application type mismatch: The argument
  link.left
has type
  sourceOfflineDsuParent restored.heap item = sourceOfflineDsuParent before.heap item
but is expected to have type
  readAttribute restored.heap (Value.reference item) "parent" = ?m.694
in the application
  Eq.trans (field item "parent" ?m.690) link.left
LNF/Reducible/SourceUfEscapeReject.lean:105:79: error: Application type mismatch: The argument
  link.right
has type
  sourceOfflineDsuRank restored.heap item = sourceOfflineDsuRank before.heap item
but is expected to have type
  readAttribute restored.heap (Value.reference item) "rank" = ?m.707
in the application
  Eq.trans (field item "rank" ?m.703) link.right

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfEscapeReject; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfEscapeReject.log
