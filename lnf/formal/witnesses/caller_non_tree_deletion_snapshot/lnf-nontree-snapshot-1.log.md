Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[431/431] Compile LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
LNF/Reducible/SourceCallerNonTreeDeletionSnapshot.lean:31:66: error: Application type mismatch: The argument
  trees
has type
  OwnedTreeFrame before after
but is expected to have type
  StoredRegionFrame before ?m.146 (Eq StorageRole.childDictionary)
in the application
  snapshotDictionaryLists_region reads.childrenData childOwner rfl (childRegistry_arrayRegistry storage.children)
    (fun x => ?m.171) trees
LNF/Reducible/SourceCallerNonTreeDeletionSnapshot.lean:31:61: error: Type mismatch
  rfl
has type
  ?m.170 = ?m.170
but is expected to have type
  StorageRole.childDictionary = StorageRole.childList x✝

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerNonTreeDeletionSnapshot; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerNonTreeDeletionSnapshot.log
