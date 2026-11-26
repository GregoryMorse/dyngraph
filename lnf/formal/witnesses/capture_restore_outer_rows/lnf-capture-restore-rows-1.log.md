Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[182/183] Compile LNF.Reducible.SourceDfsSnapshotRelocatedRows
LNF/Reducible/SourceDfsSnapshotRelocatedRows.lean:72:3: error: unknown tactic
LNF/Reducible/SourceDfsSnapshotRelocatedRows.lean:58:54: error: unsolved goals
N : Type u
layout : SourceLoopLayout N
root source target : N
successors : N → List N
before after : OwnedHeap
env : Environment
tree : HybridTree N
clock : HybridClock N
data : DfsSnapshotPayload
memory : SourceOuterMemory layout root source target successors before env tree clock
old : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data
current :
  DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data
treeFrame : after.heap layout.children.tree = before.heap layout.children.tree
children :
  ∀ (node : N),
    ∃ cell,
      readSubscript after.heap (Value.reference layout.children.dictionary)
            (Value.integer (layout.children.label node)) =
          some (Value.reference cell) ∧
        after.heap cell = some (Object.array (encodedChildren layout.children tree.children node))
intervals :
  ∀ (node : N),
    ∃ cell,
      readSubscript after.heap (Value.reference layout.intervals) (Value.integer (layout.children.label node)) =
          some (Value.reference cell) ∧
        after.heap cell = some (Object.array [Value.integer ↑(clock.pre node), Value.integer ↑(clock.post node)])
⊢ RestoredOuterRows layout tree clock after.heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsSnapshotRelocatedRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsSnapshotRelocatedRows.log
