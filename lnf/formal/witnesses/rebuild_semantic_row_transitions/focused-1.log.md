Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[456/456] Compile LNF.Reducible.SourceRebuildSemanticRowTransitions
LNF/Reducible/SourceRebuildSemanticRowTransitions.lean:73:6: error: Tactic `subst` failed: did not find equation for eliminating 'row'

case inr.inr
V : Type u
layout : GraphSourceLayout (Option V)
before after : OwnedHeap
tree children intervals reverse stack allsources cursor : Nat
parent child : Option V
index : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
pending : SourceRebuildPendingStack before stack rows
semantic : SourceRebuildSemanticPendingRows before layout allsources rows
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed :
  before.heap cursor = some (Object.array [sourceRebuildSemanticReceiver layout allsources parent, Value.integer index])
field : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
run :
  SourceRebuildDescendRun tree children stack (layout.label parent) (layout.label child) (Value.reference cursor) before
    after
parentTuple childTuple : Nat
afterPending :
  SourceRebuildPendingStack after stack
    (rows ++ [(parentTuple, layout.label parent, Value.reference cursor), (childTuple, layout.label child, Value.none)])
saved : SourceRebuildSemanticPendingRows after layout allsources rows
afterOwned : after.owners cursor = some (StorageRole.privateStorage 11)
afterTyped :
  after.heap cursor = some (Object.array [sourceRebuildSemanticReceiver layout allsources parent, Value.integer index])
row : RebuildPendingRow
equal : row = (childTuple, layout.label child, Value.none) ∨ row ∈ []
⊢ SourceRebuildSemanticPendingRow after layout allsources row
LNF/Reducible/SourceRebuildSemanticRowTransitions.lean:69:29: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons] at new

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticRowTransitions; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticRowTransitions.log
