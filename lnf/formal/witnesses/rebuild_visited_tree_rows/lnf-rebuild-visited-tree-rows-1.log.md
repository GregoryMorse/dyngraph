Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[478/478] Compile LNF.Reducible.SourceRebuildVisitedTreeRows
LNF/Reducible/SourceRebuildVisitedTreeRows.lean:108:37: error: Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)
  row = (childTuple, child✝, Value.none) ∨ row ∈ []

case child.inr.inr
before after : OwnedHeap
tree children intervals reverse graph stack visited cursor localIndex : Nat
node time finalTime : Int
receiver : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack node child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
cursorIndex : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
pending : SourceRebuildPendingStack before✝ stack rows
cursorOwned : before✝.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : before✝.heap cursor = some (Object.array [receiver, Value.integer cursorIndex])
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
domains : SourceRebuildPendingTreeRowDomain before✝.heap tree children rows
nodeDomain : SourceRebuildTreeRowDomain before✝.heap tree children node
history :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := nextHeap✝, owners := before✝.owners }
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
currentPending : SourceRebuildPendingStack { heap := nextHeap✝, owners := before✝.owners } stack rows
currentCursor :
  nextHeap✝ cursor =
    some (Object.array [receiver, Value.integer (if some child✝ = none then cursorIndex else cursorIndex + 1)])
attributes : String → Option Value
order : List String
attributeTyped : before✝.heap tree = some (Object.attributes attributes order)
frame : nextHeap✝ tree = before✝.heap tree
parentTuple childTuple : Nat
finalPending :
  SourceRebuildPendingStack after✝ stack
    (rows ++ [(parentTuple, node, Value.reference cursor), (childTuple, child✝, Value.none)])
row : RebuildPendingRow
h✝ : row = (childTuple, child✝, Value.none) ∨ row ∈ []
⊢ SourceRebuildTreeRowDomain after✝.heap tree children row.snd.fst
LNF/Reducible/SourceRebuildVisitedTreeRows.lean:107:45: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_append, List.mem_cons] at member

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildVisitedTreeRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildVisitedTreeRows.log
