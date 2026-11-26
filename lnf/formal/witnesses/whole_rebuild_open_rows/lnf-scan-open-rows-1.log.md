Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[582/582] Compile LNF.Reducible.SourceRebuildScanOpenRows
LNF/Reducible/SourceRebuildScanOpenRows.lean:36:6: error: Type mismatch: After simplification, term
  cursorOwned
 has type
  before✝.owners cursor = some (StorageRole.privateStorage 11)
but is expected to have type
  before.owners cursor = some (StorageRole.privateStorage 11)
LNF/Reducible/SourceRebuildScanOpenRows.lean:40:53: error: Application type mismatch: The argument
  owned
has type
  none = none →
    ∀ (address : Nat),
      Value.reference cursor = Value.reference address → before.owners address = some (StorageRole.privateStorage 11)
but is expected to have type
  none = none →
    ∀ (address : Nat),
      Value.reference cursor = Value.reference address → before✝.owners address = some (StorageRole.privateStorage 11)
in the application
  sourceRebuildNext_unfinishedPost_iff storage owned
LNF/Reducible/SourceRebuildScanOpenRows.lean:68:8: error: Tactic `subst` failed: did not find equation for eliminating 'row'

case child.inr.inr
before✝ after✝ : OwnedHeap
tree children intervals reverse graph stack visited cursor localIndex : Nat
node time finalTime : Int
receiver : Value
rows : List RebuildPendingRow
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) rows
index : Nat
before after : OwnedHeap
nextHeap : Heap
child : Int
next : SourceRebuildNextRun none (Value.reference cursor) index before.heap (some child) nextHeap
guard : nativeIntSetContains nextHeap (Value.reference visited) child = some false
descend :
  SourceRebuildDescendRun tree children stack node child (Value.reference cursor)
    { heap := nextHeap, owners := before.owners } after
cursorIndex : Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
pending : SourceRebuildPendingStack before stack rows
cursorOwned : before.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : before.heap cursor = some (Object.array [receiver, Value.integer cursorIndex])
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
openRows : SourceRebuildPendingOpenRows before.heap intervals rows
activeOpen : SourceRebuildUnfinishedPost before.heap intervals node
history :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := nextHeap, owners := before.owners }
current : MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse graph
currentPending : SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows
currentCursor :
  nextHeap cursor =
    some (Object.array [receiver, Value.integer (if some child = none then cursorIndex else cursorIndex + 1)])
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nextHeap tree = before.heap tree
currentField : readAttribute nextHeap (Value.reference tree) "succ" = some (Value.reference children)
owned :
  none = none →
    ∀ (address : Nat),
      Value.reference cursor = Value.reference address → before.owners address = some (StorageRole.privateStorage 11)
parentTuple childTuple : Nat
finalPending :
  SourceRebuildPendingStack after stack
    (rows ++ [(parentTuple, node, Value.reference cursor), (childTuple, child, Value.none)])
row : RebuildPendingRow
member : row ∈ rows ++ [(parentTuple, node, Value.reference cursor), (childTuple, child, Value.none)]
ready : row.snd.snd ≠ Value.none
equal : row = (childTuple, child, Value.none) ∨ row ∈ []
⊢ SourceRebuildUnfinishedPost after.heap intervals row.snd.fst
LNF/Reducible/SourceRebuildScanOpenRows.lean:78:6: error: Type mismatch: After simplification, term
  cursorOwned
 has type
  before✝.owners cursor = some (StorageRole.privateStorage 11)
but is expected to have type
  before.owners cursor = some (StorageRole.privateStorage 11)
LNF/Reducible/SourceRebuildScanOpenRows.lean:85:53: error: Application type mismatch: The argument
  owned
has type
  none = none →
    ∀ (address : Nat),
      Value.reference cursor = Value.reference address → before.owners address = some (StorageRole.privateStorage 11)
but is expected to have type
  none = none →
    ∀ (address : Nat),
      Value.reference cursor = Value.reference address → before✝.owners address = some (StorageRole.privateStorage 11)
in the application
  sourceRebuildNext_unfinishedPost_iff storage owned
LNF/Reducible/SourceRebuildScanOpenRows.lean:63:31: warning: This simp argument is unused:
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
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanOpenRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanOpenRows.log
