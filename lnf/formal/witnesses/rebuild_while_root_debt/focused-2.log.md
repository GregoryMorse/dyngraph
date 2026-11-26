Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[460/460] Compile LNF.Reducible.SourceRebuildWhileRootDebt
LNF/Reducible/SourceRebuildWhileRootDebt.lean:71:100: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse allsources stack visited : Nat
time finalTime : Int
before after : OwnedHeap
rootValues : List Value
virtualLabel : layout.label none = 0
real : ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
time✝ : Int
state✝ : OwnedHeap
guard : sourceArrayLength state✝.heap (Value.reference stack) = some (Value.integer 0)
previous : List Value
rows : List RebuildPendingRow
storage : MaintainedBackendStorage state✝ tree children intervals reverse layout.dictionary
reads : GraphInputReads state✝.heap layout none successors
rootOwned : state✝.owners allsources = some (StorageRole.privateStorage 8)
roots : state✝.heap allsources = some (Object.array rootValues)
visitedOwned : state✝.owners visited = some privateVisitedRole
visitedTyped : state✝.heap visited = some (Object.set previous)
pending : SourceRebuildPendingStack state✝ stack rows
semantic : SourceRebuildSemanticPendingRows state✝ layout allsources rows
coverage : SourceRebuildRootDebtCoverage state✝ layout successors rootValues allsources visited rows
field : readAttribute state✝.heap (Value.reference tree) "succ" = some (Value.reference children)
length : rows.length = 0
empty : rows = []
candidate : Int
member : Value.integer candidate ∈ rootValues
present : ¬Value.integer candidate ∈ previous
⊢ (match before.heap visited with
    | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
    | x => none) =
    some false
LNF/Reducible/SourceRebuildWhileRootDebt.lean:73:63: error: Application type mismatch: The argument
  absent
has type
  nativeIntSetContains before.heap (Value.reference visited) candidate = some false
but is expected to have type
  nativeIntSetContains state✝.heap (Value.reference visited) candidate = some false
in the application
  coverage candidate member absent
LNF/Reducible/SourceRebuildWhileRootDebt.lean:74:6: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [empty, List.not_mem_nil] at rowMember

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceRebuildWhileRootDebt.lean:121:106: error: Application type mismatch: The argument
  none
has type
  pre = Value.none
of sort `Prop` but is expected to have type
  Option Nat
of sort `Type` in the application
  SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none
LNF/Reducible/SourceRebuildWhileRootDebt.lean:171:44: error: Application type mismatch: The argument
  typed
has type
  popped address = some (Object.array [sourceRebuildSemanticReceiver layout allsources active, Value.integer index])
but is expected to have type
  before.heap address =
    some (Object.array [sourceRebuildSemanticReceiver ?m.1341 ?m.1345 ?m.1349, Value.integer ?m.1350])
in the application
  cursorDebt owned typed
LNF/Reducible/SourceRebuildWhileRootDebt.lean:72:35: warning: This simp argument is unused:
  visitedTyped

Hint: Omit it from the simp argument list.
  [apply] simp [nativeIntSetContains, present]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildWhileRootDebt.lean:72:48: warning: This simp argument is unused:
  present

Hint: Omit it from the simp argument list.
  [apply] simp [nativeIntSetContains, visitedTyped]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileRootDebt; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileRootDebt.log
