Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[464/464] Compile LNF.Reducible.SourceRebuildVisitedIntervalDomain
LNF/Reducible/SourceRebuildVisitedIntervalDomain.lean:51:65: error: Tactic `rewrite` failed: motive is not type correct:
  fun _a => before.heap _a = some (Object.dictionary oldClock.intervalEntries oldClock.intervalOrder)
Error: Application type mismatch: The argument
  oldClock
has type
  TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse)
but is expected to have type
  TimestampStorage before.owners before.heap (Value.reference _a) (Value.reference reverse)
in the application
  oldClock.intervalEntries

Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.

Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and 'Decidable' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well).

before : OwnedHeap
tree children intervals reverse graph visited : Nat
node time : Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited
afterHeap : Heap
intervalled : OwnedHeap
cell : Nat
reverseWrite : dictionaryWrite intervalled.heap (Value.reference reverse) time (Value.integer node) = some afterHeap
oldClock : TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse)
same : intervals = oldClock.intervalAddress
typed : before.heap intervals = some (Object.dictionary oldClock.intervalEntries oldClock.intervalOrder)
address✝ : Nat
values✝ next✝ : List Value
setTyped : before.heap address✝ = some (Object.set values✝)
visit :
  visitedInsert before.heap (Value.reference visited) (Value.integer node) =
    some (replaceObject before.heap address✝ (Object.set next✝))
interval :
  OwnedArrayStoreRun { heap := replaceObject before.heap address✝ (Object.set next✝), owners := before.owners }
    (Value.reference intervals) node cell (StorageRole.intervalList node) [Value.integer time, Value.none] intervalled
equal : intervals = address✝
⊢ False
LNF/Reducible/SourceRebuildVisitedIntervalDomain.lean:76:6: error: Type mismatch: After simplification, term
  member
 has type
  (match afterHeap visited with
    | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
    | x => none) =
    some true
but is expected to have type
  Value.integer candidate ∈ current
LNF/Reducible/SourceRebuildVisitedIntervalDomain.lean:87:22: error: invalid 'by' tactic, expected type has not been provided
LNF/Reducible/SourceRebuildVisitedIntervalDomain.lean:104:50: error: don't know how to synthesize placeholder
context:
before after : OwnedHeap
tree children intervals reverse graph allsources visited : Nat
order : Option Nat
node time : Int
pre prepared : Value
storage : MaintainedBackendStorage before tree children intervals reverse graph
domain : SourceRebuildVisitedIntervalDomain before.heap intervals visited
entered✝ : OwnedHeap
pending : pre = Value.none
clock : SourceRebuildEnterClockRun intervals reverse visited node time before entered✝
iterator : SourceRebuildPreRun graph allsources order node entered✝ prepared after
enteredDomain : SourceRebuildVisitedIntervalDomain entered✝.heap intervals visited
current : MaintainedBackendStorage entered✝ tree children intervals reverse graph
timestamp : TimestampStorage entered✝.owners entered✝.heap (Value.reference intervals) (Value.reference reverse)
same : intervals = timestamp.intervalAddress
typed : entered✝.heap intervals = some (Object.dictionary timestamp.intervalEntries timestamp.intervalOrder)
⊢ Option Object

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildVisitedIntervalDomain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildVisitedIntervalDomain.log
