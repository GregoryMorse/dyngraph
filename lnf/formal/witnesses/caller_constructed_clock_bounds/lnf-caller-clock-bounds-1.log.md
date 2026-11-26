Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[501/501] Compile LNF.Reducible.SourceCallerConstructedClockBounds
LNF/Reducible/SourceCallerConstructedClockBounds.lean:65:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  Int.ofNat finalTime.toNat
in the target expression
  SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals
    reverse ↑finalTime.toNat

case refine_1
V : Type u
origin initialized registered seeded sourced after : OwnedHeap
layout : SourceRedSeqStateLayout
treeLayout : TreeConstructorLayout
nodes : List V
edges : List (V × V)
label : Option V → Int
root : V
sources allsources stack visited intervals reverse : Nat
live : StorageLive origin
rootLabel : label (some root) = 1
virtualLabel : label none = 0
injective : Function.Injective label
covered : ∀ (node : V), node ∈ nodes ∨ node = root
init : SourceRedSeqStateRun layout 1 origin initialized
registration :
  SourceCallerInsertionRegisterLoop layout (List.map (fun node => label (some node)) nodes) initialized registered
seed : SourceCallerSeedEdges label layout edges registered seeded
sourceArgument :
  allocateOwned seeded sources (StorageRole.privateStorage 7) (Object.array [Value.integer 1]) = some sourced
run :
  SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced
    after
clockLayout : ClockLayout (Option V)
pre post : Option V → Nat
labelSame : clockLayout.label = label
intervalSame : clockLayout.intervals = intervals
reverseSame : clockLayout.reverse = reverse
storage : Nonempty (TimestampStorage after.owners after.heap (Value.reference intervals) (Value.reference reverse))
reads :
  ∀ (node : Option V),
    readSubscript after.heap (Value.reference intervals) (Value.integer (label node)) =
      some (Value.reference (clockLayout.cell node))
owners : ∀ (node : Option V), after.owners (clockLayout.cell node) = some (StorageRole.intervalList (label node))
arrays :
  ∀ (node : Option V),
    after.heap (clockLayout.cell node) =
      some (Object.array [Value.integer (Int.ofNat (pre node)), Value.integer (Int.ofNat (post node))])
sourcedLive : StorageLive sourced
sourcedRegistry : GraphCellRegistry sourced layout.successors
sourceTyped : sourced.heap sources = some (Object.array [Value.integer 1])
entries : Int → Option Value
keys : List Int
dictionaryTyped : sourced.heap layout.successors = some (Object.dictionary entries keys)
controls constructed looped : OwnedHeap
finalTime : Int
returnedTuple : Nat
setup : SourceRebuildSetupRun sources layout.successors allsources stack visited sourced controls
initial : SourceBackendSeedRun treeLayout 0 false false intervals reverse controls constructed
loop :
  SourceRebuildWhileRun treeLayout.tree treeLayout.successors intervals reverse layout.successors allsources stack
    visited none 1 constructed finalTime looped
returnTuple :
  allocateOwned looped returnedTuple (StorageRole.privateStorage 14)
      (Object.array [Value.reference treeLayout.tree, Value.reference intervals, Value.reference reverse]) =
    some after
positive : 1 ≤ finalTime
bounds : SourceIntervalPayloadBelowShape after.heap intervals finalTime
finalNonnegative : 0 ≤ finalTime
castTime : Int.ofNat finalTime.toNat = finalTime
⊢ SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals
    reverse ↑finalTime.toNat

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedClockBounds; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedClockBounds.log
