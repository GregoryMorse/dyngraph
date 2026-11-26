Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[475/475] Compile LNF.Reducible.SourceCallerConstructedClockRows
LNF/Reducible/SourceCallerConstructedClockRows.lean:36:19: error(lean.unknownIdentifier): Unknown identifier `sourceWholeRebuild_nativeStorageFields`
LNF/Reducible/SourceCallerConstructedClockRows.lean:29:113: error: unsolved goals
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
sourcedLive : StorageLive sourced
sourcedRegistry : GraphCellRegistry sourced layout.successors
sourceTyped : sourced.heap sources = some (Object.array [Value.integer 1])
entries : Int → Option Value
keys : List Int
dictionaryTyped : sourced.heap layout.successors = some (Object.dictionary entries keys)
virtual :
  ∃ cell start post,
    readSubscript after.heap (Value.reference intervals) (Value.integer 0) = some (Value.reference cell) ∧
      after.owners cell = some (StorageRole.intervalList 0) ∧
        after.heap cell = some (Object.array [Value.integer start, Value.integer post])
real :
  ∀ (node : V),
    ∃ cell start post,
      readSubscript after.heap (Value.reference intervals) (Value.integer (label (some node))) =
          some (Value.reference cell) ∧
        after.owners cell = some (StorageRole.intervalList (label (some node))) ∧
          after.heap cell = some (Object.array [Value.integer start, Value.integer post])
⊢ ∃ clockLayout pre post,
    clockLayout.label = label ∧
      clockLayout.intervals = intervals ∧
        clockLayout.reverse = reverse ∧
          Nonempty (TimestampStorage after.owners after.heap (Value.reference intervals) (Value.reference reverse)) ∧
            (∀ (node : Option V),
                readSubscript after.heap (Value.reference intervals) (Value.integer (label node)) =
                  some (Value.reference (clockLayout.cell node))) ∧
              (∀ (node : Option V),
                  after.owners (clockLayout.cell node) = some (StorageRole.intervalList (label node))) ∧
                ∀ (node : Option V),
                  after.heap (clockLayout.cell node) =
                    some (Object.array [Value.integer (pre node), Value.integer (post node)])

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedClockRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedClockRows.log
