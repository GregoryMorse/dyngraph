Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[462/462] Compile LNF.Reducible.SourceCallerRebuildRealCoverage
LNF/Reducible/SourceCallerRebuildRealCoverage.lean:59:4: error: unsolved goals
case neg
V : Type u
origin initialized registered seeded sourced after : OwnedHeap
stateLayout : SourceRedSeqStateLayout
treeLayout : TreeConstructorLayout
nodes : List V
edges : List (V × V)
root : V
label : Option V → Int
sources allsources stack visited intervals reverse : Nat
live : StorageLive origin
rootLabel : label (some root) = 1
virtualLabel : label none = 0
injective : Function.Injective label
covered : ∀ (node : V), node ∈ nodes ∨ node = root
init : SourceRedSeqStateRun stateLayout 1 origin initialized
registration :
  SourceCallerInsertionRegisterLoop stateLayout (List.map (fun node => label (some node)) nodes) initialized registered
seed : SourceCallerSeedEdges label stateLayout edges registered seeded
sourceArgument :
  allocateOwned seeded sources (StorageRole.privateStorage 7) (Object.array [Value.integer 1]) = some sourced
run :
  SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none
    sourced after
labelCovered : ∀ (node : V), label (some node) ∈ List.map (fun node => label (some node)) nodes ∨ label (some node) = 1
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
labelSame : graph.label = label
address : graph.dictionary = stateLayout.successors
reads : GraphInputReads sourced.heap graph none successors
members : ∀ (a b : V), some b ∈ successors (some a) ↔ (a, b) ∈ edges
sourcedLive : StorageLive sourced
sourcedRegistry : GraphCellRegistry sourced stateLayout.successors
sourceTyped : sourced.heap sources = some (Object.array [Value.integer 1])
inputEntries : Int → Option Value
inputKeys : List Int
inputDictionary : sourced.heap stateLayout.successors = some (Object.dictionary inputEntries inputKeys)
entries : Int → Option Value
keys : List Int
seedDictionary : seeded.heap stateLayout.successors = some (Object.dictionary entries keys)
keyOrder : ∀ (key : Int), key ∈ keys ↔ entries key ≠ none
keyCoverage : ∀ (key : Int), key ∈ keys ↔ ∃ node, (node ∈ nodes ∨ node = root) ∧ label (some node) = key
dictionaryTyped : sourced.heap stateLayout.successors = some (Object.dictionary entries keys)
graphRegistry : GraphCellRegistry sourced graph.dictionary
graphDictionary : sourced.heap graph.dictionary = some (Object.dictionary entries keys)
actual :
  SourceWholeRebuildRun treeLayout sources graph.dictionary allsources stack visited intervals reverse none sourced
    after
real :
  ∀ (value : Value),
    value ∈
        [Value.integer 1] ++
          List.map Value.integer (List.filter (fun key => !decide (Value.integer key ∈ [Value.integer 1])) keys) →
      ∃ node, value = Value.integer (graph.label (some node))
visitation :
  ∀ (candidate : Int),
    Value.integer candidate ∈
        [Value.integer 1] ++
          List.map Value.integer (List.filter (fun key => !decide (Value.integer key ∈ [Value.integer 1])) keys) →
      nativeIntSetContains after.heap (Value.reference visited) candidate = some true
node : V
keyMember : label (some node) ∈ keys
original : ¬Value.integer (label (some node)) ∈ [Value.integer 1]
⊢ ¬label (some node) = 1
LNF/Reducible/SourceCallerRebuildRealCoverage.lean:60:38: warning: This simp argument is unused:
  original

Hint: Omit it from the simp argument list.
  [apply] simp [List.mem_filter, keyMember]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRebuildRealCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRebuildRealCoverage.log
