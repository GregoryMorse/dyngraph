Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[522/522] Compile LNF.Reducible.SourceCallerConstructedParentReads
LNF/Reducible/SourceCallerConstructedParentReads.lean:95:29: error(lean.invalidField): Invalid field `parents`: The environment does not contain `LNF.Reducible.DfsD3.BackendStorageCore.parents`, so it is not possible to project the field `parents` from an expression
  storage.core
of type
  BackendStorageCore after treeLayout.tree treeLayout.successors intervals reverse
LNF/Reducible/SourceCallerConstructedParentReads.lean:82:49: error: unsolved goals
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
childLayout : ChildLayout V
childLabel : childLayout.label = fun node => label (some node)
childTree : childLayout.tree = treeLayout.tree
childDictionary : childLayout.dictionary = treeLayout.successors
children : V → List V
childMemory :
  ChildMemory after.owners after.heap childLayout fun node => encodeNodes (fun n => label (some n)) (children node)
fresh : ∀ (node : V), sourced.heap (childLayout.cell node) = none
parents : Nat
semanticParents : V → Option V
parentField : readAttribute after.heap (Value.reference treeLayout.tree) "pred" = some (Value.reference parents)
parentOwner : after.owners parents = some StorageRole.parentDictionary
parentTyped : ∃ entries order, after.heap parents = some (Object.dictionary entries order)
parentReads :
  ∀ (node : V),
    readSubscript after.heap (Value.reference parents) (Value.integer (label (some node))) =
      some (Value.integer (label (semanticParents node)))
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
current : List Value
view : SnapshotDictionaryLists after.heap treeLayout.successors childData childOrder
parentDictionary : after.heap treeLayout.parents = some (Object.dictionary parentData parentOrder)
visitedTyped : after.heap visited = some (Object.set current)
sameKeys : SnapshotSameChildParentKeys childData parentData
frontier : SourceRebuildConstructedKeys childData 0 current none
consistent : SnapshotChildParentConsistency childData parentData
unique : SnapshotUniqueChildLists childData
rows :
  ∀ (node : V),
    ∃ cell values parent,
      readSubscript after.heap (Value.reference treeLayout.successors) (Value.integer (label (some node))) =
          some (Value.reference cell) ∧
        after.heap cell = some (Object.array values) ∧
          readSubscript after.heap (Value.reference treeLayout.parents) (Value.integer (label (some node))) =
            some parent
sourcedLive : StorageLive sourced
sourcedRegistry : GraphCellRegistry sourced layout.successors
left✝ : sourced.heap sources = some (Object.array [Value.integer 1])
w✝¹ : Int → Option Value
w✝ : List Int
h✝ : sourced.heap layout.successors = some (Object.dictionary w✝¹ w✝)
storage : MaintainedBackendStorage after treeLayout.tree treeLayout.successors intervals reverse layout.successors
⊢ ∃ childLayout parents children semanticParents,
    (childLayout.label = fun node => label (some node)) ∧
      childLayout.tree = treeLayout.tree ∧
        childLayout.dictionary = treeLayout.successors ∧
          (ChildMemory after.owners after.heap childLayout fun node =>
              encodeNodes (fun n => label (some n)) (children node)) ∧
            readAttribute after.heap (Value.reference treeLayout.tree) "pred" = some (Value.reference parents) ∧
              after.owners parents = some StorageRole.parentDictionary ∧
                (∀ (node : V),
                    readSubscript after.heap (Value.reference parents) (Value.integer (label (some node))) =
                      some (Value.integer (label (semanticParents node)))) ∧
                  (∀ (source target : V), target ∈ children source → semanticParents target = some source) ∧
                    ∀ (source : V), (children source).Nodup

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedParentReads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedParentReads.log
