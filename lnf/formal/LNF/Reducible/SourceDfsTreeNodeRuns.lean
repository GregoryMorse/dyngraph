module

public import LNF.Reducible.SourceDfsTransactionFrame

public section

/-! Literal normal Tree node methods in the actual default-flag domain. Reads,
    tuple RHS allocation/root evaluation, LHS stores, short-circuit leaf guard,
    append/remove and optional/check guards retain source order. All after heaps
    are produced by primitive operations, never by desired state certificates.
    Enabled depth/check callbacks remain the exact domain review boundary. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dictionaryWrite_beforeType {heap after : Heap} {address : Nat} {key : Int} {value : Value}
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    ∃ entries order, heap address = some (.dictionary entries order) := by
  cases typed : heap address <;> simp [dictionaryWrite, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i entries order
  exact ⟨entries, order, rfl⟩

theorem dictionaryDelete_beforeType {heap after : Heap} {address : Nat} {key : Int}
    (run : dictionaryDelete heap (.reference address) key = some after) :
    ∃ entries order, heap address = some (.dictionary entries order) := by
  cases typed : heap address <;> simp [dictionaryDelete, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i entries order
  exact ⟨entries, order, rfl⟩

@[expose] def sourceTreeRemoveNodeGuard (heap : Heap) (tree : Nat) (node : Int) : Option Bool := do
  let successors ← readAttribute heap (.reference tree) "succ"
  let children ← readSubscript heap successors (.integer node)
  let size ← sourceArrayLength heap children
  if size ≠ .integer 0 then return false
  let parents ← readAttribute heap (.reference tree) "pred"
  let parent ← readSubscript heap parents (.integer node)
  let root ← readAttribute heap (.reference tree) "virtual_root"
  if parent ≠ root then return false
  let roots ← readAttribute heap (.reference tree) "root_succ"
  let member ← arrayContains heap roots (.integer node)
  return !member

inductive SourceDefaultTreeAddNodeRun (tree children : Nat) (node : Int) (cell : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | add {allocated : OwnedHeap} {childHeap parentHeap afterHeap : Heap}
      {root appendRoot rootChildren : Value} {parents : Nat}
      (allocate : allocateOwned before cell (.childList node) (.array []) = some allocated)
      (rhsRoot : readAttribute allocated.heap (.reference tree) "virtual_root" = some root)
      (childField : readAttribute allocated.heap (.reference tree) "succ" = some (.reference children))
      (childAssign : dictionaryWrite allocated.heap (.reference children) node (.reference cell) = some childHeap)
      (parentField : readAttribute childHeap (.reference tree) "pred" = some (.reference parents))
      (parentAssign : dictionaryWrite childHeap (.reference parents) node root = some parentHeap)
      (depthFalse : readAttribute parentHeap (.reference tree) "use_depth" = some (.boolean false))
      (successors : readAttribute parentHeap (.reference tree) "succ" = some (.reference children))
      (rootAgain : readAttribute parentHeap (.reference tree) "virtual_root" = some appendRoot)
      (rootList : readSubscript parentHeap (.reference children) appendRoot = some rootChildren)
      (append : arrayAppend parentHeap rootChildren (.integer node) = some afterHeap)
      (checkFalse : readAttribute afterHeap (.reference tree) "check_validity" = some (.boolean false)) :
      SourceDefaultTreeAddNodeRun tree children node cell before ⟨afterHeap, allocated.owners⟩

inductive SourceDefaultTreeRemoveNodeRun (tree children : Nat) (node : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | remove {childHeap parentHeap afterHeap : Heap} {parents : Nat} {root rootChildren : Value}
      (guard : sourceTreeRemoveNodeGuard before.heap tree node = some true)
      (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
      (childDelete : dictionaryDelete before.heap (.reference children) node = some childHeap)
      (parentField : readAttribute childHeap (.reference tree) "pred" = some (.reference parents))
      (parentDelete : dictionaryDelete childHeap (.reference parents) node = some parentHeap)
      (successors : readAttribute parentHeap (.reference tree) "succ" = some (.reference children))
      (rootRead : readAttribute parentHeap (.reference tree) "virtual_root" = some root)
      (rootList : readSubscript parentHeap (.reference children) root = some rootChildren)
      (erase : arrayRemove parentHeap rootChildren (.integer node) = some afterHeap)
      (depthFalse : readAttribute afterHeap (.reference tree) "use_depth" = some (.boolean false))
      (checkFalse : readAttribute afterHeap (.reference tree) "check_validity" = some (.boolean false)) :
      SourceDefaultTreeRemoveNodeRun tree children node before ⟨afterHeap, before.owners⟩

theorem sourceTreeRemoveNode_guardFalse_noNormalRun {before after : OwnedHeap} {tree children : Nat} {node : Int}
    (falseGuard : sourceTreeRemoveNodeGuard before.heap tree node = some false) :
    ¬ SourceDefaultTreeRemoveNodeRun tree children node before after := by
  intro run
  cases run with
  | remove guard childField childDelete parentField parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    rw [falseGuard] at guard
    cases guard

theorem sourceTreeRemoveNode_guard_shortCircuit {heap : Heap} {tree : Nat} {node : Int}
    {successors children : Value} {size : Value}
    (field : readAttribute heap (.reference tree) "succ" = some successors)
    (list : readSubscript heap successors (.integer node) = some children)
    (length : sourceArrayLength heap children = some size) (notEmpty : size ≠ .integer 0) :
    sourceTreeRemoveNodeGuard heap tree node = some false := by
  simp [sourceTreeRemoveNodeGuard, field, list, length, notEmpty]

theorem sourceTreeRemoveNode_guard_nonRootParent {heap : Heap} {tree : Nat} {node : Int}
    {successors children parents parent root : Value}
    (field : readAttribute heap (.reference tree) "succ" = some successors)
    (list : readSubscript heap successors (.integer node) = some children)
    (length : sourceArrayLength heap children = some (.integer 0))
    (parentField : readAttribute heap (.reference tree) "pred" = some parents)
    (parentRead : readSubscript heap parents (.integer node) = some parent)
    (rootRead : readAttribute heap (.reference tree) "virtual_root" = some root) (different : parent ≠ root) :
    sourceTreeRemoveNodeGuard heap tree node = some false := by
  simp [sourceTreeRemoveNodeGuard, field, list, length, parentField, parentRead, rootRead, different]

theorem sourceTreeRemoveNode_guard_rootMember {heap : Heap} {tree : Nat} {node : Int}
    {successors children parents root roots : Value} {member : Bool}
    (field : readAttribute heap (.reference tree) "succ" = some successors)
    (list : readSubscript heap successors (.integer node) = some children)
    (length : sourceArrayLength heap children = some (.integer 0))
    (parentField : readAttribute heap (.reference tree) "pred" = some parents)
    (parentRead : readSubscript heap parents (.integer node) = some root)
    (rootRead : readAttribute heap (.reference tree) "virtual_root" = some root)
    (rootsRead : readAttribute heap (.reference tree) "root_succ" = some roots)
    (contains : arrayContains heap roots (.integer node) = some member) :
    sourceTreeRemoveNodeGuard heap tree node = some (!member) := by
  simp [sourceTreeRemoveNodeGuard, field, list, length, parentField, parentRead, rootRead, rootsRead, contains]

end LNF.Reducible.DfsD3
