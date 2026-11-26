module

import LNF.Reducible.SourceCallerConstructedLaminar
public import LNF.Reducible.SourceRebuildParentVisited

public section

/-! Pending tuples follow native parent reads from the None sentinel. The
popped active row's parent is the last suspended row (or None for the seed).
Whole-history derivation of this invariant remains a separate obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceRebuildPendingParentFrom (parent : Value) (rows : List RebuildPendingRow) : Value :=
  rows.foldl (fun _ row => .integer row.2.1) parent

@[expose] def SourceRebuildPendingParentChainFrom (heap : Heap) (parents : Nat) (parent : Value) :
    List RebuildPendingRow → Prop
  | [] => True
  | row :: rest => readSubscript heap (.reference parents) (.integer row.2.1) = some parent ∧
      SourceRebuildPendingParentChainFrom heap parents (.integer row.2.1) rest

@[expose] def SourceRebuildPendingParentChain (heap : Heap) (parents : Nat) (rows : List RebuildPendingRow) : Prop :=
  SourceRebuildPendingParentChainFrom heap parents .none rows

theorem sourceRebuildPendingParentChainFrom_frame {heap after : Heap} {parents : Nat}
    {parent : Value} {rows : List RebuildPendingRow}
    (chain : SourceRebuildPendingParentChainFrom heap parents parent rows)
    (frame : after parents = heap parents) :
    SourceRebuildPendingParentChainFrom after parents parent rows := by
  induction rows generalizing parent with
  | nil => trivial
  | cons row rest ih =>
    exact ⟨by simpa only [readSubscript,frame] using chain.1,ih chain.2⟩

theorem sourceRebuildPendingParentChainFrom_pop {heap : Heap} {parents : Nat} {parent : Value}
    {prior : List RebuildPendingRow} {row : RebuildPendingRow}
    (chain : SourceRebuildPendingParentChainFrom heap parents parent (prior ++ [row])) :
    SourceRebuildPendingParentChainFrom heap parents parent prior ∧
      readSubscript heap (.reference parents) (.integer row.2.1) = some (sourceRebuildPendingParentFrom parent prior) := by
  induction prior generalizing parent with
  | nil => exact ⟨True.intro,chain.1⟩
  | cons head rest ih =>
    obtain ⟨priorChain,last⟩ := ih chain.2
    exact ⟨⟨chain.1,priorChain⟩,last⟩

theorem sourceRebuildPendingParentChainFrom_push {heap : Heap} {parents : Nat} {parent : Value}
    {rows : List RebuildPendingRow} {row : RebuildPendingRow}
    (chain : SourceRebuildPendingParentChainFrom heap parents parent rows)
    (read : readSubscript heap (.reference parents) (.integer row.2.1) = some (sourceRebuildPendingParentFrom parent rows)) :
    SourceRebuildPendingParentChainFrom heap parents parent (rows ++ [row]) := by
  induction rows generalizing parent with
  | nil => exact ⟨read,True.intro⟩
  | cons head rest ih => exact ⟨chain.1,ih chain.2 read⟩

theorem sourceRebuildPendingParentChain_pushFresh {heap : Heap} {parents parentTuple childTuple cursor : Nat}
    {rows : List RebuildPendingRow} {node child : Int}
    (chain : SourceRebuildPendingParentChain heap parents rows)
    (activeParent : readSubscript heap (.reference parents) (.integer node) = some (sourceRebuildPendingParentFrom .none rows))
    (childParent : readSubscript heap (.reference parents) (.integer child) = some (.integer node)) :
    SourceRebuildPendingParentChain heap parents
      (rows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) := by
  have first := sourceRebuildPendingParentChainFrom_push (row := (parentTuple,node,.reference cursor)) chain activeParent
  have nextParent : sourceRebuildPendingParentFrom .none (rows ++ [(parentTuple,node,.reference cursor)]) = .integer node := by
    simp [sourceRebuildPendingParentFrom,List.foldl_append]
  have second := sourceRebuildPendingParentChainFrom_push (row := (childTuple,child,.none)) first
    (by simpa only [nextParent] using childParent)
  simpa only [SourceRebuildPendingParentChain,List.append_assoc,List.singleton_append] using second

theorem sourceRebuildPendingParentChain_popPrepare {before after : OwnedHeap} {popped : Heap}
    {tree children intervals reverse graph parents stack allsources visited : Nat}
    {node time nextTime : Int} {value pre cursor : Value} {rows : List RebuildPendingRow}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (pending : SourceRebuildPendingStack before stack rows)
    (chain : SourceRebuildPendingParentChain before.heap parents rows)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,popped))
    (nodeRead : readSubscript popped value (.integer 0) = some (.integer node))
    (preRead : readSubscript popped value (.integer 1) = some pre)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      ⟨popped,before.owners⟩ cursor nextTime after) :
    ∃ prior tuple, rows = prior ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack after stack prior ∧ SourceRebuildPendingParentChain after.heap parents prior ∧
      readSubscript after.heap (.reference parents) (.integer node) = some (sourceRebuildPendingParentFrom .none prior) := by
  obtain ⟨prior,tuple,split,equal,poppedPending,_⟩ := sourceRebuildPendingStack_pop pending pop nodeRead preRead
  have fullChain : SourceRebuildPendingParentChainFrom before.heap parents .none (prior ++ [(tuple,node,pre)]) := by
    simpa only [SourceRebuildPendingParentChain,split] using chain
  obtain ⟨priorChain,activeParent⟩ := sourceRebuildPendingParentChainFrom_pop fullChain
  have poppedFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation pop) _ _ _ parentTyped
  have poppedStorage := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have preparedFrame := sourceRebuildPrepare_ownedTreeFrame poppedStorage visitedOwned prepare
  have frame : after.heap parents = before.heap parents := (preparedFrame parents .parentDictionary parentOwned rfl).1.trans poppedFrame
  exact ⟨prior,tuple,split,equal,sourceRebuildPendingStack_prepare poppedPending prepare,
    sourceRebuildPendingParentChainFrom_frame priorChain frame,by simpa only [readSubscript,frame] using activeParent⟩

end LNF.Reducible.DfsD3
