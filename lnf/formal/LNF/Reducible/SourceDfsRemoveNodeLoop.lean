module

public import LNF.Reducible.SourceDfsAddNodeRun

public section

/-! Literal remove_node_dfs range body. The equality guard, repeated augmented
    LHS reads and current reverse RHS are explicit; produced slot values and
    reverse stores derive provenance, never a chosen correct shifted clock. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRemoveNodeClockStep (intervals reverse : Nat) (index : Int) (before : Heap) : Heap → Prop where
  | preorder {node augmentedNode stamp : Int} {cell augmentedCell value : Value} {slotted after : Heap}
      (nodeRead : readSubscript before (.reference reverse) (.integer index) = some (.integer node))
      (lookup : readSubscript before (.reference intervals) (.integer node) = some cell)
      (guard : readSubscript before cell (.integer 0) = some (.integer index))
      (augmentedNodeRead : readSubscript before (.reference reverse) (.integer index) = some (.integer augmentedNode))
      (augmentedLookup : readSubscript before (.reference intervals) (.integer augmentedNode) = some augmentedCell)
      (stampRead : readSubscript before augmentedCell (.integer 0) = some (.integer stamp))
      (slot : arraySet before augmentedCell 0 (.integer (stamp - 2)) = some slotted)
      (rhs : readSubscript slotted (.reference reverse) (.integer index) = some value)
      (write : dictionaryWrite slotted (.reference reverse) (index - 2) value = some after) :
      SourceRemoveNodeClockStep intervals reverse index before after
  | postorder {node augmentedNode preorder stamp : Int} {cell augmentedCell value : Value} {slotted after : Heap}
      (nodeRead : readSubscript before (.reference reverse) (.integer index) = some (.integer node))
      (lookup : readSubscript before (.reference intervals) (.integer node) = some cell)
      (guardRead : readSubscript before cell (.integer 0) = some (.integer preorder)) (guard : preorder ≠ index)
      (augmentedNodeRead : readSubscript before (.reference reverse) (.integer index) = some (.integer augmentedNode))
      (augmentedLookup : readSubscript before (.reference intervals) (.integer augmentedNode) = some augmentedCell)
      (stampRead : readSubscript before augmentedCell (.integer 1) = some (.integer stamp))
      (slot : arraySet before augmentedCell 1 (.integer (stamp - 2)) = some slotted)
      (rhs : readSubscript slotted (.reference reverse) (.integer index) = some value)
      (write : dictionaryWrite slotted (.reference reverse) (index - 2) value = some after) :
      SourceRemoveNodeClockStep intervals reverse index before after

theorem sourceRemoveNodeClockStep_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | preorder nodeRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have array := arraySet_mutation slot
    exact .array array (sourceReverseWrite_history (maintainedStorage_array storage array) write)
  | postorder nodeRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have array := arraySet_mutation slot
    exact .array array (sourceReverseWrite_history (maintainedStorage_array storage array) write)

inductive SourceRemoveNodeRangeLoop (intervals reverse : Nat) (limit : Int) : Int → Heap → Heap → Prop where
  | done {index : Int} (heap : Heap) (finished : limit ≤ index) : SourceRemoveNodeRangeLoop intervals reverse limit index heap heap
  | step {index : Int} {before middle after : Heap} (continues : index < limit)
      (head : SourceRemoveNodeClockStep intervals reverse index before middle)
      (tail : SourceRemoveNodeRangeLoop intervals reverse limit (index + 1) middle after) :
      SourceRemoveNodeRangeLoop intervals reverse limit index before after

theorem sourceRemoveNodeRangeLoop_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index limit : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeRangeLoop intervals reverse limit index before.heap after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  generalize actual : before.heap = heap at run
  induction run generalizing before with
  | done heap finished =>
    cases before with
    | mk beforeHeap owners => change beforeHeap = heap at actual; subst beforeHeap; exact .done _
  | @step index beforeHeap middle afterHeap continues head tail ih =>
    have headRun : SourceRemoveNodeClockStep intervals reverse index before.heap middle := by simpa [actual] using head
    have history := sourceRemoveNodeClockStep_history storage headRun
    exact maintainedBackendHistory_trans history (ih (maintainedHistory_projection storage history) rfl)

theorem sourceReverseDelete_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {key : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference reverse) key = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType run
  exact .otherDelete typed owned MaintainedAuxiliaryRole.reverse run (.done _)

end LNF.Reducible.DfsD3
