module

public import LNF.Reducible.SourceDfsDeletionLoop

public section

/-! Actual subTree visit/pop/add/extend and top-level deletion. No returned
    subtree/correct region/final forest certificate; finite source effects
    produce storage. Original selector correctness remains refuted/open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def deletionArrayExtend (heap : Heap) (address : Nat) (extra : List Value) : Option Heap :=
  match heap address with
  | some (.array values) => some (replaceObject heap address (.array (values ++ extra)))
  | _ => none

theorem deletionArrayExtend_mutation {heap after : Heap} {address : Nat} {extra : List Value}
    (run : deletionArrayExtend heap address extra = some after) : ArrayMutation heap after := by
  cases typed : heap address <;> simp [deletionArrayExtend, typed] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact .change typed

inductive SourceDeletionSubtreeLoopRun (tree visit vc : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done {state : OwnedHeap} (empty : deletionArrayLength state.heap visit = some 0) :
      SourceDeletionSubtreeLoopRun tree visit vc state state
  | step {before after : OwnedHeap} {popped added extended : Heap} {node : Int} {dictionary : Value} {array : Nat} {values : List Value}
      (pop : arrayPopLast before.heap (.reference visit) = some (.integer node, popped))
      (add : SourceNativeGraphSetRun .add popped (.reference vc) node added)
      (field : readAttribute added (.reference tree) "succ" = some dictionary)
      (lookup : readSubscript added dictionary (.integer node) = some (.reference array))
      (typed : added array = some (.array values))
      (extend : deletionArrayExtend added visit values = some extended)
      (tail : SourceDeletionSubtreeLoopRun tree visit vc ⟨extended, before.owners⟩ after) :
      SourceDeletionSubtreeLoopRun tree visit vc before after

theorem sourceDeletionSubtreeLoop_history {before after : OwnedHeap} {tree children intervals reverse graph visit vc : Nat}
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | step pop add field lookup typed extend tail ih =>
    exact .array (rebuildArrayPop_mutation pop) (maintainedBackendHistory_trans (sourceNativeGraphSetRun_history add)
      (.array (deletionArrayExtend_mutation extend) ih))

inductive SourceDeletionSubtreeRun (tree : Nat) (target : Int) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | call {visited started after : OwnedHeap} {visit vc : Nat}
      (allocateVisit : allocateOwned before visit (.privateStorage 23) (.array [.integer target]) = some visited)
      (allocateVc : allocateOwned visited vc (.privateStorage 24) (.set []) = some started)
      (loop : SourceDeletionSubtreeLoopRun tree visit vc started after) :
      SourceDeletionSubtreeRun tree target before vc after

theorem sourceDeletionSubtree_history {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat} {target : Int}
    (run : SourceDeletionSubtreeRun tree target before vc after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | call allocateVisit allocateVc loop => exact .allocate allocateVisit (.allocate allocateVc (sourceDeletionSubtreeLoop_history loop))

inductive SourceDeletionOuterWhileRun (tree children intervals reverse graph pred ci vc visited : Nat) (source target : Int) :
    Int → Option Int → Option Int → OwnedHeap → OwnedHeap → Prop where
  | done {before : OwnedHeap} {time : Int} {trigger root : Option Int}
      (empty : deletionSetLength before.heap vc = some 0) :
      SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before before
  | step {before middle after : OwnedHeap} {time nextTime root : Int} {trigger nextTrigger nextRoot : Option Int} {length : Nat}
      (lengthRead : deletionSetLength before.heap vc = some length) (positive : 0 < length)
      (hybrid : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target root time trigger (some root)
        before nextTime nextTrigger nextRoot middle)
      (tail : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target nextTime nextTrigger nextRoot middle after) :
      SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger (some root) before after

theorem sourceDeletionOuterWhile_effect {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  induction run with
  | done => exact deletionEffect_done _ _ _ _ _ _
  | step lengthRead positive hybrid tail ih =>
    have first := sourceDeletionHybrid_effect storage hybrid
    exact deletionEffect_trans first (ih (deletionEffect_storage storage first))

inductive SourceDeletionWholeRun (tree children intervals reverse graph pred : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | returned {visited : OwnedHeap} {visitedAddress : Nat} {dictionary : Value} {parent : Int}
      (allocateVisited : allocateOwned before visitedAddress privateVisitedRole (.set []) = some visited)
      (parentField : readAttribute visited.heap (.reference tree) "pred" = some dictionary)
      (parentRead : readSubscript visited.heap dictionary (.integer target) = some (.integer parent))
      (nonTree : parent ≠ source) : SourceDeletionWholeRun tree children intervals reverse graph pred source target before visited
  | active {visited subtree windowed selected after : OwnedHeap} {removed : Heap}
      {visitedAddress vc ci : Nat} {dictionary : Value} {root low time firstTrigger firstRoot : Int}
      (allocateVisited : allocateOwned before visitedAddress privateVisitedRole (.set []) = some visited)
      (parentField : readAttribute visited.heap (.reference tree) "pred" = some dictionary)
      (parentRead : readSubscript visited.heap dictionary (.integer target) = some (.integer source))
      (remove : SourceDefaultTreeRemoveEdgeRun visited.heap tree source target root removed)
      (subtreeRun : SourceDeletionSubtreeRun tree target ⟨removed, visited.owners⟩ vc subtree)
      (lowRead : deletionSlotInt subtree.heap intervals target 0 = some low)
      (allocateWindow : allocateOwned subtree ci privateWindowRole (.array [.integer low, .none]) = some windowed)
      (timeRead : readSubscript windowed.heap (.reference ci) (.integer 0) = some (.integer time))
      (selector : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target none none windowed firstTrigger firstRoot selected)
      (loop : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visitedAddress source target
        time (some firstTrigger) (some firstRoot) selected after) :
      SourceDeletionWholeRun tree children intervals reverse graph pred source target before after

theorem sourceDeletionWhole_effect {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | returned allocateVisited parentField parentRead nonTree =>
    exact deletionEffect_primitives storage (.allocate allocateVisited (.done _))
  | active allocateVisited parentField parentRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have first := maintainedStorage_allocate storage allocateVisited
    have removes := sourceTreeRemoveEdge_history first remove
    have subtrees := sourceDeletionSubtree_history (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) subtreeRun
    have starts := maintainedBackendHistory_trans removes (maintainedBackendHistory_trans subtrees (.allocate allocateWindow (.done _)))
    have initialHistory := MaintainedBackendHistory.allocate allocateVisited starts
    have selects := sourceLocateNextTrigger_maintainedHistory (maintainedHistory_projection storage initialHistory) selector
    have start := deletionEffect_primitives storage (maintainedBackendHistory_trans initialHistory selects)
    exact deletionEffect_trans start (sourceDeletionOuterWhile_effect (deletionEffect_storage storage start) loop)

theorem sourceDeletionWhole_nonTree_existingFrame {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat}
    {source target parent : Int} {dictionary : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some dictionary)
    (parentRead : readSubscript before.heap dictionary (.integer target) = some (.integer parent))
    (nonTree : parent ≠ source) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | returned allocateVisited actualField actualRead different =>
    exact allocateOwned_existingObjects allocateVisited
  | active allocateVisited actualField actualRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have frame := allocateOwned_existingObjects allocateVisited
    obtain ⟨treeObject, treeTyped⟩ := storage.core.live tree .treeAttributes storage.core.fields.owned
    have field := (existingObjects_attribute frame treeTyped "pred").trans parentField
    have same := Option.some.inj (actualField.symm.trans field)
    rw [same] at actualRead
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
    obtain ⟨object, typed⟩ := storage.core.live address .parentDictionary owned
    rw [reference] at parentRead actualRead
    have read := (existingObjects_subscript frame typed (.integer target)).trans parentRead
    have equal := Value.integer.inj (Option.some.inj (actualRead.symm.trans read))
    exact False.elim (nonTree equal.symm)

end LNF.Reducible.DfsD3
