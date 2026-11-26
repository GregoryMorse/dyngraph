module

public import LNF.Reducible.SourceDfsCallerClassifier

public section

/-! Actual caller subTree BEFORE deletion is readonly on every old object;
    its visit/subtree allocations are fresh. Conditional moved/snapshot
    identities derive the literal classifier gate and actual capture. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem callerArrayPop_addressFrame {heap after : Heap} {visit address : Nat} {value : Value}
    (different : address ≠ visit) (run : arrayPopLast heap (.reference visit) = some (value, after)) : after address = heap address := by
  cases typed : heap visit <;> simp [arrayPopLast, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact replaceObject_other _ _ _ _ different

theorem callerArrayExtend_addressFrame {heap after : Heap} {visit address : Nat} {values : List Value}
    (different : address ≠ visit) (run : deletionArrayExtend heap visit values = some after) : after address = heap address := by
  cases typed : heap visit <;> simp [deletionArrayExtend, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  exact replaceObject_other _ _ _ _ different

theorem sourceCallerSubtreeLoop_addressFrame {before after : OwnedHeap} {tree visit vc address : Nat}
    (notVisit : address ≠ visit) (notVc : address ≠ vc)
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | step pop add field lookup typed extend tail ih =>
    have first := callerArrayPop_addressFrame notVisit pop
    have second := sourceNativeGraphSetRun_addressFrame notVc add
    have third := callerArrayExtend_addressFrame notVisit extend
    exact ih.trans (third.trans (second.trans first))

theorem sourceCallerSubtree_existingFrame {before after : OwnedHeap} {tree vc : Nat} {target : Int}
    (run : SourceDeletionSubtreeRun tree target before vc after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | @call visited started after visit vc allocateVisit allocateVc loop =>
    intro address object typed
    have notVisit : address ≠ visit := by
      intro same
      rw [same, allocateOwned_fresh allocateVisit] at typed
      cases typed
    have first := allocateOwned_existingObjects allocateVisit _ _ typed
    have notVc : address ≠ vc := by
      intro same
      have current := first.trans typed
      rw [same, allocateOwned_fresh allocateVc] at current
      cases current
    have second := allocateOwned_existingObjects allocateVc _ _ (first.trans typed)
    exact (sourceCallerSubtreeLoop_addressFrame notVisit notVc loop).trans (second.trans first)

inductive SourceCallerDeletionPrepareRun (tree children intervals reverse : Nat) (x y : Int) (before : OwnedHeap) :
    Value → Option Nat → Option DfsRestoreInputs → OwnedHeap → Prop where
  | skipped {kind : Value}
      (classify : sourceCallerClassifyEdge before.heap tree intervals x y = some kind)
      (notTree : kind ≠ .integer 1) : SourceCallerDeletionPrepareRun tree children intervals reverse x y before kind none none before
  | captured {moved captured : OwnedHeap} {vc tuple : Nat} {snapshot : DfsRestoreInputs}
      (classify : sourceCallerClassifyEdge before.heap tree intervals x y = some (.integer 1))
      (subtree : SourceDeletionSubtreeRun tree y before vc moved)
      (capture : SourceDfsSnapshotRun tree children intervals reverse moved snapshot tuple captured) :
      SourceCallerDeletionPrepareRun tree children intervals reverse x y before (.integer 1) (some vc) (some snapshot) captured

inductive SourceCallerMaybeRestoreRun (tree children intervals reverse : Nat) :
    Option DfsRestoreInputs → OwnedHeap → OwnedHeap → Prop where
  | skipped (state : OwnedHeap) : SourceCallerMaybeRestoreRun tree children intervals reverse none state state
  | restored {before after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
      SourceCallerMaybeRestoreRun tree children intervals reverse (some snapshot) before after

theorem sourceCallerDeletionPrepare_optionalGate {before after : OwnedHeap} {tree children intervals reverse : Nat} {x y : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (run : SourceCallerDeletionPrepareRun tree children intervals reverse x y before kind moved snapshot after) :
    (moved.isSome = true ↔ kind = .integer 1) ∧ (snapshot.isSome = true ↔ moved.isSome = true) := by
  cases run with
  | skipped classify notTree => simp [notTree]
  | captured => simp

theorem sourceCallerDeletionPrepare_parentGate {before after : OwnedHeap} {tree children intervals reverse : Nat} {x y : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (run : SourceCallerDeletionPrepareRun tree children intervals reverse x y before kind moved snapshot after) :
    snapshot.isSome = true ↔ sourceTreeParentRead before.heap (.reference tree) (.integer y) = some (.integer x) := by
  have gate := sourceCallerDeletionPrepare_optionalGate run
  cases run with
  | skipped classify notTree =>
    have nonTree : sourceTreeParentRead before.heap (.reference tree) (.integer y) ≠ some (.integer x) := by
      intro parent
      have classified := (sourceCallerClassifyEdge_tree_iff (intervals := intervals)).mpr parent
      exact notTree (Option.some.inj (classify.symm.trans classified))
    simp [nonTree]
  | captured classify subtree capture =>
    have parent := (sourceCallerClassifyEdge_tree_iff (intervals := intervals)).mp classify
    simp [parent]

end LNF.Reducible.DfsD3
