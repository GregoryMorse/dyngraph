module

public import LNF.Reducible.SourceRebuildFirstRootDescent

public section

/-! Actual tuple allocation/append continuations. These operation lemmas take
    only BEFORE contents; they do not certify the final DFS state. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildTuplePush_contents {before after : OwnedHeap}
    {stack : Nat} {node : Int} {pre : Value} {values : List Value}
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    ∃ tuple, tuple ≠ stack ∧ after.owners tuple = some (.privateStorage 12) ∧
      after.heap tuple = some (.array [.integer node,pre]) ∧
      after.heap stack = some (.array (values ++ [.reference tuple])) := by
  cases run with
  | @push allocated afterHeap tuple allocate append =>
    have separate : tuple ≠ stack := by
      intro same
      have fresh := allocateOwned_fresh allocate
      rw [same,typed] at fresh
      cases fresh
    have stackRead := (allocateOwned_existingObjects allocate stack (.array values) typed).trans typed
    have newRead := allocateOwned_new_role allocate
    simp only [arrayAppend,stackRead,Option.some.injEq] at append
    subst afterHeap
    exact ⟨tuple,separate,newRead.1,
      (replaceObject_other allocated.heap stack tuple _ separate).trans newRead.2,
      replaceObject_at _ _ _⟩

theorem sourceRebuildTuplePush_arrayFrame {before after : OwnedHeap}
    {stack address : Nat} {node : Int} {pre : Value} {values : List Value}
    (typed : before.heap address = some (.array values)) (separate : address ≠ stack)
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.heap address = some (.array values) := by
  cases run with
  | @push allocated afterHeap tuple allocate append =>
    have preserved := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    cases stackRead : allocated.heap stack <;> simp [arrayAppend,stackRead] at append
    rename_i object
    cases object <;> simp at append
    cases append
    exact (replaceObject_other _ _ _ _ separate).trans preserved

theorem sourceRebuildTuplePush_dictionaryFrame {before after : OwnedHeap}
    {stack address : Nat} {node : Int} {pre : Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.heap address = some (.dictionary entries order) := by
  cases run with
  | push allocate append =>
    have preserved := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append)
      address entries order preserved).trans preserved

theorem sourceRebuildParentChildPush_contents {before middle after : OwnedHeap}
    {stack : Nat} {parent child : Int} {pre : Value}
    (empty : before.heap stack = some (.array []))
    (parentPush : SourceRebuildTuplePushRun stack parent pre before middle)
    (childPush : SourceRebuildTuplePushRun stack child .none middle after) :
    ∃ parentTuple childTuple,
      parentTuple ≠ stack ∧ childTuple ≠ stack ∧
      after.heap parentTuple = some (.array [.integer parent,pre]) ∧
      after.heap childTuple = some (.array [.integer child,.none]) ∧
      after.heap stack = some (.array [.reference parentTuple,.reference childTuple]) := by
  obtain ⟨parentTuple,parentSeparate,parentOwner,parentRead,stackRead⟩ :=
    sourceRebuildTuplePush_contents empty parentPush
  obtain ⟨childTuple,childSeparate,childOwner,childRead,finalStack⟩ :=
    sourceRebuildTuplePush_contents stackRead childPush
  have parentFinal := sourceRebuildTuplePush_arrayFrame parentRead parentSeparate childPush
  exact ⟨parentTuple,childTuple,parentSeparate,childSeparate,parentFinal,childRead,
    by simpa using finalStack⟩

end LNF.Reducible.DfsD3
