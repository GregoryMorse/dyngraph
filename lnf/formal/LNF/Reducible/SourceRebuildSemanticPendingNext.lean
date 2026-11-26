module

public import LNF.Reducible.SourceRebuildSemanticPendingPreparation

public section

/-! Actual native advancement partitions existing semantic pending debt,
    including saved cursors aliasing the active cursor. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem nativeNext_otherArray {before after : Heap} {cursor address localIndex : Nat}
    {receiver : Value} {index child : Int}
    (typed : before cursor = some (.array [receiver,.integer index]))
    (separate : address ≠ cursor)
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before (some child) after) :
    after address = before address := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result typed advance]
    exact replaceObject_other _ _ _ _ separate
  | sortedYield mode => cases mode

private theorem semanticIterableReads {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {heap : Heap} {allsources : Nat} {rootValues : List Value}
    (reads : GraphInputReads heap layout none successors)
    (roots : heap allsources = some (.array rootValues)) :
    ∀ node, sourceRebuildIterable heap (sourceRebuildSemanticReceiver layout allsources node) =
      some (sourceRebuildSemanticValues layout successors rootValues node) := by
  intro node
  cases node with
  | none => simp [sourceRebuildSemanticReceiver,sourceRebuildSemanticValues,sourceRebuildIterable,roots]
  | some node => simp [sourceRebuildSemanticReceiver,sourceRebuildSemanticValues,sourceRebuildIterable,reads.sets (some node) (by simp)]

theorem sourceRebuildSemanticPendingDebt_nativeNext {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before : OwnedHeap} {after : Heap}
    {cursor allsources visited localIndex : Nat} {receiver : Value} {index child : Int}
    {row : RebuildPendingRow}
    (reads : GraphInputReads before.heap layout none successors)
    (roots : before.heap allsources = some (.array rootValues))
    (typed : before.heap cursor = some (.array [receiver,.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap (some child) after) :
    ∀ candidate, SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt ⟨after,before.owners⟩ layout successors rootValues allsources visited row candidate ∨
      (row.2.2 = .reference cursor ∧ candidate = child ∧
        SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate) := by
  have contents := semanticIterableReads reads roots
  have visitedFrame : after visited = before.heap visited := by
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact arrayMutation_setObjectFrame (arraySet_mutation advance) visited previous visitedTyped
    | sortedYield mode => cases mode
  have advanced : after cursor = some (.array [receiver,.integer (index + 1)]) := by
    simpa using sourceRebuildNativeNext_cursorContents typed run
  intro candidate
  constructor
  · intro debt
    obtain ⟨node,label,none | ⟨address,rowIndex,equal,owned,rowTyped,suffix⟩⟩ := debt
    · exact Or.inl ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · by_cases same : address = cursor
      · subst address
        obtain ⟨newTyped,frame,split⟩ := sourceRebuildNativeNext_suffixDebt rowTyped (contents node) visitedTyped run
        rcases (split candidate).mp suffix with consumed | remaining
        · exact Or.inr ⟨equal,consumed.1,⟨node,label,Or.inr ⟨cursor,rowIndex,equal,owned,rowTyped,suffix⟩⟩⟩
        · exact Or.inl ⟨node,label,Or.inr ⟨cursor,rowIndex + 1,equal,owned,newTyped,remaining⟩⟩
      · exact Or.inl ⟨node,label,Or.inr ⟨address,rowIndex,equal,owned,
          (nativeNext_otherArray typed same run).trans rowTyped,
          by simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using suffix⟩⟩
  · rintro (⟨node,label,none | ⟨address,rowIndex,equal,owned,rowTyped,suffix⟩⟩ | ⟨_,_,debt⟩)
    · exact ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · by_cases same : address = cursor
      · subst address
        have receiverEqual : receiver = sourceRebuildSemanticReceiver layout allsources node := by
          have same := Object.array.inj (Option.some.inj (advanced.symm.trans rowTyped))
          exact (List.cons.inj same).1
        have indexEqual : index + 1 = rowIndex := by
          have same := Object.array.inj (Option.some.inj (advanced.symm.trans rowTyped))
          exact Value.integer.inj (List.cons.inj (List.cons.inj same).2).1
        have oldTyped : before.heap cursor = some (.array [sourceRebuildSemanticReceiver layout allsources node,.integer index]) := by
          simpa only [receiverEqual] using typed
        obtain ⟨_,_,split⟩ := sourceRebuildNativeNext_suffixDebt oldTyped (contents node) visitedTyped run
        exact ⟨node,label,Or.inr ⟨cursor,index,equal,owned,oldTyped,
          (split candidate).mpr (Or.inr (by simpa only [indexEqual] using suffix))⟩⟩
      · exact ⟨node,label,Or.inr ⟨address,rowIndex,equal,owned,
          (nativeNext_otherArray typed same run).symm.trans rowTyped,
          by simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using suffix⟩⟩
    · exact debt

theorem sourceRebuildSemanticPendingDebt_nativeSkip {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before : OwnedHeap} {after : Heap}
    {cursor allsources visited localIndex : Nat} {receiver : Value} {index child : Int}
    {row : RebuildPendingRow}
    (reads : GraphInputReads before.heap layout none successors)
    (roots : before.heap allsources = some (.array rootValues))
    (typed : before.heap cursor = some (.array [receiver,.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap (some child) after)
    (guard : nativeIntSetContains after (.reference visited) child = some true) :
    ∀ candidate, SourceRebuildSemanticPendingDebt ⟨after,before.owners⟩ layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  have split := sourceRebuildSemanticPendingDebt_nativeNext (row := row) reads roots typed visitedTyped run
  have visitedFrame : after visited = before.heap visited := by
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact arrayMutation_setObjectFrame (arraySet_mutation advance) visited previous visitedTyped
    | sortedYield mode => cases mode
  have present : nativeIntSetContains before.heap (.reference visited) child = some true := by
    simpa only [nativeIntSetContains,visitedFrame] using guard
  intro candidate
  constructor
  · intro debt
    exact (split candidate).mpr (Or.inl debt)
  · intro debt
    rcases (split candidate).mp debt with remaining | ⟨equal,same,consumed⟩
    · exact remaining
    · subst candidate
      obtain ⟨node,label,none | ⟨address,rowIndex,equal,owned,rowTyped,suffix⟩⟩ := consumed
      · rw [present] at none
        cases none.2.2
      · have absent := suffix.2
        rw [present] at absent
        cases absent

end LNF.Reducible.DfsD3
