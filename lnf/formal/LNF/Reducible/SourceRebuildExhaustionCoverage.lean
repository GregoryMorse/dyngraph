module

public import LNF.Reducible.SourceRebuildSemanticNext
import LNF.Reducible.SourceDeletionSetFrames

public section

/-! Actual native scan exhaustion covers the remaining row. Visited membership
    is derived from observed skip guards and primitive set frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildNativeNext_rowObservation {heap after : Heap} {address : Nat}
    {receiver : Value} {index : Int} {localIndex : Nat} {result : Option Int} {values : List Value}
    (typed : heap address = some (.array [receiver,.integer index]))
    (contents : sourceRebuildIterable heap receiver = some values)
    (run : SourceRebuildNextRun none (.reference address) localIndex heap result after) :
    0 ≤ index ∧ match result with
      | some node => values[index.toNat]? = some (.integer node)
      | none => values.length ≤ index.toNat := by
  cases run with
  | @nativeYield source currentIndex node nativeValues after mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    have sameIndex : currentIndex = index :=
      Value.integer.inj (Option.some.inj (by simpa [readSubscript,typed] using indexRead)).symm
    have sourceEquality : some receiver = some source := by simpa [readSubscript,typed] using sourceRead
    have sameSource : source = receiver := Option.some.inj sourceEquality.symm
    subst currentIndex
    subst source
    have sameValues : nativeValues = values := Option.some.inj (valuesRead.symm.trans contents)
    exact ⟨nonnegative,by simpa only [sameValues] using yieldRead⟩
  | @nativeDone source currentIndex nativeValues mode sourceRead indexRead nonnegative valuesRead exhausted =>
    have sameIndex : currentIndex = index :=
      Value.integer.inj (Option.some.inj (by simpa [readSubscript,typed] using indexRead)).symm
    have sourceEquality : some receiver = some source := by simpa [readSubscript,typed] using sourceRead
    have sameSource : source = receiver := Option.some.inj sourceEquality.symm
    subst currentIndex
    subst source
    have sameValues : nativeValues = values := Option.some.inj (valuesRead.symm.trans contents)
    exact ⟨nonnegative,by simpa only [sameValues] using exhausted⟩
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

private theorem nativeNext_setFrame {heap after : Heap} {cursor : Value}
    {localIndex : Nat} {result : Option Int}
    (run : SourceRebuildNextRun none cursor localIndex heap result after) : SetObjectFrame heap after := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_setObjectFrame (arraySet_mutation advance)
  | nativeDone => exact fun _ _ _ => rfl
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

private theorem exitClock_setFrame {before after : OwnedHeap} {intervals reverse : Nat} {node time : Int}
    (run : SourceRebuildExitClockRun intervals reverse node time before after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | exit lookup slot reverseWrite =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (arraySet_mutation slot))
      (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite))

theorem sourceRebuildScan_nativeExhaustionCoverage {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited address : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap} {visitedValues : List Value}
    (reads : GraphInputReads before.heap layout none successors)
    (typed : before.heap address = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : before.heap visited = some (.set visitedValues))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference address) localIndex before finalTime after) :
    finalTime = time ∨ (after.heap visited = before.heap visited ∧
      ∀ position nativeChild, index.toNat ≤ position →
        (encodeNodes layout.label (successors (some node)))[position]? = some (.integer nativeChild) →
        nativeIntSetContains after.heap (.reference visited) nativeChild = some true) := by
  induction run generalizing index with
  | skip next guard tail ih =>
    have observation := sourceRebuildNativeNext_rowObservation
      (values := encodeNodes layout.label (successors (some node))) typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) next
    have frame := nativeNext_setFrame next visited visitedValues visitedTyped
    have nextTyped := sourceRebuildNativeNext_cursorContents typed next
    have nextReads := sourceRebuildNativeNext_semanticGraphReads reads next
    rcases ih nextReads (by simpa using nextTyped) (frame.trans visitedTyped) with same | complete
    · exact Or.inl same
    · refine Or.inr ⟨complete.1.trans frame,?_⟩
      intro position nativeChild lower selected
      by_cases equal : position = index.toNat
      · have childSame : _ = nativeChild := Value.integer.inj (Option.some.inj
          (observation.2.symm.trans (by simpa only [equal] using selected)))
        simpa only [nativeIntSetContains,complete.1,childSame] using guard
      · have nextLower : (index + 1).toNat ≤ position := by omega
        exact complete.2 position nativeChild nextLower selected
  | child next guard descend => exact Or.inl rfl
  | exhausted next clock =>
    have observation := sourceRebuildNativeNext_rowObservation
      (values := encodeNodes layout.label (successors (some node))) typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) next
    have frame := nativeNext_setFrame next visited visitedValues visitedTyped
    have clockFrame := exitClock_setFrame clock visited visitedValues (frame.trans visitedTyped)
    refine Or.inr ⟨clockFrame.trans frame,?_⟩
    intro position nativeChild lower selected
    have bound : (encodeNodes layout.label (successors (some node))).length ≤ position := by omega
    have missing := List.getElem?_eq_none bound
    rw [missing] at selected
    cases selected

theorem sourceRebuildScan_nativeZeroWholeRow {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited address : Nat} {node : V}
    {time finalTime : Int} {localIndex : Nat} {before after : OwnedHeap} {visitedValues : List Value}
    (reads : GraphInputReads before.heap layout none successors)
    (typed : before.heap address = some (.array [.reference (layout.cell (some node)),.integer 0]))
    (visitedTyped : before.heap visited = some (.set visitedValues))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference address) localIndex before finalTime after) :
    finalTime = time ∨ (after.heap visited = before.heap visited ∧
      ∀ child ∈ successors (some node), nativeIntSetContains after.heap (.reference visited) (layout.label child) = some true) := by
  rcases sourceRebuildScan_nativeExhaustionCoverage reads typed visitedTyped run with same | complete
  · exact Or.inl same
  · refine Or.inr ⟨complete.1,?_⟩
    intro child member
    have encoded : .integer (layout.label child) ∈ encodeNodes layout.label (successors (some node)) := by
      exact List.mem_map.mpr ⟨child,member,rfl⟩
    obtain ⟨position,selected⟩ := List.mem_iff_getElem?.mp encoded
    exact complete.2 position _ (by simp) selected

theorem sourceRebuildPreScan_nativeWholeRow {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {node : V}
    {time finalTime : Int} {localIndex : Nat} {before prepared after : OwnedHeap}
    {pre : Value} {visitedValues : List Value}
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (visitedTyped : before.heap visited = some (.set visitedValues))
    (iterator : SourceRebuildPreRun layout.dictionary allsources none (layout.label (some node)) before pre prepared)
    (scan : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time pre localIndex prepared finalTime after) :
    finalTime = time ∨ (after.heap visited = before.heap visited ∧
      ∀ child ∈ successors (some node), nativeIntSetContains after.heap (.reference visited) (layout.label child) = some true) := by
  have visitedFrame : prepared.heap visited = before.heap visited := by
    cases iterator with
    | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
    | sorted mode => cases mode
  obtain ⟨address,preEqual,typed,preparedReads⟩ := sourceRebuildPreRun_nativeSemanticCursor reads virtualLabel iterator
  subst pre
  rcases sourceRebuildScan_nativeZeroWholeRow preparedReads typed (visitedFrame.trans visitedTyped) scan with same | complete
  · exact Or.inl same
  · exact Or.inr ⟨complete.1.trans visitedFrame,complete.2⟩

end LNF.Reducible.DfsD3
