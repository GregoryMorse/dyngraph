module

public import LNF.Reducible.SourceRebuildVisitedEvolution
public import LNF.Reducible.SourceRebuildExhaustionCoverage

public section

/-! Unvisited row-suffix obligations are derived through actual native next,
    skip/exhaustion and visited insertion. No AFTER coverage premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildSuffixDebt (heap : Heap) (visited : Nat) (values : List Value)
    (index node : Int) : Prop :=
  (∃ position, index.toNat ≤ position ∧ values[position]? = some (.integer node)) ∧
    nativeIntSetContains heap (.reference visited) node = some false

private theorem nextVisitedFrame {heap after : Heap} {visited : Nat} {previous : List Value}
    {cursor : Value} {localIndex : Nat} {result : Option Int}
    (typed : heap visited = some (.set previous))
    (run : SourceRebuildNextRun none cursor localIndex heap result after) :
    after visited = heap visited := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_setObjectFrame (arraySet_mutation advance) visited previous typed
  | nativeDone => rfl
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildNativeNext_suffixDebt {heap after : Heap} {cursor visited localIndex : Nat}
    {receiver : Value} {index child : Int} {values previous : List Value}
    (typed : heap cursor = some (.array [receiver,.integer index]))
    (contents : sourceRebuildIterable heap receiver = some values)
    (visitedTyped : heap visited = some (.set previous))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex heap (some child) after) :
    after cursor = some (.array [receiver,.integer (index + 1)]) ∧ after visited = heap visited ∧
      ∀ candidate, SourceRebuildSuffixDebt heap visited values index candidate ↔
        (candidate = child ∧ nativeIntSetContains heap (.reference visited) child = some false) ∨
        SourceRebuildSuffixDebt after visited values (index + 1) candidate := by
  have observation := sourceRebuildNativeNext_rowObservation typed contents run
  have frame := nextVisitedFrame visitedTyped run
  refine ⟨by simpa using sourceRebuildNativeNext_cursorContents typed run,frame,?_⟩
  intro candidate
  constructor
  · rintro ⟨⟨position,lower,selected⟩,unvisited⟩
    by_cases equal : position = index.toNat
    · have same : candidate = child := Value.integer.inj (Option.some.inj
        (selected.symm.trans (by simpa only [equal] using observation.2)))
      exact Or.inl ⟨same,by simpa only [same] using unvisited⟩
    · refine Or.inr ⟨⟨position,?_,selected⟩,?_⟩
      · omega
      · simpa only [nativeIntSetContains,frame] using unvisited
  · rintro (⟨same,unvisited⟩ | ⟨⟨position,lower,selected⟩,unvisited⟩)
    · subst candidate
      exact ⟨⟨index.toNat,Nat.le_refl _,observation.2⟩,unvisited⟩
    · refine ⟨⟨position,?_,selected⟩,?_⟩
      · omega
      · simpa only [nativeIntSetContains,frame] using unvisited

theorem sourceRebuildNativeNext_skipDebt {heap after : Heap} {cursor visited localIndex : Nat}
    {receiver : Value} {index child : Int} {values previous : List Value}
    (typed : heap cursor = some (.array [receiver,.integer index]))
    (contents : sourceRebuildIterable heap receiver = some values)
    (visitedTyped : heap visited = some (.set previous))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex heap (some child) after)
    (guard : nativeIntSetContains after (.reference visited) child = some true) :
    ∀ candidate, SourceRebuildSuffixDebt after visited values (index + 1) candidate ↔
      SourceRebuildSuffixDebt heap visited values index candidate := by
  obtain ⟨cursorTyped,frame,split⟩ := sourceRebuildNativeNext_suffixDebt typed contents visitedTyped run
  have present : nativeIntSetContains heap (.reference visited) child = some true := by
    simpa only [nativeIntSetContains,frame] using guard
  intro candidate
  simpa [present] using (split candidate).symm

theorem sourceRebuildNativeNext_exhaustedDebt {heap after : Heap} {cursor visited localIndex : Nat}
    {receiver : Value} {index : Int} {values : List Value}
    (typed : heap cursor = some (.array [receiver,.integer index]))
    (contents : sourceRebuildIterable heap receiver = some values)
    (run : SourceRebuildNextRun none (.reference cursor) localIndex heap none after) :
    ∀ candidate, ¬ SourceRebuildSuffixDebt heap visited values index candidate := by
  have observation := sourceRebuildNativeNext_rowObservation typed contents run
  intro candidate debt
  obtain ⟨⟨position,lower,selected⟩,unvisited⟩ := debt
  have bound : values.length ≤ position := by omega
  have missing := List.getElem?_eq_none bound
  rw [missing] at selected
  cases selected

theorem rebuildVisitedInsert_suffixDebt {heap after : Heap} {visited : Nat}
    {values : List Value} {index node : Int}
    (run : visitedInsert heap (.reference visited) (.integer node) = some after) :
    ∀ candidate, SourceRebuildSuffixDebt after visited values index candidate ↔
      candidate ≠ node ∧ SourceRebuildSuffixDebt heap visited values index candidate := by
  obtain ⟨previous,current,previousTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership run
  intro candidate
  have members := membership (.integer candidate)
  simp only [Value.integer.injEq] at members
  simp only [SourceRebuildSuffixDebt,nativeIntSetContains,previousTyped,currentTyped]
  simp only [members,decide_eq_false_iff_not,Option.some.injEq,not_or]
  constructor
  · rintro ⟨suffix,different,absent⟩
    exact ⟨different,suffix,absent⟩
  · rintro ⟨different,suffix,absent⟩
    exact ⟨suffix,different,absent⟩

end LNF.Reducible.DfsD3
