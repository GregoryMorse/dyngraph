module

public import LNF.Reducible.SourceRebuildSemanticFrontierBranches

public section

/-! Actual fresh virtual-root allocation and visited insertion preserve frontier. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildPrepare_rootFreshActiveFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {intervals reverse stack allsources visited tuple : Nat}
    {time nextTime : Int} {prepared : Value} {rows : List RebuildPendingRow}
    (virtualLabel : layout.label none = 0)
    (roots : before.heap allsources = some (.array rootValues))
    (pending : SourceRebuildPendingStack before stack rows)
    (frontier : SourceRebuildSemanticFrontier before layout successors rootValues allsources visited
      (rows ++ [(tuple,layout.label none,.none)]))
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none
      (layout.label none) time .none before prepared nextTime after) :
    ∃ address, prepared = .reference address ∧ after.owners address = some (.privateStorage 11) ∧
      after.heap address = some (.array [.reference allsources,.integer 0]) ∧
      SourceRebuildSemanticActiveFrontier after layout successors rootValues allsources visited rows none 0 := by
  have rootRun : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none
      0 time .none before prepared nextTime after := by simpa only [virtualLabel] using run
  obtain ⟨clock,address,equal,typed,afterRoots⟩ := sourceRebuildRootPrepare_realCursor roots rootRun
  have owned : after.owners address = some (.privateStorage 11) := by
    cases rootRun with
    | fresh pending enter iterator =>
      obtain ⟨other,receiver,otherEqual,owner,otherTyped,fresh⟩ := sourceRebuildPre_nativeCursorOwned iterator
      have same : other = address := Value.reference.inj (otherEqual.symm.trans equal)
      simpa only [same] using owner
    | resume initialized => exact False.elim (initialized rfl)
  obtain ⟨current,currentTyped,membership,_⟩ := sourceRebuildPrepare_visitedMembership visitedTyped run
  have truth : ∀ candidate, nativeIntSetContains after.heap (.reference visited) candidate = some true ↔
      nativeIntSetContains before.heap (.reference visited) candidate = some true ∨ candidate = layout.label none := by
    intro candidate
    simpa [nativeIntSetContains,visitedTyped,currentTyped] using membership (.integer candidate)
  have falsehood : ∀ candidate, nativeIntSetContains after.heap (.reference visited) candidate = some false →
      candidate ≠ layout.label none ∧ nativeIntSetContains before.heap (.reference visited) candidate = some false := by
    intro candidate absent
    have members := membership (.integer candidate)
    simp only [true_and,Value.integer.injEq] at members
    simp only [nativeIntSetContains,currentTyped,Option.some.injEq,decide_eq_false_iff_not] at absent
    have oldAbsent : Value.integer candidate ∉ previous := by
      intro member
      exact absent ((members).mpr (Or.inl member))
    refine ⟨?_,by simpa [nativeIntSetContains,visitedTyped] using oldAbsent⟩
    intro equal
    exact absent (members.mpr (Or.inr equal))
  refine ⟨address,equal,owned,typed,?_⟩
  intro node nodeVisited child member childAbsent
  obtain ⟨different,oldAbsent⟩ := falsehood _ childAbsent
  rcases (truth _).mp nodeVisited with oldVisited | same
  · obtain ⟨row,rowMember,debt⟩ := frontier node oldVisited child member oldAbsent
    rw [List.mem_append,List.mem_singleton] at rowMember
    rcases rowMember with rowMember | rowEqual
    · have frame := sourceRebuildSemanticPendingDebt_prepareFrame (layout := layout) (successors := successors)
        (rootValues := rootValues) (row := row) (pending.cursors row rowMember) visitedTyped run
      exact Or.inl ⟨row,rowMember,(frame _).mpr ⟨different,debt⟩⟩
    · subst row
      obtain ⟨semanticNode,label,none | ⟨address,index,equal,owner,typed,debt⟩⟩ := debt
      · exact False.elim (different none.2.1)
      · cases equal
  · have impossible : some node = (none : Option V) := layout.injective same
    cases impossible

end LNF.Reducible.DfsD3
