module

public import LNF.Reducible.SourceRebuildPendingSemanticSuffix
import LNF.Reducible.SourceRebuildTraversalGraph

public section

/-! Actual fresh preparation removes its entered node from unvisited suffix
    obligations and derives the real-node native cursor/semantic row. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildPrepare_freshSuffixDebt {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {prepared : Value} {previous : List Value}
    (typed : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time .none
      before prepared nextTime after) :
    nextTime = time + 1 ∧ nativeIntSetContains after.heap (.reference visited) node = some true ∧
      ∀ values index candidate, SourceRebuildSuffixDebt after.heap visited values index candidate ↔
        candidate ≠ node ∧ SourceRebuildSuffixDebt before.heap visited values index candidate := by
  obtain ⟨current,currentTyped,membership,clock⟩ := sourceRebuildPrepare_visitedMembership typed run
  have inserted : .integer node ∈ current := (membership _).mpr (Or.inr ⟨rfl,rfl⟩)
  refine ⟨by simpa using clock,by simpa [nativeIntSetContains,currentTyped] using inserted,?_⟩
  intro values index candidate
  have members := membership (.integer candidate)
  simp only [true_and,Value.integer.injEq] at members
  simp only [SourceRebuildSuffixDebt,nativeIntSetContains,typed,currentTyped]
  simp only [members,decide_eq_false_iff_not,Option.some.injEq,not_or]
  constructor
  · rintro ⟨suffix,absent,different⟩
    exact ⟨different,suffix,absent⟩
  · rintro ⟨different,suffix,absent⟩
    exact ⟨suffix,absent,different⟩

theorem sourceRebuildPendingSemanticFrontier_prepare {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {before after : OwnedHeap} {tree children intervals reverse allsources visited : Nat} {node : V}
    {time nextTime : Int} {prepared : Value} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none
      (layout.label (some node)) time .none before prepared nextTime after) :
    nextTime = time + 1 ∧ ∃ address,
      prepared = .reference address ∧ after.owners address = some (.privateStorage 11) ∧
      after.heap address = some (.array [.reference (layout.cell (some node)),.integer 0]) ∧
      GraphInputReads after.heap layout none successors ∧
      nativeIntSetContains after.heap (.reference visited) (layout.label (some node)) = some true ∧
      ∀ candidate, SourceRebuildSuffixDebt after.heap visited
        (encodeNodes layout.label (successors (some node))) 0 candidate ↔
        (∃ position : Nat, (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
        candidate ≠ layout.label (some node) ∧
        nativeIntSetContains before.heap (.reference visited) candidate = some false := by
  obtain ⟨clock,inserted,debt⟩ := sourceRebuildPrepare_freshSuffixDebt visitedTyped run
  refine ⟨clock,?_⟩
  cases run with
  | fresh pending enter iterator =>
    have enteredReads := sourceRebuildEnterClock_semanticGraphReads storage reads visitedOwned enter
    obtain ⟨address,equal,typed,afterReads⟩ := sourceRebuildPreRun_nativeSemanticCursor enteredReads virtualLabel iterator
    obtain ⟨ownedAddress,receiver,ownedEqual,owned,ownedTyped,fresh⟩ := sourceRebuildPre_nativeCursorOwned iterator
    have same : ownedAddress = address := Value.reference.inj (ownedEqual.symm.trans equal)
    subst ownedAddress
    refine ⟨address,equal,owned,typed,afterReads,inserted,?_⟩
    intro candidate
    simpa [SourceRebuildSuffixDebt,and_comm,and_left_comm,and_assoc] using
      debt (encodeNodes layout.label (successors (some node))) 0 candidate
  | resume initialized => exact False.elim (initialized rfl)

end LNF.Reducible.DfsD3
