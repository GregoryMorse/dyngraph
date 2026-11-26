module

public import LNF.Reducible.SourceRebuildSemanticFrontierSteps

public section

/-! Actual resumed-cursor and virtual-root scan frontier branches. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem cursorDebt {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues : List Value} {state : OwnedHeap} {allsources visited cursor tuple : Nat}
    {node : Option V} {index : Int}
    (owned : state.owners cursor = some (.privateStorage 11))
    (typed : state.heap cursor = some (.array [sourceRebuildSemanticReceiver layout allsources node,.integer index])) :
    ∀ candidate, SourceRebuildSemanticPendingDebt state layout successors rootValues allsources visited
      (tuple,layout.label node,.reference cursor) candidate ↔
      SourceRebuildSuffixDebt state.heap visited (sourceRebuildSemanticValues layout successors rootValues node) index candidate := by
  intro candidate
  constructor
  · rintro ⟨semanticNode,label,none | ⟨address,otherIndex,equal,otherOwned,otherTyped,debt⟩⟩
    · cases none.1
    · have sameNode : node = semanticNode := layout.injective label
      subst semanticNode
      have sameAddress : cursor = address := Value.reference.inj equal
      subst address
      have sameIndex : index = otherIndex := Value.integer.inj
        (List.cons.inj (List.cons.inj (Object.array.inj (Option.some.inj (typed.symm.trans otherTyped)))).2).1
      simpa only [sameIndex] using debt
  · intro debt
    exact ⟨node,rfl,Or.inr ⟨cursor,index,rfl,owned,typed,debt⟩⟩

theorem sourceRebuildPrepare_resumeActiveFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues : List Value} {before after : OwnedHeap}
    {intervals reverse graph allsources visited tuple cursor : Nat} {active : Option V}
    {time nextTime index : Int} {prepared : Value} {rows : List RebuildPendingRow}
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer index]))
    (frontier : SourceRebuildSemanticFrontier before layout successors rootValues allsources visited
      (rows ++ [(tuple,layout.label active,.reference cursor)]))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none
      (layout.label active) time (.reference cursor) before prepared nextTime after) :
    prepared = .reference cursor ∧ nextTime = time ∧
      SourceRebuildSemanticActiveFrontier after layout successors rootValues allsources visited rows active index := by
  cases run with
  | fresh pending clock iterator => cases pending
  | resume initialized =>
    refine ⟨rfl,rfl,?_⟩
    intro node present child member absent
    obtain ⟨row,rowMember,debt⟩ := frontier node present child member absent
    rw [List.mem_append,List.mem_singleton] at rowMember
    rcases rowMember with rowMember | equal
    · exact Or.inl ⟨row,rowMember,debt⟩
    · subst row
      exact Or.inr ((cursorDebt owned typed _).mp debt)

theorem sourceRebuildRootScan_semanticFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor allsources : Nat}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    {previous rootValues : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (frontier : SourceRebuildSemanticActiveFrontier before layout successors rootValues allsources visited rows none index)
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label none) time (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildSemanticFrontier after layout successors rootValues allsources visited finalRows := by
  obtain ⟨finalRows,afterPending,outcome,conservation⟩ :=
    sourceRebuildRootScan_pendingDebtConservation storage reads rootOwned roots real pending owned typed visitedTyped field run
  have visitedFrame := sourceRebuildScan_visitedFrame run visited previous visitedTyped
  refine ⟨finalRows,afterPending,?_⟩
  intro parent present child member absent
  have oldPresent : nativeIntSetContains before.heap (.reference visited) (layout.label (some parent)) = some true := by
    simpa only [nativeIntSetContains,visitedFrame] using present
  have oldAbsent : nativeIntSetContains before.heap (.reference visited) (layout.label child) = some false := by
    simpa only [nativeIntSetContains,visitedFrame] using absent
  exact (conservation _).mp (frontier parent oldPresent child member oldAbsent)

end LNF.Reducible.DfsD3
