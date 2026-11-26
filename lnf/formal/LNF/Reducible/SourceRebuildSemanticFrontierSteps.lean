module

public import LNF.Reducible.SourceRebuildRootDebtConservation

public section

/-! Frontier steps follow actual fresh preparation and actual native scan. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceRebuildSemanticActiveFrontier {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (successors : Option V → List (Option V))
    (rootValues : List Value) (allsources visited : Nat) (rows : List RebuildPendingRow)
    (active : Option V) (index : Int) : Prop :=
  ∀ node : V, nativeIntSetContains state.heap (.reference visited) (layout.label (some node)) = some true →
    ∀ child ∈ successors (some node),
    nativeIntSetContains state.heap (.reference visited) (layout.label child) = some false →
    (∃ row ∈ rows, SourceRebuildSemanticPendingDebt state layout successors rootValues allsources visited row (layout.label child)) ∨
    SourceRebuildSuffixDebt state.heap visited (sourceRebuildSemanticValues layout successors rootValues active) index (layout.label child)

theorem sourceRebuildPrepare_freshActiveFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {tree children intervals reverse stack allsources visited tuple : Nat} {entered : V}
    {time nextTime : Int} {prepared : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (pending : SourceRebuildPendingStack before stack rows)
    (frontier : SourceRebuildSemanticFrontier before layout successors rootValues allsources visited
      (rows ++ [(tuple,layout.label (some entered),.none)]))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none
      (layout.label (some entered)) time .none before prepared nextTime after) :
    ∃ address, prepared = .reference address ∧ after.owners address = some (.privateStorage 11) ∧
      after.heap address = some (.array [.reference (layout.cell (some entered)),.integer 0]) ∧
      SourceRebuildSemanticActiveFrontier after layout successors rootValues allsources visited rows (some entered) 0 := by
  obtain ⟨clock,address,equal,owned,typed,afterReads,inserted,suffix⟩ :=
    sourceRebuildPendingSemanticFrontier_prepare storage reads virtualLabel visitedOwned visitedTyped run
  obtain ⟨current,currentTyped,membership,_⟩ := sourceRebuildPrepare_visitedMembership visitedTyped run
  have truth : ∀ candidate, nativeIntSetContains after.heap (.reference visited) candidate = some true ↔
      nativeIntSetContains before.heap (.reference visited) candidate = some true ∨ candidate = layout.label (some entered) := by
    intro candidate
    simpa [nativeIntSetContains,visitedTyped,currentTyped] using membership (.integer candidate)
  have falsehood : ∀ candidate, nativeIntSetContains after.heap (.reference visited) candidate = some false →
      candidate ≠ layout.label (some entered) ∧ nativeIntSetContains before.heap (.reference visited) candidate = some false := by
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
  · have sameNode : some node = some entered := layout.injective same
    have equalNode : node = entered := Option.some.inj sameNode
    subst node
    refine Or.inr ⟨?_,childAbsent⟩
    have encoded := (encodeNodes_member layout.label layout.injective child (successors (some entered))).mpr member
    obtain ⟨position,selected⟩ := List.mem_iff_getElem?.mp encoded
    exact ⟨position,by simp,selected⟩

theorem sourceRebuildScan_semanticFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor allsources : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    {previous rootValues : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (frontier : SourceRebuildSemanticActiveFrontier before layout successors rootValues allsources visited rows (some node) index)
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildSemanticFrontier after layout successors rootValues allsources visited finalRows := by
  obtain ⟨finalRows,afterPending,outcome,conservation⟩ :=
    sourceRebuildScan_pendingDebtConservation storage reads rootOwned roots pending owned typed visitedTyped field run
  have visitedFrame := sourceRebuildScan_visitedFrame run visited previous visitedTyped
  refine ⟨finalRows,afterPending,?_⟩
  intro parent present child member absent
  have oldPresent : nativeIntSetContains before.heap (.reference visited) (layout.label (some parent)) = some true := by
    simpa only [nativeIntSetContains,visitedFrame] using present
  have oldAbsent : nativeIntSetContains before.heap (.reference visited) (layout.label child) = some false := by
    simpa only [nativeIntSetContains,visitedFrame] using absent
  exact (conservation _).mp (frontier parent oldPresent child member oldAbsent)

end LNF.Reducible.DfsD3
