module

public import LNF.Reducible.SourceRebuildWhileSemanticFrontier

public section

/-! Root-list obligations close through actual finite native while execution.
    Initial enumeration/first-root binding remains a separate obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

-- Same audited cursor-debt equivalence, local to this execution composition.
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


def SourceRebuildRootDebtCoverage {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (successors : Option V → List (Option V))
    (rootValues : List Value) (allsources visited : Nat) (rows : List RebuildPendingRow) : Prop :=
  ∀ candidate, .integer candidate ∈ rootValues →
    nativeIntSetContains state.heap (.reference visited) candidate = some false →
    ∃ row ∈ rows, SourceRebuildSemanticPendingDebt state layout successors rootValues allsources visited row candidate

theorem sourceRebuildWhile_rootDebtClosure {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {time finalTime : Int}
    {before after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (coverage : SourceRebuildRootDebtCoverage before layout successors rootValues allsources visited rows)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      time before finalTime after) :
    ∀ candidate, .integer candidate ∈ rootValues →
      nativeIntSetContains after.heap (.reference visited) candidate = some true := by
  induction run generalizing previous rows with
  | @done time state guard =>
    have length : rows.length = 0 := by simpa [sourceArrayLength,pending.contents] using guard
    have empty : rows = [] := by
      cases rows with
      | nil => rfl
      | cons head tail => simp at length
    intro candidate member
    by_cases present : .integer candidate ∈ previous
    · simpa [nativeIntSetContains,visitedTyped] using present
    · have absent : nativeIntSetContains state.heap (.reference visited) candidate = some false := by
        simp [nativeIntSetContains,visitedTyped,present]
      obtain ⟨row,rowMember,debt⟩ := coverage candidate member absent
      simp only [empty,List.not_mem_nil] at rowMember
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tupleAddress,decomposition,tupleEqual,poppedPending,poppedSemantic,poppedRow⟩ :=
      sourceRebuildSemanticPendingRows_pop pending semantic pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedReads := arrayMutation_semanticGraphReads reads mutation
    have poppedVisited : popped visited = some (.set previous) :=
      (arrayMutation_setObjectFrame mutation visited previous visitedTyped).trans visitedTyped
    have rootSeparate := storage_roles_separate _ allsources stack (.privateStorage 8)
      privateStackRole rootOwned pending.owned (by decide)
    have poppedRoots := (callerArrayPop_addressFrame rootSeparate pop).trans roots
    have poppedCoverage : SourceRebuildRootDebtCoverage ⟨popped,before.owners⟩ layout successors rootValues allsources visited
        (priorRows ++ [(tupleAddress,node,pre)]) := by
      have debtFrame := sourceRebuildSemanticPendingDebt_popFrame (layout := layout) (successors := successors)
        (rootValues := rootValues) (allsources := allsources) pending.owned visitedTyped pop
      intro candidate member absent
      have oldAbsent : nativeIntSetContains before.heap (.reference visited) candidate = some false := by
        simpa only [nativeIntSetContains,poppedVisited,visitedTyped] using absent
      obtain ⟨row,rowMember,debt⟩ := coverage candidate member oldAbsent
      exact ⟨row,by simpa only [decomposition] using rowMember,(debtFrame row _).mpr debt⟩
    obtain ⟨active,label,shape⟩ := poppedRow
    dsimp only at label shape
    rw [label] at prepare scan poppedCoverage
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedReads := sourceRebuildPrepare_semanticGraphReads poppedStorage poppedReads visitedOwned prepare
    have preparedVisitedOwned := maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    obtain ⟨current,currentVisited,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedVisited prepare
    obtain ⟨preparedRootOwned,preparedRoots⟩ := sourceRebuildPrepare_rootListFrame poppedStorage rootOwned poppedRoots prepare
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    have preparedSemantic := sourceRebuildSemanticPendingRows_prepare poppedSemantic prepare
    have preparedActive : ∃ address index, nextPre = .reference address ∧
        prepared.owners address = some (.privateStorage 11) ∧
        prepared.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer index]) ∧
        (∀ candidate, .integer candidate ∈ rootValues →
          nativeIntSetContains prepared.heap (.reference visited) candidate = some false →
          (∃ row ∈ priorRows, SourceRebuildSemanticPendingDebt prepared layout successors rootValues allsources visited row candidate) ∨
          SourceRebuildSuffixDebt prepared.heap visited (sourceRebuildSemanticValues layout successors rootValues active) index candidate) := by
      rcases shape with none | ⟨address,index,equal,owned,typed⟩
      · rw [none] at prepare poppedCoverage
        have cursor : ∃ address, nextPre = .reference address ∧
            prepared.owners address = some (.privateStorage 11) ∧
            prepared.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer 0]) := by
          cases active with
          | none =>
            have rootRun : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited (Option.none)
                0 time .none ⟨popped,before.owners⟩ nextPre preparedTime prepared := by
              simpa only [virtualLabel] using prepare
            obtain ⟨clock,address,equal,typed,afterRoots⟩ := sourceRebuildRootPrepare_realCursor poppedRoots rootRun
            have owned : prepared.owners address = some (.privateStorage 11) := by
              cases rootRun with
              | fresh pending enter iterator =>
                obtain ⟨other,receiver,otherEqual,owner,otherTyped,fresh⟩ := sourceRebuildPre_nativeCursorOwned iterator
                have same : other = address := Value.reference.inj (otherEqual.symm.trans equal)
                simpa only [same] using owner
              | resume initialized => exact False.elim (initialized rfl)
            exact ⟨address,equal,owned,typed⟩
          | some entered =>
            obtain ⟨clock,address,equal,owned,typed,afterReads,inserted,suffix⟩ :=
              sourceRebuildPendingSemanticFrontier_prepare poppedStorage poppedReads virtualLabel visitedOwned poppedVisited prepare
            exact ⟨address,equal,owned,typed⟩
        obtain ⟨address,equal,owned,typed⟩ := cursor
        refine ⟨address,0,equal,owned,typed,?_⟩
        intro candidate member absent
        have members := membership (.integer candidate)
        simp only [none,true_and,Value.integer.injEq] at members
        have notMember : .integer candidate ∉ current := by
          simpa only [nativeIntSetContains,currentVisited,Option.some.injEq,decide_eq_false_iff_not] using absent
        have different : candidate ≠ layout.label active := by
          intro same
          exact notMember (members.mpr (Or.inr same))
        have oldAbsent : nativeIntSetContains popped (.reference visited) candidate = some false := by
          have oldNotMember : .integer candidate ∉ previous := fun old => notMember (members.mpr (Or.inl old))
          simpa [nativeIntSetContains,poppedVisited] using oldNotMember
        obtain ⟨row,rowMember,debt⟩ := poppedCoverage candidate member oldAbsent
        rw [List.mem_append,List.mem_singleton] at rowMember
        rcases rowMember with rowMember | rowEqual
        · have frame := sourceRebuildSemanticPendingDebt_prepareFrame (layout := layout) (successors := successors)
            (rootValues := rootValues) (row := row) (poppedPending.cursors row rowMember) poppedVisited prepare
          exact Or.inl ⟨row,rowMember,(frame _).mpr ⟨different,debt⟩⟩
        · subst row
          obtain ⟨semanticNode,label,noneDebt | ⟨cursor,index,equal,owned,typed,debt⟩⟩ := debt
          · exact False.elim (different noneDebt.2.1)
          · cases equal
      · rw [equal] at prepare poppedCoverage
        cases prepare with
        | fresh pending clock iterator => cases pending
        | resume initialized =>
          refine ⟨address,index,rfl,owned,typed,?_⟩
          intro candidate member absent
          obtain ⟨row,rowMember,debt⟩ := poppedCoverage candidate member absent
          rw [List.mem_append,List.mem_singleton] at rowMember
          rcases rowMember with rowMember | rowEqual
          · exact Or.inl ⟨row,rowMember,debt⟩
          · subst row
            exact Or.inr ((cursorDebt (state := ⟨popped,before.owners⟩) owned typed _).mp debt)
    obtain ⟨address,index,equal,cursorOwned,cursorTyped,activeCoverage⟩ := preparedActive
    rw [equal] at scan
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse layout.dictionary before ⟨popped,before.owners⟩ :=
      .array mutation (.done _)
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,second,first] using field
    have scanResult : ∃ finalRows, SourceRebuildPendingStack iterated stack finalRows ∧
        SourceRebuildSemanticPendingRows iterated layout allsources finalRows ∧
        SourceRebuildRootDebtCoverage iterated layout successors rootValues allsources visited finalRows := by
      have visitedFrame := sourceRebuildScan_visitedFrame scan visited current currentVisited
      cases active with
      | none =>
        obtain ⟨debtRows,debtPending,outcome,conservation⟩ := sourceRebuildRootScan_pendingDebtConservation
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending cursorOwned cursorTyped
          currentVisited preparedField scan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildRootScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have same := sourceRebuildPendingStack_rowsUnique debtPending shapePending
        refine ⟨debtRows,debtPending,by simpa only [same] using afterSemantic,?_⟩
        intro candidate member absent
        have oldAbsent : nativeIntSetContains prepared.heap (.reference visited) candidate = some false := by
          simpa only [nativeIntSetContains,visitedFrame] using absent
        exact (conservation _).mp (activeCoverage candidate member oldAbsent)
      | some entered =>
        obtain ⟨debtRows,debtPending,outcome,conservation⟩ := sourceRebuildScan_pendingDebtConservation
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending cursorOwned cursorTyped
          currentVisited preparedField scan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have same := sourceRebuildPendingStack_rowsUnique debtPending shapePending
        refine ⟨debtRows,debtPending,by simpa only [same] using afterSemantic,?_⟩
        intro candidate member absent
        have oldAbsent : nativeIntSetContains prepared.heap (.reference visited) candidate = some false := by
          simpa only [nativeIntSetContains,visitedFrame] using absent
        exact (conservation _).mp (activeCoverage candidate member oldAbsent)
    obtain ⟨iteratedRows,iteratedPending,iteratedSemantic,iteratedCoverage⟩ := scanResult
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have iteratedReads := sourceRebuildScan_semanticGraphReads preparedStorage preparedReads scan
    have iteratedVisitedOwned := maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory
    have iteratedVisited := (sourceRebuildScan_visitedFrame scan visited current currentVisited).trans currentVisited
    obtain ⟨iteratedRootOwned,iteratedRoots⟩ := sourceRebuildScan_rootListFrame preparedStorage preparedRootOwned preparedRoots
      preparedPending.owned cursorOwned cursorTyped preparedField scan
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage iteratedReads iteratedRootOwned iteratedRoots iteratedVisitedOwned iteratedVisited
      iteratedPending iteratedSemantic iteratedCoverage (by simpa only [readAttribute,third,second,first] using field)

-- Executed root scan starts at the actual native cursor's zero index;
-- all unvisited root-list labels therefore have an actual suffix obligation.
theorem sourceRebuildRootScan_rootDebtCoverage {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited cursor : Nat} {time nextTime : Int}
    {before after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer 0]))
    (visitedTyped : before.heap visited = some (.set previous))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label none) time (.reference cursor) 0 before nextTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildRootDebtCoverage after layout successors rootValues allsources visited finalRows := by
  obtain ⟨finalRows,afterPending,outcome,conservation⟩ := sourceRebuildRootScan_pendingDebtConservation
    storage reads rootOwned roots real pending owned typed visitedTyped field run
  refine ⟨finalRows,afterPending,?_⟩
  intro candidate member absent
  have frame := sourceRebuildScan_visitedFrame run visited previous visitedTyped
  have oldAbsent : nativeIntSetContains before.heap (.reference visited) candidate = some false := by
    simpa only [nativeIntSetContains,frame] using absent
  obtain ⟨position,selected⟩ := List.mem_iff_getElem?.mp member
  exact (conservation _).mp (Or.inr ⟨⟨position,by simp,selected⟩,oldAbsent⟩)

theorem sourceRebuildRootScanWhile_rootCoverage {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited cursor : Nat} {time nextTime finalTime : Int}
    {before scanned after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer 0]))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (scan : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label none) time (.reference cursor) 0 before nextTime scanned)
    (tail : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      nextTime scanned finalTime after) :
    ∀ candidate, .integer candidate ∈ rootValues →
      nativeIntSetContains after.heap (.reference visited) candidate = some true := by
  obtain ⟨debtRows,debtPending,coverage⟩ := sourceRebuildRootScan_rootDebtCoverage
    storage reads rootOwned roots real pending owned typed visitedTyped field scan
  obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildRootScan_semanticPendingRows
    storage reads rootOwned roots real pending semantic owned typed field scan
  have same := sourceRebuildPendingStack_rowsUnique debtPending shapePending
  have semanticRows : SourceRebuildSemanticPendingRows scanned layout allsources debtRows := by
    simpa only [same] using afterSemantic
  have history := sourceRebuildScan_history storage scan
  have scannedStorage := maintainedHistory_projection storage history
  have scannedReads := sourceRebuildScan_semanticGraphReads storage reads scan
  have scannedVisitedOwned := maintainedHistory_existingOwner storage visitedOwned history
  have scannedVisited := (sourceRebuildScan_visitedFrame scan visited previous visitedTyped).trans visitedTyped
  obtain ⟨scannedRootOwned,scannedRoots⟩ := sourceRebuildScan_rootListFrame storage rootOwned roots
    pending.owned owned typed field scan
  obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
  have attributeFrame := maintainedHistory_attributeFrame attributeTyped history
  have scannedField : readAttribute scanned.heap (.reference tree) "succ" = some (.reference children) := by
    simpa only [readAttribute,attributeFrame] using field
  exact sourceRebuildWhile_rootDebtClosure scannedStorage scannedReads virtualLabel scannedRootOwned scannedRoots real
    scannedVisitedOwned scannedVisited debtPending semanticRows coverage scannedField tail

end LNF.Reducible.DfsD3
