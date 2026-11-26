module

public import LNF.Reducible.SourceRebuildSemanticPendingNext

public section

/-! Actual finite scans conserve saved semantic obligations except at the
    actual descended child, whose new None row carries the obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem debtPayloadFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues : List Value} {before after : OwnedHeap} {allsources visited : Nat}
    {row : RebuildPendingRow}
    (valid : SourceRebuildPendingCursor before row.2.2)
    (visitedFrame : after.heap visited = before.heap visited)
    (cursorFrame : ∀ address values, before.owners address = some (.privateStorage 11) →
      before.heap address = some (.array values) →
      after.owners address = some (.privateStorage 11) ∧ after.heap address = some (.array values)) :
    ∀ candidate, SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  have savedFrame : ∀ address, row.2.2 = .reference address →
      after.heap address = before.heap address ∧ before.owners address = some (.privateStorage 11) := by
    intro address equal
    rcases valid with none | ⟨oldAddress,receiver,index,oldEqual,owned,typed⟩
    · rw [none] at equal
      cases equal
    · have same : oldAddress = address := Value.reference.inj (oldEqual.symm.trans equal)
      subst oldAddress
      exact ⟨(cursorFrame address _ owned typed).2.trans typed.symm,owned⟩
  intro candidate
  constructor
  · rintro ⟨node,label,none | ⟨address,index,equal,owned,typed,debt⟩⟩
    · exact ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · obtain ⟨frame,oldOwned⟩ := savedFrame address equal
      exact ⟨node,label,Or.inr ⟨address,index,equal,oldOwned,
        by simpa only [frame] using typed,
        by simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using debt⟩⟩
  · rintro ⟨node,label,none | ⟨address,index,equal,owned,typed,debt⟩⟩
    · exact ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · obtain ⟨afterOwned,afterTyped⟩ := cursorFrame address _ owned typed
      exact ⟨node,label,Or.inr ⟨address,index,equal,afterOwned,afterTyped,
        by simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using debt⟩⟩

theorem sourceRebuildSemanticPendingDebt_descendFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {tree children intervals reverse stack allsources visited : Nat} {parent child : Int} {pre : Value}
    {row : RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (stackOwned : before.owners stack = some privateStackRole)
    (valid : SourceRebuildPendingCursor before row.2.2)
    (visitedTyped : before.heap visited = some (.set previous))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∀ candidate, SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  exact debtPayloadFrame valid (sourceRebuildDescend_visitedFrame run visited previous visitedTyped)
    (fun _ _ owned typed => sourceRebuildDescend_privateCursor storage stackOwned owned typed field run)

private theorem exitCursorFrame {before after : OwnedHeap}
    {tree children intervals reverse graph address : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some (.privateStorage 11))
    (typed : before.heap address = some (.array values))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.owners address = some (.privateStorage 11) ∧ after.heap address = some (.array values) := by
  cases run with
  | exit lookup slot reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    obtain ⟨cell,reference,cellOwned⟩ := clock.cellsOwned node _ lookup
    rw [reference] at slot
    have actual := slot
    cases cellTyped : before.heap cell <;> simp [arraySet,cellTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame cellTyped cellOwned actual
    have nextTyped := (first address (.privateStorage 11) owned (by simp)).trans typed
    exact ⟨owned,(dictionaryWrite_array_frame nextTyped reverseWrite).trans nextTyped⟩

theorem sourceRebuildSemanticPendingDebt_exitFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {tree children intervals reverse allsources visited : Nat} {node time : Int}
    {row : RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (valid : SourceRebuildPendingCursor before row.2.2)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    ∀ candidate, SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  have frame : after.heap visited = before.heap visited := by
    cases run with
    | exit lookup slot reverseWrite =>
      exact (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite)
        visited previous ((arrayMutation_setObjectFrame (arraySet_mutation slot) visited previous visitedTyped).trans visitedTyped)).trans
        (arrayMutation_setObjectFrame (arraySet_mutation slot) visited previous visitedTyped)
  exact debtPayloadFrame valid frame (fun _ _ owned typed => exitCursorFrame storage owned typed run)

theorem sourceRebuildSemanticPendingDebt_scanOutcome {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {tree children intervals reverse stack allsources visited cursor localIndex : Nat}
    {node : V} {time finalTime index : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    (finalTime = time + 1 ∧ ∀ row ∈ rows, ∀ candidate,
      SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate) ∨
    (finalTime = time ∧ ∃ child : V, some child ∈ successors (some node) ∧
      nativeIntSetContains after.heap (.reference visited) (layout.label (some child)) = some false ∧
      ∀ row ∈ rows, ∀ candidate,
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ∨
      (candidate = layout.label (some child) ∧
        SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate)) := by
  induction run generalizing index rows with
  | @skip localIndex before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    obtain ⟨nextTyped,visitedFrame,_⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    have rootSeparate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) rootOwned owned (by decide)
    have nextRoots : nextHeap allsources = some (.array rootValues) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result typed advance]
        exact (replaceObject_other _ _ _ _ rootSeparate).trans roots
      | sortedYield mode => cases mode
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have attributeFrame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at attributeFrame
    have skipFrame := fun row => sourceRebuildSemanticPendingDebt_nativeSkip (row := row)
      reads roots typed visitedTyped next guard
    rcases ih current (sourceRebuildNativeNext_semanticGraphReads reads next) rootOwned nextRoots currentPending
      owned nextTyped (visitedFrame.trans visitedTyped) (by simpa only [readAttribute,attributeFrame] using field) with exited | child
    · refine Or.inl ⟨exited.1,?_⟩
      intro row member candidate
      exact (exited.2 row member candidate).trans (skipFrame row candidate)
    · obtain ⟨same,child,member,unvisited,remaining⟩ := child
      refine Or.inr ⟨same,child,member,unvisited,?_⟩
      intro row rowMember candidate
      have old := skipFrame row candidate
      simpa only [old] using remaining row rowMember candidate
  | @child localIndex before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    obtain ⟨nextTyped,visitedFrame,_⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have attributeFrame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at attributeFrame
    have nextField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,attributeFrame] using field
    obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have afterVisited := sourceRebuildDescend_visitedFrame descend visited previous (visitedFrame.trans visitedTyped)
    refine Or.inr ⟨rfl,decoded,member,by simpa only [nativeIntSetContains,afterVisited,label] using guard,?_⟩
    intro row rowMember candidate
    have advance := sourceRebuildSemanticPendingDebt_nativeNext (row := row) reads roots typed visitedTyped next
    have descent := sourceRebuildSemanticPendingDebt_descendFrame (layout := layout) (successors := successors)
      (rootValues := rootValues) (allsources := allsources) current currentPending.owned
      (currentPending.cursors row rowMember) (visitedFrame.trans visitedTyped) nextField descend
    constructor
    · intro debt
      rcases (advance candidate).mp debt with remaining | ⟨_,same,old⟩
      · exact Or.inl ((descent candidate).mpr remaining)
      · exact Or.inr ⟨same.trans label.symm,old⟩
    · rintro (remaining | ⟨_,old⟩)
      · exact (advance candidate).mpr (Or.inl ((descent candidate).mp remaining))
      · exact old
  | @exhausted localIndex before after nextHeap next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have identical : nextHeap = before.heap := by
      cases next with
      | nativeDone => rfl
      | sortedDone mode => cases mode
    refine Or.inl ⟨rfl,?_⟩
    intro row member candidate
    have exitFrame := sourceRebuildSemanticPendingDebt_exitFrame (layout := layout) (successors := successors)
      (rootValues := rootValues) (allsources := allsources) current (currentPending.cursors row member)
      (by simpa only [identical] using visitedTyped) clock candidate
    simpa only [identical] using exitFrame

end LNF.Reducible.DfsD3
