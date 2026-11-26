module

public import LNF.Reducible.SourceRebuildSemanticPendingScan

public section

/-! Actual finite scan binds semantic suffix obligations to its actual pushed
    parent cursor and fresh child None tuple. Pending cursor aliasing is allowed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_pendingDebtState {V : Type u}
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
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    (finalTime = time + 1 ∧ SourceRebuildPendingStack after stack rows ∧ (∀ candidate,
      ¬ SourceRebuildSuffixDebt before.heap visited (encodeNodes layout.label (successors (some node))) index candidate) ∧
      ∀ row ∈ rows, ∀ candidate,
        SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
        SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate) ∨
    (finalTime = time ∧ ∃ child : V, ∃ parentTuple childTuple : Nat, ∃ remainingIndex : Int,
      some child ∈ successors (some node) ∧
      SourceRebuildPendingStack after stack (rows ++
        [(parentTuple,layout.label (some node),.reference cursor),(childTuple,layout.label (some child),.none)]) ∧
      after.owners cursor = some (.privateStorage 11) ∧
      after.heap cursor = some (.array [.reference (layout.cell (some node)),.integer remainingIndex]) ∧
      after.heap visited = before.heap visited ∧
      nativeIntSetContains after.heap (.reference visited) (layout.label (some child)) = some false ∧
      (∀ candidate, SourceRebuildSuffixDebt before.heap visited
        (encodeNodes layout.label (successors (some node))) index candidate ↔
        candidate = layout.label (some child) ∨ SourceRebuildSuffixDebt after.heap visited
          (encodeNodes layout.label (successors (some node))) remainingIndex candidate) ∧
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
    obtain ⟨nextTyped,frame,split⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    have equivalent := sourceRebuildNativeNext_skipDebt
      (values := encodeNodes layout.label (successors (some node))) typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) visitedTyped next guard
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) rootOwned owned (by decide)
    have nextRoots : nextHeap allsources = some (.array rootValues) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result typed advance]
        exact (replaceObject_other _ _ _ _ separate).trans roots
      | sortedYield mode => cases mode
    have saved := fun row => sourceRebuildSemanticPendingDebt_nativeSkip (row := row)
      reads roots typed visitedTyped next guard
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have attributesFrame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at attributesFrame
    rcases ih current (sourceRebuildNativeNext_semanticGraphReads reads next) rootOwned nextRoots currentPending owned nextTyped
      (frame.trans visitedTyped) (by simpa only [readAttribute,attributesFrame] using childField) with exited | child
    · refine Or.inl ⟨exited.1,exited.2.1,?_,?_⟩
      · intro candidate debt
        exact exited.2.2.1 candidate ((equivalent candidate).mpr debt)
      · intro row member candidate
        exact (exited.2.2.2 row member candidate).trans (saved row candidate)
    · obtain ⟨same,child,parentTuple,childTuple,remainingIndex,member,afterPending,afterOwned,
        afterTyped,afterVisited,unvisited,remaining,savedPartition⟩ := child
      refine Or.inr ⟨same,child,parentTuple,childTuple,remainingIndex,member,afterPending,afterOwned,
        afterTyped,afterVisited.trans frame,unvisited,?_,?_⟩
      · intro candidate
        exact (equivalent candidate).symm.trans (remaining candidate)
      · intro row member candidate
        simpa only [saved row candidate] using savedPartition row member candidate
  | @child localIndex before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    obtain ⟨nextTyped,frame,split⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have attributesFrame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at attributesFrame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,attributesFrame] using childField
    have currentCursor : SourceRebuildPendingCursor ⟨nextHeap,before.owners⟩ (.reference cursor) :=
      Or.inr ⟨cursor,.reference (layout.cell (some node)),index + 1,rfl,owned,nextTyped⟩
    obtain ⟨parentTuple,childTuple,afterPending⟩ := sourceRebuildPendingStack_descend
      current currentPending currentCursor currentField descend
    obtain ⟨afterOwned,afterTyped⟩ := sourceRebuildDescend_privateCursor current currentPending.owned
      owned nextTyped currentField descend
    have afterVisited := sourceRebuildDescend_visitedFrame descend visited previous (frame.trans visitedTyped)
    obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have unvisited : nativeIntSetContains before.heap (.reference visited) child = some false := by
      simpa only [nativeIntSetContains,frame] using guard
    refine Or.inr ⟨rfl,decoded,parentTuple,childTuple,index + 1,member,
      by simpa only [label] using afterPending,afterOwned,afterTyped,afterVisited.trans frame,
      by simpa only [nativeIntSetContains,afterVisited,label] using guard,?_,?_⟩
    · intro candidate
      have reduced := split candidate
      simp only [unvisited,and_true] at reduced
      simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,afterVisited,label] using reduced
    · intro row member candidate
      have advance := sourceRebuildSemanticPendingDebt_nativeNext (row := row) reads roots typed visitedTyped next
      have saved := sourceRebuildSemanticPendingDebt_descendFrame (layout := layout) (successors := successors)
        (rootValues := rootValues) (allsources := allsources) current currentPending.owned
        (currentPending.cursors row member) (frame.trans visitedTyped) currentField descend
      constructor
      · intro debt
        rcases (advance candidate).mp debt with remaining | ⟨_,same,old⟩
        · exact Or.inl ((saved candidate).mpr remaining)
        · exact Or.inr ⟨same.trans label.symm,old⟩
      · rintro (remaining | ⟨_,old⟩)
        · exact (advance candidate).mpr (Or.inl ((saved candidate).mp remaining))
        · exact old
  | @exhausted localIndex before after nextHeap next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    refine Or.inl ⟨rfl,sourceRebuildPendingStack_exitClock current currentPending clock,
      sourceRebuildNativeNext_exhaustedDebt typed
        (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) next,?_⟩
    have identical : nextHeap = before.heap := by
      cases next with
      | nativeDone => rfl
      | sortedDone mode => cases mode
    intro row member candidate
    have saved := sourceRebuildSemanticPendingDebt_exitFrame (layout := layout) (successors := successors)
      (rootValues := rootValues) (allsources := allsources) current (currentPending.cursors row member)
      (by simpa only [identical] using visitedTyped) clock candidate
    simpa only [identical] using saved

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

private theorem noneDebt {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues : List Value} {state : OwnedHeap} {allsources visited tuple : Nat} {node : Option V} :
    ∀ candidate, SourceRebuildSemanticPendingDebt state layout successors rootValues allsources visited
      (tuple,layout.label node,.none) candidate ↔
      candidate = layout.label node ∧ nativeIntSetContains state.heap (.reference visited) candidate = some false := by
  intro candidate
  constructor
  · rintro ⟨semanticNode,label,none | ⟨address,index,equal,owned,typed,debt⟩⟩
    · exact none.2
    · cases equal
  · intro debt
    exact ⟨node,rfl,Or.inl ⟨rfl,debt⟩⟩

theorem sourceRebuildScan_pendingDebtConservation {V : Type u}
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
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      ((finalTime = time + 1 ∧ finalRows = rows) ∨
        (finalTime = time ∧ ∃ child : V, ∃ parentTuple childTuple : Nat,
          some child ∈ successors (some node) ∧ finalRows = rows ++
            [(parentTuple,layout.label (some node),.reference cursor),(childTuple,layout.label (some child),.none)])) ∧
      ∀ candidate,
        ((∃ row ∈ rows, SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate) ∨
          SourceRebuildSuffixDebt before.heap visited (encodeNodes layout.label (successors (some node))) index candidate) ↔
        ∃ row ∈ finalRows, SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate := by
  rcases sourceRebuildScan_pendingDebtState storage reads rootOwned roots pending owned typed visitedTyped field run with exited | child
  · obtain ⟨same,afterPending,noSuffix,saved⟩ := exited
    refine ⟨rows,afterPending,Or.inl ⟨same,rfl⟩,?_⟩
    intro candidate
    constructor
    · rintro (⟨row,member,debt⟩ | suffix)
      · exact ⟨row,member,(saved row member candidate).mpr debt⟩
      · exact False.elim (noSuffix candidate suffix)
    · rintro ⟨row,member,debt⟩
      exact Or.inl ⟨row,member,(saved row member candidate).mp debt⟩
  · obtain ⟨same,child,parentTuple,childTuple,remainingIndex,member,afterPending,afterOwned,
      afterTyped,afterVisited,unvisited,suffix,saved⟩ := child
    let parentRow : RebuildPendingRow := (parentTuple,layout.label (some node),.reference cursor)
    let childRow : RebuildPendingRow := (childTuple,layout.label (some child),.none)
    have parentDebt := cursorDebt (layout := layout) (successors := successors) (rootValues := rootValues)
      (allsources := allsources) (visited := visited) (tuple := parentTuple) (node := some node) afterOwned afterTyped
    have childDebt := noneDebt (layout := layout) (successors := successors) (rootValues := rootValues)
      (state := after) (allsources := allsources) (visited := visited) (tuple := childTuple) (node := some child)
    refine ⟨rows ++ [parentRow,childRow],afterPending,Or.inr ⟨same,child,parentTuple,childTuple,member,rfl⟩,?_⟩
    intro candidate
    have childMember : childRow ∈ rows ++ [parentRow,childRow] := by simp
    have parentMember : parentRow ∈ rows ++ [parentRow,childRow] := by simp
    constructor
    · rintro (⟨row,rowMember,debt⟩ | debt)
      · rcases (saved row rowMember candidate).mp debt with remaining | ⟨equal,_⟩
        · exact ⟨row,by simp [rowMember],remaining⟩
        · exact ⟨childRow,childMember,(childDebt candidate).mpr ⟨equal,by simpa only [equal] using unvisited⟩⟩
      · rcases (suffix candidate).mp debt with equal | remaining
        · exact ⟨childRow,childMember,(childDebt candidate).mpr ⟨equal,by simpa only [equal] using unvisited⟩⟩
        · exact ⟨parentRow,parentMember,(parentDebt candidate).mpr remaining⟩
    · rintro ⟨row,rowMember,debt⟩
      rw [List.mem_append,List.mem_cons,List.mem_singleton] at rowMember
      rcases rowMember with oldMember | equal | equal
      · exact Or.inl ⟨row,oldMember,(saved row oldMember candidate).mpr (Or.inl debt)⟩
      · subst row
        exact Or.inr ((suffix candidate).mpr (Or.inr ((parentDebt candidate).mp debt)))
      · subst row
        exact Or.inr ((suffix candidate).mpr (Or.inl ((childDebt candidate).mp debt).1))

end LNF.Reducible.DfsD3
