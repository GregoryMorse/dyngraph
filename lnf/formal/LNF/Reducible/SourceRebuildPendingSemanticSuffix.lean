module

public import LNF.Reducible.SourceRebuildSemanticSuffix
public import LNF.Reducible.SourceRebuildPendingLoop

public section

/-! Actual finite scan binds semantic suffix obligations to its actual pushed
    parent cursor and fresh child None tuple. Pending cursor aliasing is allowed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_pendingSuffixOutcome {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    {previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    (finalTime = time + 1 ∧ SourceRebuildPendingStack after stack rows ∧ ∀ candidate,
      ¬ SourceRebuildSuffixDebt before.heap visited (encodeNodes layout.label (successors (some node))) index candidate) ∨
    (finalTime = time ∧ ∃ child : V, ∃ parentTuple childTuple : Nat, ∃ remainingIndex : Int,
      some child ∈ successors (some node) ∧
      SourceRebuildPendingStack after stack (rows ++
        [(parentTuple,layout.label (some node),.reference cursor),(childTuple,layout.label (some child),.none)]) ∧
      after.owners cursor = some (.privateStorage 11) ∧
      after.heap cursor = some (.array [.reference (layout.cell (some node)),.integer remainingIndex]) ∧
      after.heap visited = before.heap visited ∧
      nativeIntSetContains after.heap (.reference visited) (layout.label (some child)) = some false ∧
      ∀ candidate, SourceRebuildSuffixDebt before.heap visited
        (encodeNodes layout.label (successors (some node))) index candidate ↔
        candidate = layout.label (some child) ∨ SourceRebuildSuffixDebt after.heap visited
          (encodeNodes layout.label (successors (some node))) remainingIndex candidate) := by
  induction run generalizing index rows with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    obtain ⟨nextTyped,frame,split⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    have equivalent := sourceRebuildNativeNext_skipDebt
      (values := encodeNodes layout.label (successors (some node))) typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) visitedTyped next guard
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have attributesFrame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at attributesFrame
    rcases ih current (sourceRebuildNativeNext_semanticGraphReads reads next) currentPending owned nextTyped
      (frame.trans visitedTyped) (by simpa only [readAttribute,attributesFrame] using childField) with exited | child
    · refine Or.inl ⟨exited.1,exited.2.1,?_⟩
      intro candidate debt
      exact exited.2.2 candidate ((equivalent candidate).mpr debt)
    · obtain ⟨same,child,parentTuple,childTuple,remainingIndex,member,afterPending,afterOwned,
        afterTyped,afterVisited,unvisited,remaining⟩ := child
      refine Or.inr ⟨same,child,parentTuple,childTuple,remainingIndex,member,afterPending,afterOwned,
        afterTyped,afterVisited.trans frame,unvisited,?_⟩
      intro candidate
      exact (equivalent candidate).symm.trans (remaining candidate)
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
      by simpa only [nativeIntSetContains,afterVisited,label] using guard,?_⟩
    intro candidate
    have reduced := split candidate
    simp only [unvisited,and_true] at reduced
    simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,afterVisited,label] using reduced
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    exact Or.inl ⟨rfl,sourceRebuildPendingStack_exitClock current currentPending clock,
      sourceRebuildNativeNext_exhaustedDebt typed
        (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) next⟩

end LNF.Reducible.DfsD3
