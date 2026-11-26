module

public import LNF.Reducible.SourceRebuildSemanticRowTransitions

public section

/-! Actual real and virtual-root scans preserve semantic row shape. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_semanticPendingRows {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor allsources : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    {rootValues : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildSemanticPendingRows after layout allsources finalRows := by
  induction run generalizing index rows with
  | @skip localIndex before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    have currentCursor := sourceRebuildNativeNext_cursorContents typed next
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) rootOwned owned (by decide)
    have nextRoots : nextHeap allsources = some (.array rootValues) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result typed advance]
        exact (replaceObject_other _ _ _ _ separate).trans roots
      | sortedYield mode => cases mode
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current (sourceRebuildNativeNext_semanticGraphReads reads next) rootOwned nextRoots
      currentPending currentSemantic owned currentCursor (by simpa only [readAttribute,frame] using field)
  | @child localIndex before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    have currentCursor := sourceRebuildNativeNext_cursorContents typed next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have semanticRun : SourceRebuildDescendRun tree children stack (layout.label (some node))
        (layout.label (some decoded)) (.reference cursor) ⟨nextHeap,before.owners⟩ after := by
      simpa only [label] using descend
    obtain ⟨parentTuple,childTuple,afterPending,afterSemantic⟩ := sourceRebuildSemanticPendingRows_descend (parent := some node) (child := some decoded)
      current currentPending currentSemantic owned currentCursor
      (by simpa only [readAttribute,frame] using field) semanticRun
    exact ⟨_,afterPending,afterSemantic⟩
  | @exhausted localIndex before after nextHeap next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    exact ⟨rows,sourceRebuildPendingStack_exitClock current currentPending clock,
      sourceRebuildSemanticPendingRows_exitClock current currentSemantic clock⟩

theorem sourceRebuildRootScan_semanticPendingRows {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor allsources : Nat}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    {rootValues : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer index]))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label none) time (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildSemanticPendingRows after layout allsources finalRows := by
  induction run generalizing index rows with
  | @skip localIndex before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    have currentCursor := sourceRebuildNativeNext_cursorContents typed next
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) rootOwned owned (by decide)
    have nextRoots : nextHeap allsources = some (.array rootValues) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result typed advance]
        exact (replaceObject_other _ _ _ _ separate).trans roots
      | sortedYield mode => cases mode
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current (sourceRebuildNativeNext_semanticGraphReads reads next) rootOwned nextRoots
      currentPending currentSemantic owned currentCursor (by simpa only [readAttribute,frame] using field)
  | @child localIndex before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    have currentCursor := sourceRebuildNativeNext_cursorContents typed next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    obtain ⟨decoded,label,member⟩ := sourceRebuildRootNext_realMember roots real typed next
    have semanticRun : SourceRebuildDescendRun tree children stack (layout.label none)
        (layout.label (some decoded)) (.reference cursor) ⟨nextHeap,before.owners⟩ after := by
      simpa only [label] using descend
    obtain ⟨parentTuple,childTuple,afterPending,afterSemantic⟩ := sourceRebuildSemanticPendingRows_descend (parent := none) (child := some decoded)
      current currentPending currentSemantic owned currentCursor
      (by simpa only [readAttribute,frame] using field) semanticRun
    exact ⟨_,afterPending,afterSemantic⟩
  | @exhausted localIndex before after nextHeap next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending owned typed next
    have currentSemantic := sourceRebuildSemanticPendingRows_nativeNext semantic typed next
    exact ⟨rows,sourceRebuildPendingStack_exitClock current currentPending clock,
      sourceRebuildSemanticPendingRows_exitClock current currentSemantic clock⟩

private theorem pendingRows_unique {state : OwnedHeap} {left right : List RebuildPendingRow}
    (leftTyped : ∀ row ∈ left, state.heap row.1 = some (.array [.integer row.2.1,row.2.2]))
    (rightTyped : ∀ row ∈ right, state.heap row.1 = some (.array [.integer row.2.1,row.2.2]))
    (contents : (left.map fun row => Value.reference row.1) = (right.map fun row => Value.reference row.1)) :
    left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons head tail => simp at contents
  | cons head tail ih =>
    cases right with
    | nil => simp at contents
    | cons other rest =>
      simp only [List.map_cons] at contents
      obtain ⟨addressEqual,tailEqual⟩ := List.cons.inj contents
      have address : head.1 = other.1 := Value.reference.inj addressEqual
      have first := leftTyped head (by simp)
      have second := rightTyped other (by simp)
      rw [← address] at second
      have payload := List.cons.inj (Object.array.inj (Option.some.inj (first.symm.trans second)))
      have label : head.2.1 = other.2.1 := Value.integer.inj payload.1
      have pre : head.2.2 = other.2.2 := (List.cons.inj payload.2).1
      have rowEqual : head = other := Prod.ext address (Prod.ext label pre)
      have tails := ih (fun row member => leftTyped row (by simp [member]))
        (fun row member => rightTyped row (by simp [member])) tailEqual
      rw [rowEqual,tails]

theorem sourceRebuildPendingStack_rowsUnique {state : OwnedHeap} {stack : Nat}
    {left right : List RebuildPendingRow}
    (first : SourceRebuildPendingStack state stack left)
    (second : SourceRebuildPendingStack state stack right) : left = right := by
  exact pendingRows_unique (fun row member => (first.tuples row member).2)
    (fun row member => (second.tuples row member).2)
    (Object.array.inj (Option.some.inj (first.contents.symm.trans second.contents)))

end LNF.Reducible.DfsD3
