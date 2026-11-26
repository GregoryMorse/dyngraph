module

public import LNF.Reducible.SourceCallerInsertionDfs

public section

/-! First-five reads at every semantic label after actual insertion, including
active calls. BEFORE ordinary reads and caller storage derive current memory;
no AFTER interface is assumed. Native-key inverse coverage remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceInsertionLiteral_semanticRowReads {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {successors : Option V → List (Option V)} {pred : Nat}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    readAttribute after.storage.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary) ∧
    readAttribute after.storage.heap (.reference layout.children.tree) "pred" = some (.reference layout.parent) ∧
    (∃ entries order, after.storage.heap layout.parent = some (.dictionary entries order)) ∧
    (∀ node, readSubscript after.storage.heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) = some (.reference (layout.children.cell node))) ∧
    (∀ node, readSubscript after.storage.heap (.reference layout.intervals) (.integer (layout.children.label node)) = some (.reference (layout.intervalCell node))) := by
  have initial := callerGraphStorage_successors storage
  have joint := maintainedStorage_currentJoint initial rfl graphReads
  have memory := jointBackendStorage_outerMemory joint reads
  cases run with
  | returned visit guard =>
    have frame := sourceVisitedStart_existingObjects visit
    obtain ⟨treeObject, treeTyped⟩ := storage.core.live _ _ storage.core.fields.owned
    obtain ⟨childEntries, childOrder, childTyped⟩ := memory.hierarchy.hierarchy.children.dictionaryTyped
    obtain ⟨intervalStorage⟩ := memory.events.storage
    have intervalTyped := intervalStorage.intervalHeap
    have intervalAddress := Value.reference.inj intervalStorage.intervalReference
    refine ⟨(existingObjects_attribute frame treeTyped "succ").trans reads.childField,
      (existingObjects_attribute frame treeTyped "pred").trans reads.parentField, ?_, ?_, ?_⟩
    · obtain ⟨entries,order,typed⟩ := reads.parentTyped
      exact ⟨entries,order,(frame _ _ typed).trans typed⟩
    · intro node
      exact (existingObjects_subscript frame childTyped _).trans (reads.childCells node)
    · intro node
      have typed : before.heap layout.intervals = some (.dictionary intervalStorage.intervalEntries intervalStorage.intervalOrder) := by
        simpa only [← intervalAddress,loopClockLayout] using intervalTyped
      exact (existingObjects_subscript frame typed _).trans (reads.intervalCells node)
  | active startup call =>
    obtain ⟨startNode,callee,different,parent,initialFalse,forward,notOld⟩ :=
      sourceOuterStart_jungle_projection memory parents pre post startup
    obtain ⟨state,slots,same,current,empty,targetFrame⟩ :=
      sourceLiteralHybridCall_projection callee different parent initialFalse call
    rw [← same]
    exact ⟨current.hierarchy.hierarchy.children.fieldRead,current.hierarchy.hierarchy.parentField,
      current.hierarchy.parentTyped,current.hierarchy.hierarchy.children.cellRead,
      by simpa only [loopClockLayout] using current.clock.events.cellRead⟩

theorem sourceCallerInsertionDfsRun_endpointRows {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    readAttribute after.heap (.reference tree) "succ" = some (.reference children) ∧
    (∃ parent, readAttribute after.heap (.reference tree) "pred" = some (.reference parent) ∧
      ∃ entries order, after.heap parent = some (.dictionary entries order)) ∧
    (∀ key ∈ [source,target], (∃ cell, readSubscript after.heap (.reference children) (.integer key) = some (.reference cell)) ∧
      (∃ cell, readSubscript after.heap (.reference intervals) (.integer key) = some (.reference cell))) := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    obtain ⟨childField,parentField,parentTyped,childRows,intervalRows⟩ :=
      sourceInsertionLiteral_semanticRowReads shaped graphReads reads parents pre post actual
    refine ⟨by simpa only [treeAddress,childAddress] using childField,
      ⟨layout.parent,by simpa only [treeAddress] using parentField,parentTyped⟩,?_⟩
    intro key member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨⟨layout.children.cell (some x),by simpa only [childAddress,sourceLabel] using childRows (some x)⟩,
        ⟨layout.intervalCell (some x),by simpa only [intervalAddress,sourceLabel] using intervalRows (some x)⟩⟩
    · exact ⟨⟨layout.children.cell (some y),by simpa only [childAddress,targetLabel] using childRows (some y)⟩,
        ⟨layout.intervalCell (some y),by simpa only [intervalAddress,targetLabel] using intervalRows (some y)⟩⟩

theorem sourceInsertionLiteral_graphDomainRows {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {successors : Option V → List (Option V)} {pred : Nat}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (labels : ∀ key : Int, key = 0 ∨ readSubscript before.heap (.reference layout.graph) (.integer key) ≠ none →
      ∃ node, layout.children.label node = key)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    ∀ key : Int, key = 0 ∨ readSubscript after.storage.heap (.reference layout.graph) (.integer key) ≠ none →
      (∃ cell, readSubscript after.storage.heap (.reference layout.children.dictionary) (.integer key) = some (.reference cell)) ∧
      (∃ cell, readSubscript after.storage.heap (.reference layout.intervals) (.integer key) = some (.reference cell)) := by
  have rows := sourceInsertionLiteral_semanticRowReads storage graphReads reads parents pre post run
  have initial := callerGraphStorage_successors storage
  have joint := maintainedStorage_currentJoint initial rfl graphReads
  have memory := jointBackendStorage_outerMemory joint reads
  have frame := sourceInsertionLiteral_graphFrame initial memory parents pre post run
  have graphFrame := (frame _ _ storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  obtain ⟨entries,order,typed⟩ := storage.successors.typed
  intro key member
  have beforeMember : key = 0 ∨ readSubscript before.heap (.reference layout.graph) (.integer key) ≠ none := by
    simpa only [readSubscript,graphFrame] using member
  obtain ⟨node,label⟩ := labels key beforeMember
  exact ⟨⟨layout.children.cell node,by simpa only [label] using rows.2.2.2.1 node⟩,
    ⟨layout.intervalCell node,by simpa only [label] using rows.2.2.2.2 node⟩⟩
end LNF.Reducible.DfsD3
