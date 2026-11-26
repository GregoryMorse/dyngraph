module

public import LNF.Reducible.SourceDeletionCandidateHierarchy

public section

/-! Actual source iterator allocation produces current cursor data; subsequent
    yield decoding and candidate hierarchy derive from SAME reads/operations.
    Interleaved legal-history container coverage remains a separate domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceRebuildIterable_existingObjects {before after : Heap} {receiver : Value} {values : List Value}
    (frame : ExistingObjectFrame before after) (read : sourceRebuildIterable before receiver = some values) :
    sourceRebuildIterable after receiver = some values := by
  cases receiver <;> simp [sourceRebuildIterable] at read
  rename_i address
  cases typed : before address <;> simp [typed] at read
  rename_i object
  cases object <;> try simp at read
  all_goals simp [sourceRebuildIterable,frame address _ typed,typed,read]

inductive DeletionCursorDecoding (heap : Heap) (cursor : Value) (label : N → Int) (reverse : Nat) : Prop where
  | native {receiver : Value} {nodes : List N}
      (mode : readSubscript heap cursor (.integer 2) = some (.boolean false))
      (source : readSubscript heap cursor (.integer 0) = some receiver)
      (contents : sourceRebuildIterable heap receiver = some (encodeNodes label nodes)) :
      DeletionCursorDecoding heap cursor label reverse
  | reverseKeys
      (mode : readSubscript heap cursor (.integer 2) = some (.boolean true))
      (source : readSubscript heap cursor (.integer 0) = some (.reference reverse))
      (labels : ReverseNodeLabels heap reverse label) : DeletionCursorDecoding heap cursor label reverse

theorem sourceDeletionIteratorCreate_decoding {before after : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {rootNodes : List N} {candidates : Bool} {cursor : Value}
    (children : ChildMemory before.owners before.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (rootsRead : readAttribute before.heap (.reference layout.tree) "root_succ" = some (.reference roots))
    (rootsTyped : before.heap roots = some (.array (encodeNodes layout.label rootNodes)))
    (reverseLabels : ReverseNodeLabels before.heap reverse layout.label)
    (run : SourceDeletionIteratorCreateRun candidates layout.tree graph reverse vc (layout.label node) before cursor after) :
    DeletionCursorDecoding after.heap cursor layout.label reverse := by
  cases run with
  | native source typed allocate =>
    obtain ⟨nodes,contents⟩ := sourceDeletionIteratorSource_native_contents children graphReads rootRead rootsRead rootsTyped source
    have newTyped := (allocateOwned_new_role allocate).2
    exact .native (by simp [readSubscript,newTyped]) (by simp [readSubscript,newTyped])
      (sourceRebuildIterable_existingObjects (allocateOwned_existingObjects allocate) contents)
  | reverseKeys source typed allocate =>
    have newTyped := (allocateOwned_new_role allocate).2
    have oldObject := allocateOwned_existingObjects allocate _ _ typed
    refine .reverseKeys (by simp [readSubscript,newTyped]) (by simp [readSubscript,newTyped]) ?_
    intro key node read
    exact reverseLabels key node (by simpa only [readSubscript,oldObject] using read)

theorem sourceDeletionCursorNext_decoded {heap after : Heap} {intervals reverse : Nat} {cursor : Value} {node : Int} {label : N → Int}
    (memory : DeletionCursorDecoding heap cursor label reverse)
    (run : SourceDeletionNextRun intervals reverse cursor heap (some node) after) : ∃ decoded, label decoded = node := by
  cases memory with
  | native mode source contents =>
    cases run with
    | native actual nextRead =>
      obtain ⟨decoded,member,equal⟩ := sourceRebuildNativeNext_decoded source contents nextRead
      exact ⟨decoded,equal⟩
    | reverseKeys actual => rw [mode] at actual; cases actual
  | reverseKeys mode source labels =>
    cases run with
    | native actual => rw [mode] at actual; cases actual
    | reverseKeys actual actualSource indexRead nonnegative typed scan advance => exact deletionReverseScan_decoded labels scan

theorem sourceDeletionCreatedNext_decoded {before created : OwnedHeap} {after : Heap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph intervals reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {rootNodes : List N} {candidates : Bool} {cursor : Value} {child : Int}
    (children : ChildMemory before.owners before.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (rootsRead : readAttribute before.heap (.reference layout.tree) "root_succ" = some (.reference roots))
    (rootsTyped : before.heap roots = some (.array (encodeNodes layout.label rootNodes)))
    (reverseLabels : ReverseNodeLabels before.heap reverse layout.label)
    (create : SourceDeletionIteratorCreateRun candidates layout.tree graph reverse vc (layout.label node) before cursor created)
    (next : SourceDeletionNextRun intervals reverse cursor created.heap (some child) after) : ∃ decoded, layout.label decoded = child :=
  sourceDeletionCursorNext_decoded (sourceDeletionIteratorCreate_decoding children graphReads rootRead rootsRead rootsTyped reverseLabels create) next

theorem sourceDeletionNextCandidate_hierarchy [DecidableEq N] {before after : OwnedHeap} {advanced : Heap} {layout : ChildLayout N}
    {parents intervals reverse graph ci vc visited stack frame : Nat} {root node : N} {tree : HybridTree N}
    {cursor : Value} {child : Int} {newFrame : Option Nat}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (cursorMemory : DeletionCursorDecoding before.heap cursor layout.label reverse)
    (cursorOwner : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21))
    (frameOwned : before.owners frame = some privateFrameRole) (stackOwned : before.owners stack = some (.privateStorage 22))
    (next : SourceDeletionNextRun intervals reverse cursor before.heap (some child) advanced)
    (candidate : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame
      (layout.label node) child ⟨advanced,before.owners⟩ newFrame after) :
    ∃ decoded : N, layout.label decoded = child ∧ ∃ result : HybridTree N,
      GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  obtain ⟨decoded,label⟩ := sourceDeletionCursorNext_decoded cursorMemory next
  have treeFrame := sourceDeletionNext_ownedTreeFrame cursorOwner next
  have current := graphHierarchy_afterOwnedTreeFrame memory treeFrame
  have currentRoot := (ownedTreeFrame_attribute treeFrame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
  have history := sourceDeletionNext_history (tree := layout.tree) (children := layout.dictionary) (graph := graph) next
  have candidateRun : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame
      (layout.label node) (layout.label decoded) ⟨advanced,before.owners⟩ newFrame after := by simpa [label] using candidate
  obtain ⟨result,hierarchy,rootAfter⟩ := sourceDeletionCandidate_hierarchy (maintainedHistory_projection storage history) current currentRoot frameOwned stackOwned candidateRun
  exact ⟨decoded,label,result,hierarchy,rootAfter⟩

end LNF.Reducible.DfsD3
