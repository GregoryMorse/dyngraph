module

public import LNF.Reducible.SourceDeletionFrameControlReads

public section

/-! Complete pending control labels, including the actual LCA-derived r store.
    All current representations are BEFORE inputs or produced source effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDeletionPending_controlReads [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc ci frame : Nat} {root source : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N} {target time : Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (frameOwned : before.owners frame = some privateFrameRole)
    (controls : FrameControlReads layout.label before.heap frame)
    (reads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceDeletionPendingRun layout.tree layout.dictionary intervals reverse pred vc ci frame (layout.label source) target time before after) :
    FrameControlReads layout.label after.heap frame := by
  cases run with
  | none => exact controls
  | different read clear triggerRead unequal => exact frameControlReads_stringWrite controls (by simp) clear
  | lastChild read clear triggerRead empty highWrite =>
    have current := frameControlReads_stringWrite controls (by simp) clear
    obtain ⟨entries,order,typed⟩ := frameControlReads_typed current
    exact frameControlReads_objectFrame current (arrayMutation_attributes _ _ (arraySet_mutation highWrite) _ _ _ typed)
  | @locate cleared triggerHeap afterHeap selected child nextTrigger nextRoot oldRoot length read clear triggerRead nonempty positive oldRootRead selector storeTrigger storeRoot =>
    have currentControls := frameControlReads_stringWrite controls (by simp) clear
    obtain ⟨previousRoot,encodedRoot⟩ := frameControlReads_optional currentControls (Or.inr rfl) oldRootRead
    rw [encodedRoot] at selector
    have first := privateFrameWrite_ownedTreeFrame frameOwned clear
    have current := graphHierarchy_afterOwnedTreeFrame memory first
    have currentRoot := (ownedTreeFrame_attribute first memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have currentReads := graphInputReads_stringKeyWrite reads clear
    have currentVc := (stringKeyWrite_setObjectFrame vcTyped clear).trans vcTyped
    have effect := deletionEffect_privateWrite (tree := layout.tree) (children := layout.dictionary) (intervals := intervals) (reverse := reverse) (graph := graph) frameOwned clear
    have currentStorage := deletionEffect_storage storage effect
    obtain ⟨selectedNode,selectedRoot,belongs,triggerLabel,rootLabel,result,hierarchy,finalRoot⟩ := sourceLocateNextTrigger_controlLabels currentStorage current currentRoot currentReads currentVc real selector
    obtain ⟨entries,order,typed⟩ := frameControlReads_typed currentControls
    have history := sourceLocateNextTrigger_maintainedHistory currentStorage selector
    have selectedControls := frameControlReads_objectFrame currentControls (primitiveHistory_attributeObjects typed history)
    have storedTrigger := frameControlReads_stringWrite selectedControls (fun _ => ⟨some selectedNode,by simp [sourceNodeValue,triggerLabel]⟩) storeTrigger
    exact frameControlReads_stringWrite storedTrigger (fun _ => ⟨some selectedRoot,by simp [sourceNodeValue,rootLabel]⟩) storeRoot

end LNF.Reducible.DfsD3
