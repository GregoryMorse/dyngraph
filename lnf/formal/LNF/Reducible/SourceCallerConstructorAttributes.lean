module

public import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Exact caller constructor Tree attributes. init/root precedes graph
    allocation; direct literal mutation frames require no dummy graph.
    All pointer/flag/absent field observations are constructor outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTreeAddNode_attributeFrame {before after : OwnedHeap} {tree children cell : Nat} {node : Int}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : after.heap tree = before.heap tree := by
  cases run with
  | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have first := allocateOwned_existingObjects allocate _ _ typed
    have second := dictionaryMutation_attributeObjectFrame (first.trans typed) (dictionaryWrite_dictionaryMutation childAssign)
    have third := dictionaryMutation_attributeObjectFrame (second.trans (first.trans typed)) (dictionaryWrite_dictionaryMutation parentAssign)
    have fourth := arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (third.trans (second.trans (first.trans typed)))
    exact fourth.trans (third.trans (second.trans first))

theorem sourceCallerAddNodeDfs_attributeFrame {before after : OwnedHeap} {tree children intervals reverse childCell intervalCell : Nat} {node : Int}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) : after.heap tree = before.heap tree := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeFrame := sourceCallerTreeAddNode_attributeFrame typed treeNode
    have edgeFrame : edgeHeap tree = nodeAdded.heap tree := by
      cases edge with
      | virtualReturn header virtual rootRead append =>
        exact arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (nodeFrame.trans typed)
      | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)
    have clockFrame := ownedArrayStore_attributeObjectFrame (edgeFrame.trans (nodeFrame.trans typed)) interval
    have firstFrame := dictionaryMutation_attributeObjectFrame (clockFrame.trans (edgeFrame.trans (nodeFrame.trans typed))) (dictionaryWrite_dictionaryMutation first)
    have secondFrame := dictionaryMutation_attributeObjectFrame (firstFrame.trans (clockFrame.trans (edgeFrame.trans (nodeFrame.trans typed)))) (dictionaryWrite_dictionaryMutation second)
    have slotFrame := arrayMutation_attributes _ _ (arraySet_mutation slot) _ _ _ (secondFrame.trans (firstFrame.trans (clockFrame.trans (edgeFrame.trans (nodeFrame.trans typed)))))
    have lastFrame := dictionaryMutation_attributeObjectFrame (slotFrame.trans (secondFrame.trans (firstFrame.trans (clockFrame.trans (edgeFrame.trans (nodeFrame.trans typed)))))) (dictionaryWrite_dictionaryMutation last)
    exact lastFrame.trans (slotFrame.trans (secondFrame.trans (firstFrame.trans (clockFrame.trans (edgeFrame.trans nodeFrame)))))

theorem sourceCallerInitDfsTupleRun_attributes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) order) := by
  cases run with
  | initializeRun init allocate =>
    obtain ⟨order,typed⟩ := sourceInitDfs_attributes init
    exact ⟨order,(allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

theorem sourceCallerInitDfsRootRun_attributes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) order) := by
  cases run with
  | root init operands addRoot =>
    obtain ⟨order,typed⟩ := sourceCallerInitDfsTupleRun_attributes init
    exact ⟨order,(sourceCallerAddNodeDfs_attributeFrame typed addRoot).trans typed⟩

theorem sourceCallerRootGraphRun_attributeFrame {before after : OwnedHeap} {tree dictionary cell : Nat} {root : Int}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceCallerRootGraphRun root dictionary cell before after) : after.heap tree = before.heap tree := by
  cases run with
  | construct set dictionary =>
    have first := allocateOwned_existingObjects set _ _ typed
    exact (allocateOwned_existingObjects dictionary _ _ (first.trans typed)).trans first

theorem sourceRedSeqStateRun_attributes {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) :
    ∃ order, after.heap layout.dfs.tree = some (.attributes (constructorAttributes layout.dfs 0 false false) order) := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨order,typed⟩ := sourceCallerInitDfsRootRun_attributes dfs
    have rooted := sourceCallerInitDfsRootRun_result live dfs
    have lnfFrame := (sourceLnfInitRootRun_privateMemory rooted.1.live lnf).objects _ _ typed
    have succFrame := sourceCallerRootGraphRun_attributeFrame (lnfFrame.trans typed) successors
    have predFrame := sourceCallerRootGraphRun_attributeFrame (succFrame.trans (lnfFrame.trans typed)) predecessors
    exact ⟨order,(allocateOwned_existingObjects returnTuple _ _ (predFrame.trans (succFrame.trans (lnfFrame.trans typed)))).trans
      (predFrame.trans (succFrame.trans (lnfFrame.trans typed)))⟩

end LNF.Reducible.DfsD3
