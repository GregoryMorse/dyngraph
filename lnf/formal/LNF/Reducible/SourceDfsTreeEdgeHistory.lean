module

public import LNF.Reducible.SourceDfsTreeNodeOuter

public section

/-! Literal Tree edge core statements derive their maintained history. Default
    real-edge suffix guards and virtual insertion's EARLY return are retained;
    no supplied primitive history, receiver owner/type or after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem treeAddCore_maintainedHistory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | virtualAppend header virtual rootRead append => exact .array (arrayAppend_mutation _ _ _ _ append) (.done _)
  | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have first := arrayRemove_mutation _ _ _ _ erase
    have second := arrayAppend_mutation _ _ _ _ append
    have current := maintainedStorage_array (maintainedStorage_array storage first) second
    obtain ⟨parent, reference, owned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) dictionary parentRead
    rw [reference] at assign
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType assign
    exact .array first (.array second (.otherWrite typed owned MaintainedAuxiliaryRole.parent assign (.done _)))

theorem treeRemoveCore_maintainedHistory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TreeRemoveCoreRun before.heap (.reference tree) source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | virtualSkip header virtual rootRead absent => exact .done _
  | virtualErase header virtual rootRead present erase => exact .array (arrayRemove_mutation _ _ _ _ erase) (.done _)
  | @real rootChildren dictionary h1 h2 finalHeap header nonVirtual rootRead append erase parentRead assign =>
    have first := arrayAppend_mutation _ _ _ _ append
    have second := arrayRemove_mutation _ _ _ _ erase
    have current := maintainedStorage_array (maintainedStorage_array storage first) second
    obtain ⟨parent, reference, owned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) dictionary parentRead
    rw [reference] at assign
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType assign
    exact .array first (.array second (.otherWrite typed owned MaintainedAuxiliaryRole.parent assign (.done _)))

inductive SourceDefaultTreeAddEdgeRun (heap : Heap) (tree : Nat) (source target root : Int) : Heap → Prop where
  | virtualReturn {rootChildren : Value} {after : Heap} (header : TreeAddHeader heap (.reference tree) target root)
      (virtual : source = root) (rootRead : readAttribute heap (.reference tree) "root_succ" = some rootChildren)
      (append : arrayAppend heap rootChildren (.integer target) = some after) :
      SourceDefaultTreeAddEdgeRun heap tree source target root after
  | realReturn {after : Heap} (different : source ≠ root)
      (body : TreeAddCoreRun heap (.reference tree) source target root after)
      (depthFalse : readAttribute after (.reference tree) "use_depth" = some (.boolean false))
      (checkFalse : readAttribute after (.reference tree) "check_validity" = some (.boolean false)) :
      SourceDefaultTreeAddEdgeRun heap tree source target root after

inductive SourceDefaultTreeRemoveEdgeRun (heap : Heap) (tree : Nat) (source target root : Int) : Heap → Prop where
  | returned {after : Heap} (body : TreeRemoveCoreRun heap (.reference tree) source target root after)
      (depthFalse : readAttribute after (.reference tree) "use_depth" = some (.boolean false))
      (checkFalse : readAttribute after (.reference tree) "check_validity" = some (.boolean false)) :
      SourceDefaultTreeRemoveEdgeRun heap tree source target root after

theorem sourceTreeAddEdge_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append => exact treeAddCore_maintainedHistory storage (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact treeAddCore_maintainedHistory storage body

theorem sourceTreeRemoveEdge_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse => exact treeRemoveCore_maintainedHistory storage body

theorem sourceTreeAddEdge_maintained {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceTreeAddEdge_history storage run)

theorem sourceTreeRemoveEdge_maintained {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {source target root : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceTreeRemoveEdge_history storage run)

theorem maintainedBackendHistory_trans {before middle after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (first : MaintainedBackendHistory tree children intervals reverse graph before middle)
    (second : MaintainedBackendHistory tree children intervals reverse graph middle after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction first with
  | done => exact second
  | allocate head tail ih => exact .allocate head (ih second)
  | childStore head tail ih => exact .childStore head (ih second)
  | intervalStore head tail ih => exact .intervalStore head (ih second)
  | array head tail ih => exact .array head (ih second)
  | set head tail ih => exact .set head (ih second)
  | graphStore head tail ih => exact .graphStore head (ih second)
  | graphDelete head tail ih => exact .graphDelete head (ih second)
  | childDelete head tail ih => exact .childDelete head (ih second)
  | intervalDelete head tail ih => exact .intervalDelete head (ih second)
  | otherWrite typed owned allowed head tail ih => exact .otherWrite typed owned allowed head (ih second)
  | otherDelete typed owned allowed head tail ih => exact .otherDelete typed owned allowed head (ih second)

end LNF.Reducible.DfsD3
