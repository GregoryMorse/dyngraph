module

public import LNF.Reducible.SourceCallerParentNil

public section

/-! Actual node/clock parent data before graph allocation. Separation follows
    current constructor-derived roles; no dummy graph or AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTreeAddNode_parentObject {before after : OwnedHeap} {tree children intervals reverse cell parents : Nat}
    {node root : Int} {entries : Int → Option Value} {order : List Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (typed : before.heap parents = some (.dictionary entries order))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.heap parents = some (.dictionary (fun key => if key = node then some (.integer root) else entries key)
      (if entries node = none then order ++ [node] else order)) := by
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := core.fields.attributes
  have owned := treeFieldRegistry_readOwner (role := .parentDictionary) core.fields (by decide) parentRead
  have different : parents ≠ children := storage_roles_separate before.owners parents children _ _ owned
    (childRegistry_dictionaryOwned core.children) (by decide)
  cases run with
  | @add allocated childHeap parentHeap afterHeap rhsRoot appendRoot rootChildren actualParents allocate actualRoot childField childAssign actualParent parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have frame := allocateOwned_existingObjects allocate
    have actualRootRead := (existingObjects_attribute frame treeTyped "virtual_root").trans rootRead
    have rootEqual : rhsRoot = .integer root := Option.some.inj (actualRoot.symm.trans actualRootRead)
    subst rhsRoot
    have actualParentRead := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans
      ((existingObjects_attribute frame treeTyped "pred").trans parentRead)
    have parentEqual : actualParents = parents := Value.reference.inj (Option.some.inj (actualParent.symm.trans actualParentRead))
    subst actualParents
    have current := (dictionaryWrite_addressFrame childAssign different).trans (frame _ _ typed)
    have result := dictionaryWrite_dictionary _ _ _ _ _ _ _ (current.trans typed) parentAssign
    exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ result).trans result

theorem sourceCallerTreeAddNode_parentNil {before after : OwnedHeap} {tree children intervals reverse cell parents : Nat} {node root : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (beforeNil : ParentNilContents before.heap parents root) (different : node ≠ root)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : ParentNilContents after.heap parents root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := beforeNil
  refine ⟨(fun key => if key = node then some (.integer root) else entries key),
    (if entries node = none then order ++ [node] else order),sourceCallerTreeAddNode_parentObject core rootRead parentRead typed run,?_,?_⟩
  · simp [Ne.symm different,anchor]
  · intro key read
    by_cases same : key = node
    · simp [same] at read
    · apply onlyRoot key
      simpa [same] using read

theorem sourceCallerReverseWrite_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {key : Int} {value : Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame owned rfl run)

theorem sourceCallerAddNodeDfs_parentObject {before after : OwnedHeap} {tree children intervals reverse childCell intervalCell parents : Nat}
    {node root : Int} {entries : Int → Option Value} {order : List Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (typed : before.heap parents = some (.dictionary entries order))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    after.heap parents = some (.dictionary (fun key => if key = node then some (.integer root) else entries key)
      (if entries node = none then order ++ [node] else order)) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeType := sourceCallerTreeAddNode_parentObject core rootRead parentRead typed treeNode
    have nodeCore := (sourceCallerTreeAddNode_coreFrame core treeNode).1
    obtain ⟨attributes,attributeOrder,treeTyped⟩ := core.fields.attributes
    have nodeTree := sourceCallerTreeAddNode_attributeFrame treeTyped treeNode
    have nodeParentRead : readAttribute nodeAdded.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeTree] using parentRead
    have owned := treeFieldRegistry_readOwner (role := .parentDictionary) nodeCore.fields (by decide) nodeParentRead
    have edgeCore : BackendStorageCore ⟨edgeHeap,nodeAdded.owners⟩ tree children intervals reverse := by
      cases edge with
      | virtualReturn header virtual rootRead append => exact backendCore_array nodeCore (arrayAppend_mutation _ _ _ _ append)
      | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)
    have edgeType : edgeHeap parents = nodeAdded.heap parents := by
      cases edge with
      | virtualReturn header virtual rootRead append => exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ nodeType
      | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)
    obtain ⟨clock⟩ := edgeCore.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned : (⟨edgeHeap,nodeAdded.owners⟩ : OwnedHeap).owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
    have f1 := nodeClock_intervalStore_treeFrame edgeCore.live intervalOwned interval
    have intervalCore := backendCore_intervalStore edgeCore interval
    have f2 := sourceCallerReverseWrite_treeFrame intervalCore first
    have firstCore := (sourceCallerReverseWrite_coreFrame intervalCore first).1
    have f3 := sourceCallerReverseWrite_treeFrame (before := ⟨firstReverse,intervalled.owners⟩) firstCore second
    have secondCore := (sourceCallerReverseWrite_coreFrame (before := ⟨firstReverse,intervalled.owners⟩) firstCore second).1
    obtain ⟨currentClock⟩ := secondCore.clock
    obtain ⟨slotAddress,reference,slotOwned⟩ := currentClock.cellsOwned augmentedRoot augmentedCell augmentedLookup
    rw [reference] at slot
    have f4 := ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame slotOwned rfl slot)
    have slotCore := backendCore_array (before := ⟨secondReverse,intervalled.owners⟩) secondCore (arraySet_mutation slot)
    have f5 := sourceCallerReverseWrite_treeFrame (before := ⟨slotted,intervalled.owners⟩) slotCore last
    have frame := nodeClock_ownedTreeFrame_trans f1 (nodeClock_ownedTreeFrame_trans f2
      (nodeClock_ownedTreeFrame_trans f3 (nodeClock_ownedTreeFrame_trans f4 f5)))
    exact (frame parents .parentDictionary owned rfl).1.trans (edgeType.trans nodeType)

theorem sourceCallerAddNodeDfs_parentNil {before after : OwnedHeap} {tree children intervals reverse childCell intervalCell parents : Nat} {node root : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (beforeNil : ParentNilContents before.heap parents root) (different : node ≠ root)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) : ParentNilContents after.heap parents root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := beforeNil
  refine ⟨(fun key => if key = node then some (.integer root) else entries key),
    (if entries node = none then order ++ [node] else order),sourceCallerAddNodeDfs_parentObject core rootRead parentRead typed run,?_,?_⟩
  · simp [Ne.symm different,anchor]
  · intro key read
    by_cases same : key = node
    · simp [same] at read
    · apply onlyRoot key
      simpa [same] using read

end LNF.Reducible.DfsD3
