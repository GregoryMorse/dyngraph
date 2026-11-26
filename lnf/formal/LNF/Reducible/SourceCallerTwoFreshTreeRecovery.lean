module

public import LNF.Reducible.SourceCallerPresentTreeCleanup

public section

/-! SAME two actual caller bodies recover original default Tree data. The
    current a-before-b root-child/root-edge order is retained through restore. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem list_first_append_erase {A : Type} [BEq A] [LawfulBEq A] {values : List A} {one two : A}
    (absent : one ∉ values) : ((values ++ [one]) ++ [two]).erase one = values ++ [two] := by
  induction values with
  | nil => simp
  | cons key rest ih =>
    have different : key ≠ one := by intro same; exact absent (by simp [same])
    have tailAbsent : one ∉ rest := fun member => absent (List.mem_cons_of_mem _ member)
    simpa [different] using ih tailAbsent

theorem sourceCallerTwoFreshReject_treeData {before first added inserted withdrawn cleaned after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload}
    {one two root source target : Int} {parents roots : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (memory : SourceJointCallerMemory before layout)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (differentNodes : one ≠ two)
    (childAbsentOne : childData one = none) (childAbsentTwo : childData two = none)
    (parentAbsentOne : parentData one = none) (parentAbsentTwo : parentData two = none)
    (childOrderAbsentOne : one ∉ childOrder) (childOrderAbsentTwo : two ∉ childOrder)
    (parentOrderAbsentOne : one ∉ parentOrder) (parentOrderAbsentTwo : two ∉ parentOrder)
    (rootData : childData root = some rootValues)
    (rootChildAbsentOne : Value.integer one ∉ rootValues) (rootChildAbsentTwo : Value.integer two ∉ rootValues)
    (rootEdgeAbsentOne : Value.integer one ∉ rootsValues) (rootEdgeAbsentTwo : Value.integer two ∉ rootsValues)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) :
    SourceJointCallerMemory after layout ∧ SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder ∧
    after.heap parents = before.heap parents ∧ after.heap roots = before.heap roots ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have firstData := sourceCallerInsertionRegisterRun_treeData memory treeTyped rootRead parentRead rootsRead parentTyped rootsTyped
    childrenView childAbsentOne parentAbsentOne rootData firstAdd
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstAdd
  have firstTyped : ∃ entries order, first.heap layout.dfs.tree = some (.attributes entries order) := by
    obtain ⟨entries,order,typed⟩ := treeTyped; exact ⟨entries,order,firstData.2.2.2.trans typed⟩
  have firstRoot : readAttribute first.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by simpa only [readAttribute,firstData.2.2.2] using rootRead
  have firstParent : readAttribute first.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by simpa only [readAttribute,firstData.2.2.2] using parentRead
  have firstRoots : readAttribute first.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by simpa only [readAttribute,firstData.2.2.2] using rootsRead
  have oneNotRoot : one ≠ root := by intro same; rw [same,rootData] at childAbsentOne; cases childAbsentOne
  have twoNotRoot : two ≠ root := by intro same; rw [same,rootData] at childAbsentTwo; cases childAbsentTwo
  let firstChildren := snapshotListDataSet (snapshotListDataSet childData one []) root (rootValues ++ [Value.integer one])
  have firstAbsent : firstChildren two = none := by simp [firstChildren,snapshotListDataSet,twoNotRoot,Ne.symm differentNodes,childAbsentTwo]
  have firstParentAbsent : (fun key => if key = one then some (Value.integer root) else parentData key) two = none := by simp [Ne.symm differentNodes,parentAbsentTwo]
  have firstRootData : firstChildren root = some (rootValues ++ [Value.integer one]) := by simp [firstChildren,snapshotListDataSet]
  have secondData := sourceCallerInsertionRegisterRun_treeData firstMemory firstTyped firstRoot firstParent firstRoots firstData.2.1
    firstData.2.2.1 firstData.1 firstAbsent firstParentAbsent firstRootData secondAdd
  have addedMemory := sourceCallerInsertionRegisterRun_memory firstMemory secondAdd
  let doubleChildren := snapshotListDataSet (snapshotListDataSet firstChildren two []) root ((rootValues ++ [Value.integer one]) ++ [Value.integer two])
  let doubleParents := fun key => if key = two then some (Value.integer root) else if key = one then some (.integer root) else parentData key
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  have childSame := nodeTree_dictionaryLists_unique reads.childrenData secondData.1
  have restoredChildren : SnapshotDictionaryLists withdrawn.heap layout.dfs.successors doubleChildren ((childOrder ++ [one]) ++ [two]) := by
    simpa only [childSame.1,childSame.2] using restored.2.1.childrenData
  have addedTree : added.heap layout.dfs.tree = before.heap layout.dfs.tree := secondData.2.2.2.trans firstData.2.2.2
  have treeSame : withdrawn.heap layout.dfs.tree = before.heap layout.dfs.tree := restored.2.2.1.trans addedTree
  have withdrawnRoot : readAttribute withdrawn.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by simpa only [readAttribute,treeSame] using rootRead
  have withdrawnParent : readAttribute withdrawn.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by simpa only [readAttribute,treeSame] using parentRead
  have withdrawnRoots : readAttribute withdrawn.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by simpa only [readAttribute,treeSame] using rootsRead
  have parentAtAdd : readAttribute added.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by simpa only [readAttribute,addedTree] using parentRead
  have rootsAtAdd : readAttribute added.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by simpa only [readAttribute,addedTree] using rootsRead
  obtain ⟨capturedParent,capturedParentRead,capturedParentTyped⟩ := reads.parentsData
  have parentEqual : capturedParent = parents := Value.reference.inj (Option.some.inj (capturedParentRead.symm.trans parentAtAdd))
  subst capturedParent
  have parentSame := Object.dictionary.inj (Option.some.inj (capturedParentTyped.symm.trans secondData.2.1))
  obtain ⟨restoredParent,restoredParentRead,restoredParentTyped⟩ := restored.2.1.parentsData
  have restoredParentEqual : restoredParent = parents := Value.reference.inj (Option.some.inj (restoredParentRead.symm.trans withdrawnParent))
  subst restoredParent
  have withdrawnParentData : withdrawn.heap parents = some (.dictionary doubleParents ((parentOrder ++ [one]) ++ [two])) := by
    simpa only [parentSame.1,parentSame.2] using restoredParentTyped
  obtain ⟨capturedRoots,capturedRootsRead,capturedRootsTyped⟩ := reads.rootsData
  have rootsEqual : capturedRoots = roots := Value.reference.inj (Option.some.inj (capturedRootsRead.symm.trans rootsAtAdd))
  subst capturedRoots
  have rootsSame := Object.array.inj (Option.some.inj (capturedRootsTyped.symm.trans secondData.2.2.1))
  obtain ⟨restoredRoots,restoredRootsRead,restoredRootsTyped⟩ := restored.2.1.rootsData
  have restoredRootsEqual : restoredRoots = roots := Value.reference.inj (Option.some.inj (restoredRootsRead.symm.trans withdrawnRoots))
  subst restoredRoots
  have withdrawnRootsData : withdrawn.heap roots = some (.array ((rootsValues ++ [Value.integer one]) ++ [Value.integer two])) := by
    simpa only [rootsSame] using restoredRootsTyped
  have doubleRoot : doubleChildren root = some ((rootValues ++ [Value.integer one]) ++ [Value.integer two]) := by simp [doubleChildren,snapshotListDataSet]
  have firstRemoved := sourceCallerInsertionCleanupRun_presentTreeData restored.1 restored.2.1.treeTyped withdrawnRoot withdrawnParent withdrawnRoots
    withdrawnParentData withdrawnRootsData restoredChildren oneNotRoot doubleRoot (by simp) firstRemove
  let singleChildren := snapshotListDataSet (snapshotListDataSet childData two []) root (rootValues ++ [Value.integer two])
  let singleParents := fun key => if key = two then some (Value.integer root) else parentData key
  have firstChildContent : snapshotListDataSet (fun key => if key = one then none else doubleChildren key) root
      (((rootValues ++ [Value.integer one]) ++ [Value.integer two]).erase (.integer one)) = singleChildren := by
    rw [list_first_append_erase rootChildAbsentOne]
    funext key
    by_cases atRoot : key = root
    · subst key; simp [snapshotListDataSet,singleChildren]
    · by_cases atOne : key = one
      · subst key; simp [snapshotListDataSet,singleChildren,oneNotRoot,differentNodes,childAbsentOne]
      · simp [doubleChildren,firstChildren,singleChildren,snapshotListDataSet,atRoot,atOne]
  have firstParentContent : (fun key => if key = one then none else doubleParents key) = singleParents := by
    funext key
    by_cases atOne : key = one
    · subst key; simp [singleParents,differentNodes,parentAbsentOne]
    · simp [doubleParents,singleParents,atOne]
  have cleanedChildren : SnapshotDictionaryLists cleaned.heap layout.dfs.successors singleChildren (childOrder ++ [two]) := by
    simpa only [firstChildContent,nodeClock_firstOrder_erase childOrderAbsentOne] using firstRemoved.1
  have cleanedParent : cleaned.heap parents = some (.dictionary singleParents (parentOrder ++ [two])) := by
    simpa only [firstParentContent,nodeClock_firstOrder_erase parentOrderAbsentOne] using firstRemoved.2.1
  have cleanedRoots : cleaned.heap roots = some (.array (rootsValues ++ [Value.integer two])) := by
    simpa only [list_first_append_erase rootEdgeAbsentOne] using firstRemoved.2.2.1
  have cleanedTree : cleaned.heap layout.dfs.tree = before.heap layout.dfs.tree := firstRemoved.2.2.2.trans treeSame
  have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 firstRemove
  have cleanedTyped : ∃ entries order, cleaned.heap layout.dfs.tree = some (.attributes entries order) := by
    obtain ⟨entries,order,typed⟩ := treeTyped; exact ⟨entries,order,cleanedTree.trans typed⟩
  have cleanedRootRead : readAttribute cleaned.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root) := by simpa only [readAttribute,cleanedTree] using rootRead
  have cleanedParentRead : readAttribute cleaned.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by simpa only [readAttribute,cleanedTree] using parentRead
  have cleanedRootsRead : readAttribute cleaned.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by simpa only [readAttribute,cleanedTree] using rootsRead
  have singleRoot : singleChildren root = some (rootValues ++ [Value.integer two]) := by simp [singleChildren,snapshotListDataSet]
  have secondRemoved := sourceCallerInsertionCleanupRun_treeData cleanedMemory cleanedTyped cleanedRootRead cleanedParentRead cleanedRootsRead
    cleanedParent cleanedRoots cleanedChildren twoNotRoot singleRoot rootEdgeAbsentTwo secondRemove
  have finalChildren : snapshotListDataSet (fun key => if key = two then none else singleChildren key) root
      ((rootValues ++ [Value.integer two]).erase (.integer two)) = childData := by
    rw [list_append_erase_fresh rootChildAbsentTwo]
    funext key
    by_cases atRoot : key = root
    · subst key; simp [snapshotListDataSet,rootData]
    · by_cases atTwo : key = two
      · subst key; simp [snapshotListDataSet,twoNotRoot,childAbsentTwo]
      · simp [singleChildren,snapshotListDataSet,atRoot,atTwo]
  have finalParents : (fun key => if key = two then none else singleParents key) = parentData := by
    funext key
    by_cases atTwo : key = two
    · subst key; simp [parentAbsentTwo]
    · simp [singleParents,atTwo]
  have childResult : SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder := by
    simpa only [finalChildren,list_append_erase_fresh childOrderAbsentTwo] using secondRemoved.1
  have parentResult : after.heap parents = before.heap parents := by
    have typed := secondRemoved.2.1
    simp only [finalParents,list_append_erase_fresh parentOrderAbsentTwo] at typed
    exact typed.trans parentTyped.symm
  exact ⟨sourceCallerInsertionCleanupRun_memory cleanedMemory secondRemove,childResult,parentResult,
    secondRemoved.2.2.1.trans rootsTyped.symm,secondRemoved.2.2.2.trans cleanedTree⟩

end LNF.Reducible.DfsD3
