module

public import LNF.Reducible.SourceRebuildDescentReverse
import LNF.Reachability
import LNF.Reducible.SourceRebuildDescentConsistency
import LNF.Reducible.SourceRebuildTraversalGraph
import LNF.Reducible.SourceRebuildTupleContinuation

public section

/-! A finite rank certificate excludes parent cycles. Fresh-child descent
    extends the BEFORE certificate on that child only; existing reverse
    incidence excludes old edges using its absent row. This is a necessary
    finite dependency of Jungle parent_strict/spanning ancestry, not a clock
    certificate or an arbitrary-history invariant. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

@[expose] def SnapshotParentRank (parents : Int → Option Value) : Prop :=
  ∃ rank : Int → Nat, ∀ child parent,
    parents child = some (.integer parent) → rank parent < rank child

theorem snapshotParentRank_freshOverwrite
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {node source : Int}
    (ranked : SnapshotParentRank parents)
    (reverseIncidence : SnapshotParentChildReverse children parents)
    (childAbsent : children node = none) (parentAbsent : parents node = none)
    (different : source ≠ node) :
    SnapshotParentRank (fun current => if current = node then some (.integer source) else parents current) := by
  obtain ⟨rank,strict⟩ := ranked
  refine ⟨fun current => if current = node then rank source + 1 else rank current,?_⟩
  intro child parent actual
  by_cases fresh : child = node
  · subst child
    have same : parent = source := Value.integer.inj (Option.some.inj (by simpa using actual.symm))
    subst parent
    simp only [different,ite_false,ite_true]
    exact Nat.lt_succ_self _
  · have old : parents child = some (.integer parent) := by simpa only [fresh,ite_false] using actual
    have notNode : parent ≠ node := by
      intro same
      obtain ⟨values,row,_⟩ := reverseIncidence child parent old
      rw [same,childAbsent] at row
      cases row
    simpa only [fresh,notNode,ite_false] using strict child parent old

theorem snapshotParentRank_noBackPath {parents : Int → Option Value}
    (ranked : SnapshotParentRank parents) :
    ∀ source target, parents target = some (.integer source) →
      ¬ Reach (fun a b => parents b = some (.integer a)) target source := by
  obtain ⟨rank,strict⟩ := ranked
  have monotone : ∀ {a b}, Reach (fun a b => parents b = some (.integer a)) a b → rank a ≤ rank b := by
    intro a b walk
    induction walk with
    | refl => exact Nat.le_refl _
    | @tail p q history edge ih => exact Nat.le_trans ih (Nat.le_of_lt (strict q p edge))
  intro source target edge walk
  exact (Nat.not_le_of_gt (strict target source edge)) (monotone walk)

theorem sourceRebuildDescend_parentAcyclic {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack token : Nat} {parent child root : Int} {pre : Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues parentValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData parent = some parentValues)
    (childAbsent : childData child = none) (parentAbsent : parentData child = none)
    (reverseIncidence : SnapshotParentChildReverse childData parentData)
    (ranked : SnapshotParentRank parentData)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      SnapshotParentChildReverse childAfter parentAfter ∧ SnapshotParentRank parentAfter := by
  have childDifferent : child ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  have parentDifferent : parent ≠ child := by intro same; rw [← same,sourceData] at childAbsent; cases childAbsent
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell edgeRoot treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeView,nodeParents,nodeRoots,nodeTree⟩ := sourceTreeAddNode_data storage treeTyped rootRead parentField
      rootsField parentTyped rootsTyped view childAbsent parentAbsent rootData treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeRootRead : readAttribute nodeAdded.heap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,nodeTree] using rootRead
    have rootSame : edgeRoot = root := Value.integer.inj
      (Option.some.inj ((sourceTreeAddEdge_virtualRootRead treeEdge).symm.trans nodeRootRead))
    subst edgeRoot
    have nodeSuccessor : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,nodeTree] using successorField
    have nodeParent : readAttribute nodeAdded.heap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,nodeTree] using parentField
    have nodeRootField : readAttribute nodeAdded.heap (.reference tree) "root_succ" = some (.reference roots) := by
      simpa only [readAttribute,nodeTree] using rootsField
    have nodeRootData : snapshotListDataSet (snapshotListDataSet childData child []) root
        (rootValues ++ [.integer child]) root = some (rootValues ++ [.integer child]) := by
      simp only [snapshotListDataSet,ite_true]
    have nodeSourceData : snapshotListDataSet (snapshotListDataSet childData child []) root
        (rootValues ++ [.integer child]) parent =
        some (if parent = root then rootValues ++ [.integer child] else parentValues) := by
      by_cases same : parent = root
      · simp only [snapshotListDataSet,same,ite_true]
      · simpa only [snapshotListDataSet,same,parentDifferent,ite_false] using sourceData
    have nodeReverse := snapshotParentChildReverse_freshNode reverseIncidence childAbsent rootData
    obtain ⟨edgeData,edgeParents,edgeView,edgeParentTyped,edgeReverse⟩ :=
      sourceTreeAddEdge_parentChildReverse nodeStorage nodeSuccessor nodeParent nodeRootField nodeParents
        (nodeRoots.trans rootsTyped) nodeView nodeRootData nodeSourceData nodeReverse treeEdge
    have freshRank := snapshotParentRank_freshOverwrite ranked reverseIncidence childAbsent parentAbsent parentDifferent
    obtain ⟨_,actualEdgeView,actualEdgeParents⟩ := sourceTreeAddEdge_data nodeStorage nodeSuccessor nodeParent
      nodeRootField nodeParents (nodeRoots.trans rootsTyped) nodeView nodeRootData nodeSourceData treeEdge
    have edgeParentSame : edgeParents = snapshotAddEdgeParents
        (fun current => if current = child then some (.integer root) else parentData current) root parent child := by
      exact (Object.dictionary.inj (Option.some.inj (edgeParentTyped.symm.trans actualEdgeParents))).1
    have combined : snapshotAddEdgeParents
        (fun current => if current = child then some (.integer root) else parentData current) root parent child =
        (fun current => if current = child then some (.integer parent) else parentData current) := by
      funext current
      by_cases virtual : parent = root
      · simp only [snapshotAddEdgeParents,virtual,ite_true]
      · by_cases atChild : current = child <;> simp only [snapshotAddEdgeParents,virtual,atChild,ite_false,ite_true]
    have edgeRank : SnapshotParentRank edgeParents := by
      rw [edgeParentSame,combined]
      exact freshRank
    have nodeStack := maintainedHistory_existingOwner storage stackOwned (sourceTreeAddNode_history storage treeNode)
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have firstView := sourceRebuildTuplePush_childData edgeStorage.core.children edgeView nodeStack parentPush
    have firstParent := sourceRebuildTuplePush_dictionaryFrame edgeParentTyped parentPush
    have pushHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have pushedStorage := maintainedHistory_projection edgeStorage pushHistory
    have pushedStack := maintainedHistory_existingOwner edgeStorage nodeStack pushHistory
    have finalView := sourceRebuildTuplePush_childData pushedStorage.core.children firstView pushedStack childPush
    have finalParent := sourceRebuildTuplePush_dictionaryFrame firstParent childPush
    exact ⟨edgeData,edgeParents,finalView,finalParent,edgeReverse,edgeRank⟩

end LNF.Reducible.DfsD3
