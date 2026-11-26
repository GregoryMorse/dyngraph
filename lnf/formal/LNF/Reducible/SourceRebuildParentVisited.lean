module

public import LNF.Reducible.SourceRebuildScanEntryOrder

public section

/-! Every written parent has already been entered/visited. Actual transition
frames and source parent writes derive this frontier; no AFTER predicate is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildParentVisited (heap : Heap) (parents visited : Nat) : Prop :=
  ∀ child parent, readSubscript heap (.reference parents) (.integer child) = some (.integer parent) →
    nativeIntSetContains heap (.reference visited) parent = some true

private theorem parentVisited_frame {heap after : Heap} {parents visited : Nat}
    (frontier : SourceRebuildParentVisited heap parents visited)
    (parentFrame : after parents = heap parents) (visitedFrame : after visited = heap visited) :
    SourceRebuildParentVisited after parents visited := by
  intro child parent read
  have previous : readSubscript heap (.reference parents) (.integer child) = some (.integer parent) :=
    by simpa only [readSubscript,parentFrame] using read
  simpa only [nativeIntSetContains,visitedFrame] using frontier child parent previous

theorem sourceRebuildParentVisited_freshNoOutgoing {heap : Heap} {parents visited : Nat} {node : Int}
    (frontier : SourceRebuildParentVisited heap parents visited)
    (fresh : nativeIntSetContains heap (.reference visited) node = some false) :
    ∀ child, readSubscript heap (.reference parents) (.integer child) ≠ some (.integer node) := by
  intro child read
  have impossible := (frontier child node read).symm.trans fresh
  cases impossible

theorem sourceRebuildNext_parentVisited {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents visited index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (typed : before.heap visited = some (.set values))
    (frontier : SourceRebuildParentVisited before.heap parents visited)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceRebuildParentVisited after parents visited := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned run
  exact parentVisited_frame frontier (treeFrame parents .parentDictionary parentOwned rfl).1
    (setFrame visited values typed)

theorem sourceRebuildPop_parentVisited {before : OwnedHeap} {after : Heap} {value : Value}
    {parents visited stack : Nat} {entries : Int → Option Value} {keys : List Int} {values : List Value}
    (parentTyped : before.heap parents = some (.dictionary entries keys))
    (visitedTyped : before.heap visited = some (.set values))
    (frontier : SourceRebuildParentVisited before.heap parents visited)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildParentVisited after parents visited := by
  have mutation := rebuildArrayPop_mutation run
  exact parentVisited_frame frontier (arrayMutation_dictionary _ _ mutation _ _ _ parentTyped)
    (arrayMutation_setObjectFrame mutation visited values visitedTyped)

theorem sourceRebuildExitClock_parentVisited {before after : OwnedHeap}
    {tree children intervals reverse graph parents visited : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (typed : before.heap visited = some (.set values))
    (frontier : SourceRebuildParentVisited before.heap parents visited)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildParentVisited after.heap parents visited := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildExitClock_treeSetFrames storage run
  exact parentVisited_frame frontier (treeFrame parents .parentDictionary parentOwned rfl).1
    (setFrame visited values typed)

theorem sourceRebuildPrepare_parentVisited {before after : OwnedHeap}
    {tree children intervals reverse graph parents allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (typed : before.heap visited = some (.set previous))
    (frontier : SourceRebuildParentVisited before.heap parents visited)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceRebuildParentVisited after.heap parents visited := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have treeFrame := sourceRebuildPrepare_ownedTreeFrame storage visitedOwned run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  obtain ⟨current,currentTyped,membership,clock⟩ := sourceRebuildPrepare_visitedMembership typed run
  intro child parent read
  have previousRead : readSubscript before.heap (.reference parents) (.integer child) = some (.integer parent) :=
    by simpa only [readSubscript,parentFrame] using read
  have old := frontier child parent previousRead
  have belongs : .integer parent ∈ previous := by simpa [nativeIntSetContains,typed] using old
  have now := (membership _).mpr (Or.inl belongs)
  simpa [nativeIntSetContains,currentTyped] using now

theorem sourceRebuildDescend_parentVisited {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack token visited : Nat} {parent child root : Int} {pre : Value}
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
    (stackOwned : before.owners stack = some (.privateStorage token))
    (visitedTyped : ∃ values, before.heap visited = some (.set values))
    (frontier : SourceRebuildParentVisited before.heap parents visited)
    (parentVisited : nativeIntSetContains before.heap (.reference visited) parent = some true)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) : SourceRebuildParentVisited after.heap parents visited := by
  have dictionary := sourceRebuildDescend_parentDictionary storage treeTyped rootRead successorField parentField rootsField
    parentTyped rootsTyped view rootData sourceData childAbsent parentAbsent stackOwned run
  obtain ⟨values,setTyped⟩ := visitedTyped
  have setFrame := sourceRebuildDescend_visitedFrame run visited values setTyped
  intro candidate ancestor read
  by_cases same : candidate = child
  · subst candidate
    have equal : parent = ancestor := by
      have read' : some (Value.integer parent) = some (Value.integer ancestor) := by
        simpa only [readSubscript,dictionary,ite_true] using read
      exact Value.integer.inj (Option.some.inj read')
    subst ancestor
    simpa only [nativeIntSetContains,setFrame] using parentVisited
  · have previous : readSubscript before.heap (.reference parents) (.integer candidate) = some (.integer ancestor) := by
      simpa only [readSubscript,dictionary,parentTyped,same,ite_false] using read
    simpa only [nativeIntSetContains,setFrame] using frontier candidate ancestor previous

end LNF.Reducible.DfsD3
