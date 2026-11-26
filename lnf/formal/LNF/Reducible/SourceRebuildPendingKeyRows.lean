module

public import LNF.Reducible.SourceRebuildScanConstructedKeys
public import LNF.Reducible.SourceRebuildPendingPreparation

public section

/-! The sole unentered key is the concrete final None tuple. Executed pop and
    preparation consume it; every suspended earlier row is initialized/visited.
    This is a local transition, not an assumed whole-run certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildInitializedKeyRows (rows : List RebuildPendingRow) (visited : List Value) : Prop :=
  ∀ row ∈ rows, row.2.2 ≠ .none ∧ .integer row.2.1 ∈ visited

@[expose] def SourceRebuildPendingKeyRows (rows : List RebuildPendingRow)
    (visited : List Value) (pending : Option Int) : Prop :=
  match pending with
  | none => SourceRebuildInitializedKeyRows rows visited
  | some child => ∃ prior tuple, rows = prior ++ [(tuple,child,.none)] ∧
      SourceRebuildInitializedKeyRows prior visited ∧ .integer child ∉ visited

theorem sourceRebuildPendingKeyRows_pop {rows prior : List RebuildPendingRow}
    {previous : List Value} {pending : Option Int} {tuple : Nat} {node : Int} {pre : Value}
    (split : rows = prior ++ [(tuple,node,pre)])
    (frontier : SourceRebuildPendingKeyRows rows previous pending) :
    pending = (if pre = .none then some node else none) ∧
      SourceRebuildInitializedKeyRows prior previous ∧
      (pre = .none ∨ .integer node ∈ previous) := by
  cases pending with
  | none =>
    have initialized : SourceRebuildInitializedKeyRows rows previous := frontier
    have member : (tuple,node,pre) ∈ rows := by simp [split]
    obtain ⟨ready,visited⟩ := initialized _ member
    refine ⟨by simp [ready],?_,Or.inr visited⟩
    intro row belongs
    exact initialized row (by simp [split,belongs])
  | some child =>
    obtain ⟨initialRows,address,decomposition,initialized,unvisited⟩ := frontier
    have reversed : (tuple,node,pre) :: prior.reverse = (address,child,Value.none) :: initialRows.reverse := by
      simpa using congrArg List.reverse (split.symm.trans decomposition)
    obtain ⟨lastEq,priorEq⟩ := List.cons.inj reversed
    have initialRowsEq : prior = initialRows := by simpa using congrArg List.reverse priorEq
    have nodeEq : node = child := congrArg (fun row : RebuildPendingRow => row.2.1) lastEq
    have preEq : pre = .none := congrArg (fun row : RebuildPendingRow => row.2.2) lastEq
    exact ⟨by simp [preEq,nodeEq],by simpa [initialRowsEq] using initialized,Or.inl preEq⟩

theorem sourceRebuildStackPop_ownedTreeFrame {before : OwnedHeap} {after : Heap} {stack : Nat} {value : Value}
    (owned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    OwnedTreeFrame before ⟨after,before.owners⟩ := by
  cases typed : before.heap stack <;> simp [arrayPopLast,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl,rfl⟩ := run
  exact ownedTreeFrame_ofRole rfl (replaceOwned_roleFrame _ owned)

theorem sourceRebuildPendingStack_constructedKeys_pop {before after : OwnedHeap} {popped : Heap}
    {tree children intervals reverse graph parents roots allsources stack visited : Nat}
    {root node time nextTime : Int} {pre prepared value : Value} {pendingNode : Option Int}
    {previous : List Value} {pendingRows : List RebuildPendingRow}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,popped))
    (nodeRead : readSubscript popped value (.integer 0) = some (.integer node))
    (preRead : readSubscript popped value (.integer 1) = some pre)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      ⟨popped,before.owners⟩ prepared nextTime after) :
    ∃ prior : List RebuildPendingRow, ∃ current : List Value,
      SourceRebuildPendingStack after stack prior ∧
      SourceRebuildPendingKeyRows prior current none ∧
      after.heap visited = some (.set current) ∧ .integer node ∈ current ∧
      SnapshotDictionaryLists after.heap children childData childOrder ∧
      after.heap parents = some (.dictionary parentData parentOrder) ∧
      SourceRebuildConstructedKeys childData root current none ∧
      (∀ candidate ∈ previous, candidate ∈ current) ∧
      ∃ cursor receiver index, prepared = .reference cursor ∧
        after.owners cursor = some (.privateStorage 11) ∧
        after.heap cursor = some (.array [receiver,.integer index]) := by
  obtain ⟨prior,tuple,split,valueEq,poppedPending,poppedCursor⟩ :=
    sourceRebuildPendingStack_pop pending pop nodeRead preRead
  obtain ⟨pendingEq,initialized,nodeReady⟩ := sourceRebuildPendingKeyRows_pop split keyRows
  have poppedStorage := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
  have poppedFrame := sourceRebuildStackPop_ownedTreeFrame pending.owned pop
  have poppedRows := sourceRebuildRowContents_ownedTreeFrame storage rows poppedFrame
  have poppedVisited := (arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop) _ _ visitedTyped).trans visitedTyped
  have poppedKeys : SourceRebuildConstructedKeys childData root previous
      (if pre = .none then some node else none) := by simpa only [← pendingEq] using keys
  obtain ⟨current,currentTyped,currentView,parentFrame,currentKeys⟩ :=
    sourceRebuildPrepare_constructedKeys poppedStorage visitedOwned poppedRows.parentField poppedRows.view poppedVisited poppedKeys prepare
  obtain ⟨actual,actualTyped,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedVisited prepare
  have actualEq : actual = current := Object.set.inj (Option.some.inj (actualTyped.symm.trans currentTyped))
  subst actual
  have subset : ∀ candidate ∈ previous, candidate ∈ current := fun candidate member =>
    (membership candidate).mpr (Or.inl member)
  have nodeVisited : .integer node ∈ current := by
    rcases nodeReady with fresh | old
    · exact (membership _).mpr (Or.inr ⟨fresh,rfl⟩)
    · exact subset _ old
  have finalInitialized : SourceRebuildInitializedKeyRows prior current := by
    intro row member
    obtain ⟨ready,old⟩ := initialized row member
    exact ⟨ready,subset _ old⟩
  exact ⟨prior,current,sourceRebuildPendingStack_prepare poppedPending prepare,finalInitialized,
    currentTyped,nodeVisited,currentView,parentFrame.trans poppedRows.parentTyped,currentKeys,subset,
    sourceRebuildPendingCursor_prepare poppedCursor prepare⟩

end LNF.Reducible.DfsD3
