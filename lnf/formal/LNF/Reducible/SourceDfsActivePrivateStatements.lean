module

public import LNF.Reducible.SourceDfsActiveTreeClockStorage

public section

/-! Existing literal source private statements derive their effect histories.
    Current frame address/owner comes from reachable source frame memory;
    successful writes derive typing, no output metadata/history is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceVisitedStatement_maintainedHistory {before : OwnedHeap} {after : Heap} {env : Environment}
    {tree children intervals reverse graph : Nat}
    (run : sourceVisitedStatement before.heap env = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases visited : env "visited" <;> simp [sourceVisitedStatement, visited] at run
  rename_i receiver
  cases node : env "u" <;> simp [node] at run
  exact rebuildVisitedInsert_history run

theorem sourcePopStatement_maintainedHistory {before : OwnedHeap} {after : Heap} {env : Environment}
    {tree children intervals reverse graph : Nat}
    (run : sourcePopStatement before.heap env = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases stack : env "stack" <;> simp [sourcePopStatement, stack] at run
  rename_i receiver
  cases pop : arrayPopLast before.heap receiver <;> simp [pop] at run
  rename_i result
  cases result with
  | mk value heap =>
    simp only at run
    subst after
    exact .array (rebuildArrayPop_mutation pop) (.done _)

theorem sourcePushStatement_maintainedHistory {before after : OwnedHeap} {env : Environment}
    {tree children intervals reverse graph address : Nat}
    (run : sourcePushStatement before env address = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases stack : env "stack" <;> simp [sourcePushStatement, stack] at run
  rename_i receiver
  cases child : env "v" <;> simp [child] at run
  rename_i value
  cases allocate : allocateOwned before address privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [allocate] at run
  rename_i framed
  cases append : arrayAppend framed.heap receiver (.reference address) <;> simp [append] at run
  cases run
  exact .allocate allocate (.array (arrayAppend_mutation _ _ _ _ append) (.done _))

theorem privateFrameAdvance_sourceHistory {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address : Nat}
    (owned : before.owners address = some privateFrameRole)
    (run : privateFrameAdvanceHeap before.heap (.reference address) = some after) :
    SourceMaintainedHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases previous : stringKeyRead before.heap (.reference address) "idx" <;> simp [privateFrameAdvanceHeap, previous] at run
  rename_i value
  cases value <;> simp at run
  exact .privateFrameWrite owned run (.done _)

theorem sourceSelectAndAdvance_sourceHistory {before : OwnedHeap} {after : Heap} {env next : Environment}
    {tree children intervals reverse graph address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceSelectAndAdvance before.heap env = some (after, next)) :
    SourceMaintainedHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases childrenRead : stringKeyRead before.heap (.reference address) "children" <;>
    simp [sourceSelectAndAdvance, frameRead, childrenRead] at run
  rename_i receiver
  cases indexRead : stringKeyRead before.heap (.reference address) "idx" <;> simp [indexRead] at run
  rename_i index
  cases childRead : readSubscript before.heap receiver index <;> simp [childRead] at run
  rename_i child
  cases advance : privateFrameAdvanceHeap before.heap (.reference address) <;> simp [advance] at run
  obtain ⟨rfl, _⟩ := run
  exact privateFrameAdvance_sourceHistory owned advance

theorem sourceModeStatement_sourceHistory {before : OwnedHeap} {after : Heap} {env : Environment} {mode : Bool}
    {tree children intervals reverse graph address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : SourceModeStatementRun before.heap env mode after) :
    SourceMaintainedHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead actualFrame nodeRead targetRead ancestor store =>
    have same := Option.some.inj (actualFrame.symm.trans frameRead)
    rw [same] at store
    exact .privateFrameWrite owned store (.done _)

theorem sourceChildrenStatement_sourceHistory {before : OwnedHeap} {after : Heap} {env : Environment} {buffer : Value}
    {tree children intervals reverse graph address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceChildrenStatement before.heap env buffer = some after) :
    SourceMaintainedHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  have write : stringKeyWrite before.heap (.reference address) "children" buffer = some after := by
    simpa [sourceChildrenStatement, frameRead] using run
  exact .privateFrameWrite owned write (.done _)

theorem clockWindowWidenStatement_mutation {heap after : Heap} {env : Environment} {node : Int}
    (run : clockWindowWidenStatement heap env node = some after) : ArrayMutation heap after := by
  cases window : env "ci" <;> simp [clockWindowWidenStatement, window] at run
  rename_i receiver
  cases high : readSubscript heap receiver (.integer 1) <;> simp [high] at run
  rename_i highValue
  cases intervals : env "dfs_int" <;> simp [intervals] at run
  rename_i dictionary
  cases post : intervalSlotRead heap dictionary node 1 <;> simp [post] at run
  rename_i postValue
  cases highValue <;> try simp at run
  cases postValue <;> try simp at run
  exact arraySet_mutation run

theorem sourceWidenStatement_maintainedHistory {before : OwnedHeap} {after : Heap} {env : Environment}
    {tree children intervals reverse graph : Nat}
    (run : sourceWidenStatement before.heap env = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases child : env "v" <;> simp [sourceWidenStatement, child] at run
  rename_i value
  cases value <;> simp at run
  exact .array (clockWindowWidenStatement_mutation run) (.done _)

end LNF.Reducible.DfsD3
