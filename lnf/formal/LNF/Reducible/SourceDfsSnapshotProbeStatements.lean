module

public import LNF.Reducible.SourceDfsSnapshotProbeFrame

public section

/-! Literal probe private writes, stack mutations and set insertion produce
    saved payload frames from CURRENT receiver ownership and actual operations.
    Current ownership is supplied by reachable source memory in the full run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotArrayAppend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : arrayAppend before.heap (.reference address) value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arrayAppend, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact snapshotPayloadFrame_role (arrayAppend_roleFrame typed owned actual) excluded

theorem snapshotArrayPop_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : arrayPopLast before.heap (.reference address) = some (value, after)) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayPopLast, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem snapshotStringWrite_frame {before : OwnedHeap} {after : Heap} {address : Nat} {key : String} {value : Value}
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) key value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  exact snapshotPayloadFrame_role (stringKeyWrite_roleFrame typed owned run) (by simp [SnapshotPayloadRegion, privateFrameRole])

theorem sourceSelectAndAdvance_snapshotFrame {before : OwnedHeap} {after : Heap} {env next : Environment} {address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceSelectAndAdvance before.heap env = some (after, next)) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases childrenRead : stringKeyRead before.heap (.reference address) "children" <;>
    simp [sourceSelectAndAdvance, frameRead, childrenRead] at run
  rename_i receiver
  cases indexRead : stringKeyRead before.heap (.reference address) "idx" <;> simp [indexRead] at run
  rename_i index
  cases childRead : readSubscript before.heap receiver index <;> simp [childRead] at run
  rename_i child
  cases advance : privateFrameAdvanceHeap before.heap (.reference address) <;> simp [advance] at run
  obtain ⟨rfl, _⟩ := run
  cases previous : stringKeyRead before.heap (.reference address) "idx" <;> simp [privateFrameAdvanceHeap, previous] at advance
  rename_i value
  cases value <;> simp at advance
  exact snapshotStringWrite_frame owned advance

theorem sourceModeStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {mode : Bool}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : SourceModeStatementRun before.heap env mode after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead actualFrame nodeRead targetRead ancestor store =>
    have same := Option.some.inj (actualFrame.symm.trans frameRead)
    rw [same] at store
    exact snapshotStringWrite_frame owned store

theorem sourceChildrenStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {buffer : Value}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceChildrenStatement before.heap env buffer = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  exact snapshotStringWrite_frame owned (by simpa [sourceChildrenStatement, frameRead] using run)

theorem sourcePopStatement_snapshotFrame {before : OwnedHeap} {after : Heap} {env : Environment} {stack : Nat}
    (stackRead : env "stack" = some (.reference stack)) (owned : before.owners stack = some privateStackRole)
    (run : sourcePopStatement before.heap env = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨value, actual⟩ := sourcePopStatement_trace stackRead run
  exact snapshotArrayPop_frame owned (by simp [SnapshotPayloadRegion, privateStackRole]) actual

theorem sourcePushStatement_snapshotFrame {before after : OwnedHeap} {env : Environment} {stack address : Nat}
    (live : StorageLive before) (stackRead : env "stack" = some (.reference stack))
    (owned : before.owners stack = some privateStackRole)
    (run : sourcePushStatement before env address = some after) : SnapshotPayloadFrame before after := by
  cases child : env "v" <;> simp [sourcePushStatement, stackRead, child] at run
  rename_i value
  cases allocate : allocateOwned before address privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [allocate] at run
  rename_i framed
  cases append : arrayAppend framed.heap (.reference stack) (.reference address) <;> simp [append] at run
  cases run
  have first := snapshotPayloadFrame_allocate live allocate
  have current := (allocateOwned_old_frame live owned allocate).2.trans owned
  exact snapshotPayloadFrame_trans first (snapshotArrayAppend_frame current (by simp [SnapshotPayloadRegion, privateStackRole]) append)

universe u
variable {N : Type u}

theorem sourceVisitedStatement_snapshotFrame {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : sourceVisitedStatement before.storage.heap env = some after) : SnapshotPayloadFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : visitedInsert before.storage.heap (.reference layout.visited) (.integer (layout.children.label top.frame.node)) = some after := by
    simpa [sourceVisitedStatement, memory.bindings.visited, nodeRead] using run
  obtain ⟨values, typed, member⟩ := memory.privateState.visited.representation
  exact snapshotPayloadFrame_role (visitedInsert_roleFrame typed memory.privateState.visited.owned actual)
    (by simp [SnapshotPayloadRegion, privateVisitedRole])

end LNF.Reducible.DfsD3
