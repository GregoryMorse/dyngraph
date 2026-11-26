module

public import LNF.Reducible.SourceDeletionPendingControlLabels

public section

/-! Actual separate root_succ storage and semantic real-node contents.
    This does not identify root_succ with succ[virtual_root]. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure RootListNodeMemory (state : OwnedHeap) (tree roots : Nat) (label : N → Int) (root : N) : Prop where
  field : readAttribute state.heap (.reference tree) "root_succ" = some (.reference roots)
  owned : state.owners roots = some .rootChildren
  contents : ∃ values, state.heap roots = some (.array values) ∧ RealNodeValues label root values

theorem sourceTreeConstructor_rootNodeMemory {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {label : N → Int} {root : N} {check depth : Bool} (live : StorageLive before)
    (run : SourceTreeConstructorRun layout (label root) check depth before after) :
    RootListNodeMemory after layout.tree layout.rootChildren label root := by
  have field := (sourceTreeConstructor_pointerReads run).2.2.1
  have registry := (sourceTreeConstructor_registry live run).1
  exact ⟨field,treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) field,
    ⟨[],(sourceTreeConstructor_payloads run).2.2.2.1,by intro value member; cases member⟩⟩

theorem rootListNodeMemory_decoded {state : OwnedHeap} {tree roots : Nat} {label : N → Int} {root : N}
    (memory : RootListNodeMemory state tree roots label root) :
    ∃ nodes : List N, state.heap roots = some (.array (encodeNodes label nodes)) ∧ ∀ node ∈ nodes, node ≠ root := by
  obtain ⟨values,typed,domain⟩ := memory.contents
  obtain ⟨nodes,encoded,real⟩ := realNodeValues_decoded domain
  exact ⟨nodes,by simpa only [encoded] using typed,real⟩

theorem realNodeValues_erase {label : N → Int} {root : N} {values : List Value} {removed : Value}
    (before : RealNodeValues label root values) : RealNodeValues label root (values.erase removed) :=
  fun value member => before value (List.mem_of_mem_erase member)

theorem realNodeValues_appendNode {label : N → Int} {root node : N} {values : List Value}
    (before : RealNodeValues label root values) (real : node ≠ root) :
    RealNodeValues label root (values ++ [.integer (label node)]) := by
  intro value member
  rcases List.mem_append.mp member with old | fresh
  · exact before value old
  · exact ⟨node,by simpa using fresh,real⟩

theorem realNodeValues_insertNode {label : N → Int} {root node : N} {values : List Value} {index : Nat}
    (before : RealNodeValues label root values) (real : node ≠ root) :
    RealNodeValues label root (insertedValues values (.integer (label node)) index) := by
  intro value member
  exact realNodeValues_appendNode before real value ((insertedValues_perm_append values (.integer (label node)) index).mem_iff.mp member)

theorem rootListNodeMemory_foreignRole {before : OwnedHeap} {after : Heap} {tree roots : Nat} {label : N → Int} {root : N}
    {role : StorageRole} (memory : RootListNodeMemory before tree roots label root)
    (different : .rootChildren ≠ role) (effect : RoleHeapFrame before.owners before.heap after role)
    (field : readAttribute after (.reference tree) "root_succ" = readAttribute before.heap (.reference tree) "root_succ") :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  obtain ⟨values,typed,domain⟩ := memory.contents
  exact ⟨field.trans memory.field,memory.owned,⟨values,(effect roots _ memory.owned different).trans typed,domain⟩⟩

theorem rootListNodeMemory_ownedTreeFrame {before after : OwnedHeap} {tree roots : Nat} {label : N → Int} {root : N}
    (memory : RootListNodeMemory before tree roots label root) (owned : before.owners tree = some .treeAttributes)
    (effect : OwnedTreeFrame before after) : RootListNodeMemory after tree roots label root := by
  obtain ⟨values,typed,domain⟩ := memory.contents
  have rootsFrame := effect _ _ memory.owned rfl
  exact ⟨(ownedTreeFrame_attribute effect owned "root_succ").trans memory.field,rootsFrame.2.trans memory.owned,
    ⟨values,rootsFrame.1.trans typed,domain⟩⟩

end LNF.Reducible.DfsD3
