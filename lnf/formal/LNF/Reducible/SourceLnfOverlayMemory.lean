module

public import LNF.Reducible.SourceLnfOverlayHeap

public section

/-! Overlay metadata follows actual fresh allocation/dictionary/list effects.
    Original-call freshness stays independent of private role reuse. Every
    old object, including arbitrary maintained LNF/DFS/graph aliases, is
    excluded from these concrete receiver addresses by actual fresh origin. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfOverlayMemory_allocate {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {address : Nat} {role : StorageRole} {object : Object}
    (memory : SourceLnfOverlayMemory origin before layout)
    (run : allocateOwned before address role object = some after) : SourceLnfOverlayMemory origin after layout := by
  have heads := allocateOwned_old_frame memory.live memory.headsOwned run
  have committed := allocateOwned_old_frame memory.live memory.committedOwned run
  have tuple := allocateOwned_old_frame memory.live memory.tupleOwned run
  obtain ⟨entries, order, typed⟩ := memory.headsTyped
  obtain ⟨values, listed⟩ := memory.committedTyped
  exact ⟨allocateOwned_live memory.live run, memory.headsFresh, memory.committedFresh, memory.tupleFresh,
    heads.2.trans memory.headsOwned, committed.2.trans memory.committedOwned, tuple.2.trans memory.tupleOwned,
    ⟨entries, order, heads.1.trans typed⟩, ⟨values, committed.1.trans listed⟩, tuple.1.trans memory.tupleTyped⟩

theorem sourceLnfOverlayMemory_write {origin : Heap} {before : OwnedHeap} {after : Heap} {layout : SourceLnfOverlayLayout}
    {node header : Int} (memory : SourceLnfOverlayMemory origin before layout)
    (run : dictionaryWrite before.heap (.reference layout.heads) node (.integer header) = some after) :
    SourceLnfOverlayMemory origin ⟨after, before.owners⟩ layout := by
  obtain ⟨entries, order, typed⟩ := memory.headsTyped
  obtain ⟨values, listed⟩ := memory.committedTyped
  have frame := dictionaryWrite_roleFrame typed memory.headsOwned run
  exact ⟨dictionaryWrite_storageLive memory.live run,
    memory.headsFresh, memory.committedFresh, memory.tupleFresh,
    memory.headsOwned, memory.committedOwned, memory.tupleOwned,
    ⟨_, _, dictionaryWrite_dictionary _ _ _ _ _ _ _ typed run⟩,
    ⟨values, (frame _ _ memory.committedOwned (by decide)).trans listed⟩,
    (frame _ _ memory.tupleOwned (by decide)).trans memory.tupleTyped⟩

theorem sourceLnfOverlayMemory_append {origin : Heap} {before : OwnedHeap} {after : Heap} {layout : SourceLnfOverlayLayout}
    {record : Value} (memory : SourceLnfOverlayMemory origin before layout)
    (run : arrayAppend before.heap (.reference layout.committed) record = some after) :
    SourceLnfOverlayMemory origin ⟨after, before.owners⟩ layout := by
  obtain ⟨entries, order, typed⟩ := memory.headsTyped
  obtain ⟨values, listed⟩ := memory.committedTyped
  have frame := arrayAppend_roleFrame listed memory.committedOwned run
  have array : after layout.committed = some (.array (values ++ [record])) := by
    simp only [arrayAppend, listed, Option.some.injEq] at run
    rw [← run]
    exact replaceObject_at _ _ _
  exact ⟨arrayMutation_storageLive memory.live (arrayAppend_mutation _ _ _ _ run),
    memory.headsFresh, memory.committedFresh, memory.tupleFresh,
    memory.headsOwned, memory.committedOwned, memory.tupleOwned,
    ⟨entries, order, (frame _ _ memory.headsOwned (by decide)).trans typed⟩,
    ⟨values ++ [record], array⟩, (frame _ _ memory.tupleOwned (by decide)).trans memory.tupleTyped⟩

theorem sourceLnfFreshDictionary_oldFrame {origin : Heap} {before : OwnedHeap} {after : Heap} {address : Nat}
    {key : Int} {value : Value} (fresh : origin address = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : dictionaryWrite before.heap (.reference address) key value = some after) : ExistingObjectFrame origin after := by
  intro location object typed
  have different : location ≠ address := by intro same; rw [same, fresh] at typed; cases typed
  exact (dictionaryWrite_addressFrame run different).trans (oldFrame _ _ typed)

theorem sourceLnfFreshArrayAppend_oldFrame {origin : Heap} {before : OwnedHeap} {after : Heap} {address : Nat}
    {value : Value} (fresh : origin address = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : arrayAppend before.heap (.reference address) value = some after) : ExistingObjectFrame origin after := by
  have actual := run
  cases array : before.heap address <;> simp [arrayAppend, array] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  intro location oldObject typed
  have different : location ≠ address := by intro same; rw [same, fresh] at typed; cases typed
  exact (replaceObject_other _ _ _ _ different).trans (oldFrame _ _ typed)

end LNF.Reducible.DfsD3
