module

public import LNF.Reducible.SourceDfsGraphEntryRoot

public section

/-! Actual ordinary graph successor-set snapshot. Set enumeration is the
    source model's arbitrary current order; safety holds for every such order.
    Current typed/owned graph inputs are BEFORE representations. No correct
    after snapshot, edge family, native set iterator or cost is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def graphDictionaryRole : StorageRole := .privateStorage 5
@[expose] def graphSuccessorRole : StorageRole := .privateStorage 6

structure GraphSourceLayout (N : Type u) where
  label : N → Int
  injective : Function.Injective label
  dictionary : Nat
  cell : N → Nat

structure GraphSourceMemory (state : OwnedHeap) (layout : GraphSourceLayout N) (root : N)
    (children : N → List N) : Prop where
  dictionaryOwned : state.owners layout.dictionary = some graphDictionaryRole
  dictionaryTyped : ∃ entries order, state.heap layout.dictionary = some (.dictionary entries order)
  cellRead : ∀ node, node ≠ root → readSubscript state.heap (.reference layout.dictionary) (.integer (layout.label node)) =
    some (.reference (layout.cell node))
  sets : ∀ node, node ≠ root → state.heap (layout.cell node) = some (.set (encodeNodes layout.label (children node)))
  setsOwned : ∀ node, node ≠ root → state.owners (layout.cell node) = some graphSuccessorRole
  realChildren : ∀ node, node ≠ root → ∀ child ∈ children node, child ≠ root

inductive HeapGraphCopyRun (before : OwnedHeap) (env : Environment) (node : Int) (address : Nat)
    (values : List Value) : OwnedHeap → Prop where
  | copy {dictionary : Value} {cell : Nat} {after : OwnedHeap}
      (referenceRead : env "succ" = some dictionary)
      (cellRead : readSubscript before.heap dictionary (.integer node) = some (.reference cell))
      (setRead : before.heap cell = some (.set values))
      (allocate : allocateOwned before address privateBufferRole (.array values) = some after) :
      HeapGraphCopyRun before env node address values after

theorem graphCopy_contents {before after : OwnedHeap} {env : Environment} {layout : GraphSourceLayout N}
    {root node : N} {children : N → List N} {address : Nat} {snapshot : List N}
    (memory : GraphSourceMemory before layout root children) (nonRoot : node ≠ root)
    (reference : env "succ" = some (.reference layout.dictionary))
    (run : HeapGraphCopyRun before env (layout.label node) address (encodeNodes layout.label snapshot) after) :
    snapshot = children node := by
  cases run with
  | copy referenceRead cellRead setRead allocate =>
    have dictionaryEqual := Option.some.inj (referenceRead.symm.trans reference)
    rw [dictionaryEqual] at cellRead
    have cellEqual := Value.reference.inj (Option.some.inj (cellRead.symm.trans (memory.cellRead node nonRoot)))
    rw [cellEqual, memory.sets node nonRoot] at setRead
    have encodedEqual := Object.set.inj (Option.some.inj setRead.symm)
    exact encodeNodes_injective layout.label layout.injective encodedEqual

theorem graphCopy_buffer {before after : OwnedHeap} {env : Environment} {node : Int} {address : Nat}
    {label : N → Int} {snapshot : List N}
    (run : HeapGraphCopyRun before env node address (encodeNodes label snapshot) after) :
    PrivateBufferMemory after label (some snapshot) (some address) := by
  cases run with
  | copy referenceRead cellRead setRead allocate =>
    obtain ⟨owned, heap⟩ := allocateOwned_new_role allocate
    exact .initialized heap owned

theorem graphCopy_privateFrame {before after : OwnedHeap} {env : Environment} {node : Int} {address : Nat} {values : List Value}
    (live : StorageLive before) (run : HeapGraphCopyRun before env node address values after) :
    PrivateStorageFrame before after := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact privateStorageFrame_allocation live allocate

theorem graphSource_afterFrame {before after : OwnedHeap} {layout : GraphSourceLayout N} {root : N} {children : N → List N}
    (memory : GraphSourceMemory before layout root children) (frame : PrivateStorageFrame before after) :
    GraphSourceMemory after layout root children := by
  have dictionary := frame layout.dictionary 5 memory.dictionaryOwned
  obtain ⟨entries, order, typed⟩ := memory.dictionaryTyped
  refine ⟨dictionary.2.trans memory.dictionaryOwned, ⟨entries, order, dictionary.1.trans typed⟩, ?_, ?_, ?_, memory.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript, dictionary.1] using memory.cellRead node nonRoot
  · intro node nonRoot
    exact (frame (layout.cell node) 6 (memory.setsOwned node nonRoot)).1.trans (memory.sets node nonRoot)
  · intro node nonRoot
    exact (frame (layout.cell node) 6 (memory.setsOwned node nonRoot)).2.trans (memory.setsOwned node nonRoot)

theorem graphSource_afterRoleFrame {before : OwnedHeap} {after : Heap} {layout : GraphSourceLayout N} {root : N}
    {children : N → List N} {role : StorageRole} (memory : GraphSourceMemory before layout root children)
    (frame : RoleHeapFrame before.owners before.heap after role)
    (dictionaryDifferent : graphDictionaryRole ≠ role) (setDifferent : graphSuccessorRole ≠ role) :
    GraphSourceMemory ⟨after, before.owners⟩ layout root children := by
  have dictionary := frame layout.dictionary graphDictionaryRole memory.dictionaryOwned dictionaryDifferent
  obtain ⟨entries, order, typed⟩ := memory.dictionaryTyped
  refine ⟨memory.dictionaryOwned, ⟨entries, order, dictionary.trans typed⟩, ?_, ?_, memory.setsOwned, memory.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript, dictionary] using memory.cellRead node nonRoot
  · intro node nonRoot
    exact (frame (layout.cell node) graphSuccessorRole (memory.setsOwned node nonRoot) setDifferent).trans (memory.sets node nonRoot)

theorem graphCopy_graphSource {before after : OwnedHeap} {env : Environment} {node : Int} {address : Nat}
    {values : List Value} {layout : GraphSourceLayout N} {root : N} {children : N → List N}
    (live : StorageLive before) (memory : GraphSourceMemory before layout root children)
    (run : HeapGraphCopyRun before env node address values after) : GraphSourceMemory after layout root children :=
  graphSource_afterFrame memory (graphCopy_privateFrame live run)

theorem graphCopy_sourceClock {before after : OwnedHeap} {env : Environment} {node : Int} {address : Nat}
    {values : List Value} {layout : ClockLayout N} {window : Nat} {clock : HybridClock N}
    (live : StorageLive before) (memory : SourceClockMemory before env layout window clock)
    (run : HeapGraphCopyRun before env node address values after) : SourceClockMemory after env layout window clock := by
  cases run with
  | copy referenceRead cellRead setRead allocate =>
    exact ⟨clockEvent_afterAllocation live memory.events allocate,
      clockWindow_afterAllocation live memory.ci allocate, memory.bindings⟩

theorem graphCopy_values {before after : OwnedHeap} {env : Environment} {layout : GraphSourceLayout N}
    {root node : N} {children : N → List N} {address : Nat} {values : List Value}
    (memory : GraphSourceMemory before layout root children) (nonRoot : node ≠ root)
    (reference : env "succ" = some (.reference layout.dictionary))
    (run : HeapGraphCopyRun before env (layout.label node) address values after) :
    values = encodeNodes layout.label (children node) := by
  cases run with
  | copy referenceRead cellRead setRead allocate =>
    have dictionaryEqual := Option.some.inj (referenceRead.symm.trans reference)
    rw [dictionaryEqual] at cellRead
    have cellEqual := Value.reference.inj (Option.some.inj (cellRead.symm.trans (memory.cellRead node nonRoot)))
    rw [cellEqual, memory.sets node nonRoot] at setRead
    exact Object.set.inj (Option.some.inj setRead.symm)

theorem graphCopy_actualBuffer {before after : OwnedHeap} {env : Environment} {layout : GraphSourceLayout N}
    {root node : N} {children : N → List N} {address : Nat} {values : List Value}
    (memory : GraphSourceMemory before layout root children) (nonRoot : node ≠ root)
    (reference : env "succ" = some (.reference layout.dictionary))
    (run : HeapGraphCopyRun before env (layout.label node) address values after) :
    PrivateBufferMemory after layout.label (some (children node)) (some address) := by
  have contents := graphCopy_values memory nonRoot reference run
  rw [contents] at run
  exact graphCopy_buffer run

end LNF.Reducible.DfsD3
