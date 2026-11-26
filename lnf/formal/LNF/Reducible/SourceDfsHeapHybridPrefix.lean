module

public import LNF.Reducible.SourceDfsDecodedChildren
import LNF.Reducible.SourceDfsClockConstruction
public import LNF.Reducible.SourceDfsHybridFirstGraph

public section

/-! Backend heap plus literal private-record control. Actual parent reads,
    timestamp writes, fresh child copies and array selections refine the stack
    prefix. Whole private dictionary-field and clock projection refinements
    remain separate; current scalar reads are explicitly required at each step. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

structure HierarchyMemory (state : OwnedHeap) (layout : ChildLayout N) (parentAddress : Nat)
    (tree : HybridTree N) : Prop where
  children : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children)
  parentField : readAttribute state.heap (.reference layout.tree) "pred" = some (.reference parentAddress)
  parentReads : ∀ node, readSubscript state.heap (.reference parentAddress) (.integer (layout.label node)) =
    some (sourceNodeValue layout.label (tree.parent node))
  parentOwner : state.owners parentAddress = some .parentDictionary

@[expose] def hierarchyParentMemory {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} (memory : HierarchyMemory state layout parentAddress tree) :
    TreeParentMemory tree.parent state.heap where
  label := layout.label
  label_injective := layout.label_injective
  tree := .reference layout.tree
  dictionary := .reference parentAddress
  attributeRead := memory.parentField
  reads := memory.parentReads

theorem hierarchy_afterTimestamps {before : OwnedHeap} {heapAfter : Heap} {layout : ChildLayout N}
    {parentAddress : Nat} {tree : HybridTree N} {intervals reverse : Value}
    (memory : HierarchyMemory before layout parentAddress tree)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : TimestampHeapSequence intervals reverse before.heap heapAfter) :
    HierarchyMemory ⟨heapAfter, before.owners⟩ layout parentAddress tree := by
  have frame := timestampHeapSequence_frame storage run
  exact ⟨childMemory_afterTimestamps memory.children storage run,
    (treeStorageFrame_attribute frame memory.children.treeOwned "pred").trans memory.parentField,
    fun node => (treeStorageFrame_subscript frame memory.parentOwner rfl _).trans (memory.parentReads node),
    memory.parentOwner⟩

theorem hierarchy_afterAllocation {before after : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (memory : HierarchyMemory before layout parentAddress tree)
    (run : allocateOwned before address role object = some after) :
    HierarchyMemory after layout parentAddress tree := by
  have treeFrame := allocateOwned_old_frame live memory.children.treeOwned run
  have parentFrame := allocateOwned_old_frame live memory.parentOwner run
  refine ⟨childMemory_afterAllocation live memory.children run, ?_, ?_, parentFrame.2.trans memory.parentOwner⟩
  · simpa only [readAttribute, treeFrame.1] using memory.parentField
  · intro node
    simpa only [readSubscript, parentFrame.1] using memory.parentReads node

inductive OptionalTimestampRun (intervals reverse : Value) (node : Int) (index : Nat) (time : Int)
    (enabled : Prop) : OwnedHeap → OwnedHeap → Prop where
  | skip (state : OwnedHeap) (disabled : ¬ enabled) : OptionalTimestampRun intervals reverse node index time enabled state state
  | write {state : OwnedHeap} {after : Heap} (allowed : enabled)
      (run : TimestampHeapRun intervals reverse node index time state.heap after) :
      OptionalTimestampRun intervals reverse node index time enabled state ⟨after, state.owners⟩

theorem optionalTimestamp_preserves {before after : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} {intervals reverse : Value} {node time : Int} {index : Nat} {enabled : Prop}
    (live : StorageLive before) (memory : HierarchyMemory before layout parentAddress tree)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : OptionalTimestampRun intervals reverse node index time enabled before after) :
    StorageLive after ∧ HierarchyMemory after layout parentAddress tree ∧
      Nonempty (TimestampStorage after.owners after.heap intervals reverse) := by
  cases run with
  | skip disabled => exact ⟨live, memory, ⟨storage⟩⟩
  | write allowed run =>
    exact ⟨timestampHeapRun_live live run,
      hierarchy_afterTimestamps memory storage (.step run (.done _)), ⟨timestampStorage_afterRun storage run⟩⟩

@[expose] def intervalSlotRead (heap : Heap) (intervals : Value) (node : Int) (index : Nat) : Option Value := do
  let cell ← readSubscript heap intervals (.integer node)
  readSubscript heap cell (.integer index)

structure EntryClockReads (heap : Heap) (layout : ChildLayout N) (intervals : Value)
    (clock : HybridClock N) (target node : N) : Prop where
  nodeRead : intervalSlotRead heap intervals (layout.label node) 0 = some (.integer (clock.pre node))
  targetRead : intervalSlotRead heap intervals (layout.label target) 0 = some (.integer (clock.pre target))

structure CandidateClockReads (heap : Heap) (layout : ChildLayout N) (intervals : Value)
    (clock : HybridClock N) (node : N) : Prop where
  preRead : intervalSlotRead heap intervals (layout.label node) 0 = some (.integer (clock.pre node))
  postRead : intervalSlotRead heap intervals (layout.label node) 1 = some (.integer (clock.post node))

structure HeapHybridState (N : Type u) where
  storage : OwnedHeap
  control : HybridState N
  buffers : List (Option Nat)

@[expose] def heapHybridInitial (storage : OwnedHeap) (root : N) (clock : HybridClock N) : HeapHybridState N :=
  ⟨storage, hybridInitial root clock, [none]⟩

def enteredSnapshotFrame (frame : HybridFrame N) (snapshot : List N) : HybridFrame N :=
  { frame with children := some snapshot, graph := false }

inductive HeapHybridPrefixStep [DecidableEq N] (layout : ChildLayout N) (intervals reverse : Value) (target : N) :
    HeapHybridState N → HeapHybridState N → Prop where
  | enter {before : HeapHybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {bufferRest : List (Option Nat)} {middle after : OwnedHeap} {snapshot : List N} {token address : Nat}
      (top : before.control.stack = frame :: rest) (buffers : before.buffers = none :: bufferRest)
      (pending : frame.children = none)
      (clockReads : EntryClockReads before.storage.heap layout intervals before.control.clock target frame.node)
      (time : OptionalTimestampRun intervals reverse (layout.label frame.node) 0 before.control.clock.time
        (before.control.clock.pre frame.node ≥ before.control.clock.pre target) before.storage middle)
      (guard : HeapTreeAncestorRun middle.heap (.reference layout.tree) (.integer (layout.label target))
        (.integer (layout.label frame.node)) false)
      (copy : HeapChildCopyRun middle (.reference layout.tree) (layout.label frame.node) token address
        (encodeNodes layout.label snapshot) after) :
      HeapHybridPrefixStep layout intervals reverse target before
        ⟨after, { hybridEntry before.control target frame.node with stack := enteredSnapshotFrame frame snapshot :: rest },
          some address :: bufferRest⟩
  | finish {before : HeapHybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {bufferRest : List (Option Nat)} {children : List N} {address : Nat} {after : OwnedHeap}
      (top : before.control.stack = frame :: rest) (buffers : before.buffers = some address :: bufferRest)
      (initialized : frame.children = some children)
      (array : before.storage.heap address = some (.array (encodeNodes layout.label children)))
      (exhausted : children.length ≤ frame.index)
      (clockRead : intervalSlotRead before.storage.heap intervals (layout.label frame.node) 1 =
        some (.integer (before.control.clock.post frame.node)))
      (time : OptionalTimestampRun intervals reverse (layout.label frame.node) 1 before.control.clock.time
        (before.control.clock.post frame.node ≤ before.control.clock.windowHigh) before.storage after) :
      HeapHybridPrefixStep layout intervals reverse target before
        ⟨after, hybridExit before.control frame.node rest, bufferRest⟩
  | skip {before : HeapHybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {bufferRest : List (Option Nat)} {children : List N} {address : Nat} {child : N}
      (top : before.control.stack = frame :: rest) (buffers : before.buffers = some address :: bufferRest)
      (initialized : frame.children = some children) (mode : frame.graph = false)
      (array : before.storage.heap address = some (.array (encodeNodes layout.label children)))
      (read : readSubscript before.storage.heap (.reference address) (.integer frame.index) = some (.integer (layout.label child)))
      (clockReads : CandidateClockReads before.storage.heap layout intervals before.control.clock child)
      (excluded : ¬ (hybridOverlap before.control.clock child ∧ child ∉ before.control.visited)) :
      HeapHybridPrefixStep layout intervals reverse target before
        ⟨before.storage, { before.control with stack := advanceHybridFrame frame :: rest }, before.buffers⟩
  | push {before : HeapHybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {bufferRest : List (Option Nat)} {children : List N} {address : Nat} {child : N}
      (top : before.control.stack = frame :: rest) (buffers : before.buffers = some address :: bufferRest)
      (initialized : frame.children = some children) (mode : frame.graph = false)
      (array : before.storage.heap address = some (.array (encodeNodes layout.label children)))
      (read : readSubscript before.storage.heap (.reference address) (.integer frame.index) = some (.integer (layout.label child)))
      (clockReads : CandidateClockReads before.storage.heap layout intervals before.control.clock child)
      (overlap : hybridOverlap before.control.clock child) (fresh : child ∉ before.control.visited) :
      HeapHybridPrefixStep layout intervals reverse target before
        ⟨before.storage, { before.control with stack := pendingFrame child :: advanceHybridFrame frame :: rest },
          none :: before.buffers⟩

theorem encoded_arraySelection {heap : Heap} {label : N → Int} {address index : Nat}
    {children : List N} {child : N} (injective : Function.Injective label)
    (array : heap address = some (.array (encodeNodes label children)))
    (read : readSubscript heap (.reference address) (.integer index) = some (.integer (label child))) :
    children[index]? = some child := by
  have selected : (encodeNodes label children)[index]? = some (.integer (label child)) := by
    simpa [readSubscript, array] using read
  rw [encodeNodes, List.getElem?_map] at selected
  cases atIndex : children[index]? with
  | none => simp [atIndex] at selected
  | some node =>
    have equal : node = child := injective (Value.integer.inj (by simpa [atIndex] using selected))
    simp [equal]

theorem heapHybridPrefix_step [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} {intervals reverse : Value} {target : N} {before after : HeapHybridState N}
    (live : StorageLive before.storage) (memory : HierarchyMemory before.storage layout parentAddress tree)
    (storage : TimestampStorage before.storage.owners before.storage.heap intervals reverse)
    (run : HeapHybridPrefixStep layout intervals reverse target before after) :
    HybridTreePrefixStep tree target before.control after.control ∧ StorageLive after.storage ∧
      HierarchyMemory after.storage layout parentAddress tree ∧
      Nonempty (TimestampStorage after.storage.owners after.storage.heap intervals reverse) := by
  cases run with
  | @enter frame rest bufferRest middle after snapshot token address top buffers pending clockReads time guard copy =>
    obtain ⟨middleLive, middleMemory, middleClock⟩ := optionalTimestamp_preserves live memory storage time
    obtain ⟨middleStorage⟩ := middleClock
    have snapshotEqual := heapChildCopyRun_contents middleMemory.children frame.node token address snapshot copy
    have logicalGuard := heapTreeAncestorRun_parent (hierarchyParentMemory middleMemory) target (some frame.node) false guard
    have logicalStep : HybridTreePrefixStep tree target before.control
        { hybridEntry before.control target frame.node with stack := enteredSnapshotFrame frame snapshot :: rest } := by
      simpa [snapshotEqual, enteredSnapshotFrame, enteredTreeFrame] using
        HybridTreePrefixStep.enter (tree := tree) top pending logicalGuard
    cases copy with
    | copy read allocate =>
      exact ⟨logicalStep, allocateOwned_live middleLive allocate,
        hierarchy_afterAllocation middleLive middleMemory allocate,
        ⟨timestampStorage_afterAllocation middleLive middleStorage allocate⟩⟩
  | finish top buffers initialized array exhausted clockRead time =>
    obtain ⟨afterLive, afterMemory, afterClock⟩ := optionalTimestamp_preserves live memory storage time
    exact ⟨.finish top initialized exhausted, afterLive, afterMemory, afterClock⟩
  | skip top buffers initialized mode array read clockReads excluded =>
    exact ⟨.skip top initialized mode (encoded_arraySelection layout.label_injective array read) excluded,
      live, memory, ⟨storage⟩⟩
  | push top buffers initialized mode array read clockReads overlap fresh =>
    exact ⟨.push top initialized mode (encoded_arraySelection layout.label_injective array read) overlap fresh,
      live, memory, ⟨storage⟩⟩

theorem heapHybridPrefix_run [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} {intervals reverse : Value} {target root : N} {initial : OwnedHeap}
    {clock : HybridClock N} {after : HeapHybridState N}
    (live : StorageLive initial) (memory : HierarchyMemory initial layout parentAddress tree)
    (storage : TimestampStorage initial.owners initial.heap intervals reverse)
    (run : Reach (HeapHybridPrefixStep layout intervals reverse target) (heapHybridInitial initial root clock) after) :
    Reach (HybridTreePrefixStep tree target) (hybridInitial root clock) after.control ∧
      StorageLive after.storage ∧ HierarchyMemory after.storage layout parentAddress tree ∧
      Nonempty (TimestampStorage after.storage.owners after.storage.heap intervals reverse) := by
  induction run with
  | refl => exact ⟨.refl, live, memory, ⟨storage⟩⟩
  | @tail middle finish previous step ih =>
    obtain ⟨logical, middleLive, middleMemory, middleClock⟩ := ih
    obtain ⟨currentClock⟩ := middleClock
    obtain ⟨logicalStep, afterLive, afterMemory, afterClock⟩ :=
      heapHybridPrefix_step middleLive middleMemory currentClock step
    exact ⟨.tail logical logicalStep, afterLive, afterMemory, afterClock⟩

theorem heapHybridPrefix_firstGraph [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {tree : HybridTree N} {intervals reverse : Value} {source target root : N} {initial : OwnedHeap}
    {clock : HybridClock N} {state : HeapHybridState N} {middle : OwnedHeap}
    (live : StorageLive initial) (memory : HierarchyMemory initial layout parentAddress tree)
    (storage : TimestampStorage initial.owners initial.heap intervals reverse)
    (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some root) false)
    (run : Reach (HeapHybridPrefixStep layout intervals reverse target) (heapHybridInitial initial root clock) state)
    (frame : HybridFrame N) (rest : List (HybridFrame N)) (top : state.control.stack = frame :: rest)
    (_pending : frame.children = none)
    (_clockReads : EntryClockReads state.storage.heap layout intervals state.control.clock target frame.node)
    (time : OptionalTimestampRun intervals reverse (layout.label frame.node) 0 state.control.clock.time
      (state.control.clock.pre frame.node ≥ state.control.clock.pre target) state.storage middle)
    (guard : HeapTreeAncestorRun middle.heap (.reference layout.tree) (.integer (layout.label target))
      (.integer (layout.label frame.node)) true) :
    frame.node = target ∧ source ∈ state.control.visited ∧
      source ∈ (hybridEntry state.control target frame.node).visited ∧
      target ∈ (hybridEntry state.control target frame.node).visited := by
  obtain ⟨logical, currentLive, currentMemory, currentClock⟩ := heapHybridPrefix_run live memory storage run
  obtain ⟨currentStorage⟩ := currentClock
  obtain ⟨_, middleMemory, _⟩ := optionalTimestamp_preserves currentLive currentMemory currentStorage time
  have actualGuard := heapTreeAncestorRun_parent (hierarchyParentMemory middleMemory) target (some frame.node) true guard
  exact hybridPrefix_firstGraph_target tree source target root consistent targetParent initialGuard
    clock state.control logical frame rest top actualGuard

end LNF.Reducible.DfsD3
