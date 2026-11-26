module

public import LNF.Reducible.SourceDfsLcaHeap
public import LNF.Reducible.SourceDfsTreeClockFrame

public section

/-! Decode the exact ordered list mutations into node lists. Snapshot contents
    are derived from actual Tree field/dictionary/list reads and fresh copying,
    never supplied as a correct after-child/path certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem encodeNodes_injective (label : N → Int) (injective : Function.Injective label) :
    Function.Injective (encodeNodes label) := by
  intro first second same
  apply (List.map_inj_right (fun x y equal => injective (Value.integer.inj equal))).mp
  exact same

theorem encodeNodes_append (label : N → Int) (first second : List N) :
    encodeNodes label (first ++ second) = encodeNodes label first ++ encodeNodes label second := by
  simp [encodeNodes]

theorem encodeNodes_erase [DecidableEq N] (label : N → Int) (injective : Function.Injective label)
    (nodes : List N) (target : N) :
    (encodeNodes label nodes).erase (.integer (label target)) = encodeNodes label (nodes.erase target) := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    by_cases same : node = target
    · subst node
      simp [encodeNodes]
    · have encodedDifferent : Value.integer (label node) ≠ .integer (label target) := by
        intro equal; exact same (injective (Value.integer.inj equal))
      have leftTail : (Value.integer (label node) :: encodeNodes label rest).erase (.integer (label target)) =
          .integer (label node) :: (encodeNodes label rest).erase (.integer (label target)) :=
        List.erase_cons_tail (by simpa using encodedDifferent)
      have rightTail : (node :: rest).erase target = node :: rest.erase target :=
        List.erase_cons_tail (by simpa using same)
      change (Value.integer (label node) :: encodeNodes label rest).erase (.integer (label target)) =
        encodeNodes label ((node :: rest).erase target)
      rw [leftTail, rightTail]
      exact congrArg (List.cons (.integer (label node))) ih

@[expose] def encodedChildren (layout : ChildLayout N) (children : N → List N) : N → List Value :=
  fun node => encodeNodes layout.label (children node)

@[expose] def changedNodeChildren [DecidableEq N] (children : N → List N) (node : N) (values : List N) : N → List N :=
  fun current => if current = node then values else children current

@[expose] def removeNodeChildren [DecidableEq N] (children : N → List N) (root source target : N) : N → List N :=
  if source = root then children else
    let first := changedNodeChildren children root (children root ++ [target])
    changedNodeChildren first source ((first source).erase target)

@[expose] def addNodeChildren [DecidableEq N] (children : N → List N) (root source target : N) : N → List N :=
  if source = root then children else
    let first := changedNodeChildren children root ((children root).erase target)
    changedNodeChildren first source (first source ++ [target])

@[expose] def initialNodeChildren [DecidableEq N] (children : N → List N) (root oldParent source target : N) : N → List N :=
  addNodeChildren (removeNodeChildren children root oldParent target) root source target

theorem encoded_removeNodeChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List N)
    (root source target : N) :
    removeCoreChildren layout (encodedChildren layout children) root source target =
      encodedChildren layout (removeNodeChildren children root source target) := by
  funext node
  by_cases virtual : source = root
  · simp [removeCoreChildren, removeNodeChildren, virtual]
  · by_cases atSource : node = source <;> by_cases atRoot : node = root <;>
      simp [removeCoreChildren, removeNodeChildren, virtual, encodedChildren, changedChildren,
        changedNodeChildren, atSource, atRoot, Ne.symm virtual, encodeNodes_append,
        encodeNodes_erase layout.label layout.label_injective] <;> simp [encodeNodes]

theorem encoded_addNodeChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List N)
    (root source target : N) :
    addCoreChildren layout (encodedChildren layout children) root source target =
      encodedChildren layout (addNodeChildren children root source target) := by
  funext node
  by_cases virtual : source = root
  · simp [addCoreChildren, addNodeChildren, virtual]
  · by_cases atSource : node = source <;> by_cases atRoot : node = root <;>
      simp [addCoreChildren, addNodeChildren, virtual, encodedChildren, changedChildren,
        changedNodeChildren, atSource, atRoot, Ne.symm virtual, encodeNodes_append,
        encodeNodes_erase layout.label layout.label_injective] <;> simp [encodeNodes]

theorem encoded_initialNodeChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List N)
    (root oldParent source target : N) :
    initialReparentChildren layout (encodedChildren layout children) root oldParent source target =
      encodedChildren layout (initialNodeChildren children root oldParent source target) := by
  rw [initialReparentChildren, encoded_removeNodeChildren, encoded_addNodeChildren]
  rfl

theorem encodedChildConsistency_decoded {layout : ChildLayout N} {parent : N → Option N}
    {children : N → List N} (consistent : EncodedChildConsistency layout parent (encodedChildren layout children)) :
    ∀ node child, child ∈ children node → parent child = some node := by
  intro node child member
  exact consistent node child ((encodeNodes_member layout.label layout.label_injective child (children node)).mpr member)

inductive ChildSnapshotRead (heap : Heap) (tree : Value) (node : Int) (snapshot : List Value) : Prop where
  | read {dictionary : Value} {cell : Nat}
      (fieldRead : readAttribute heap tree "succ" = some dictionary)
      (cellRead : readSubscript heap dictionary (.integer node) = some (.reference cell))
      (arrayRead : heap cell = some (.array snapshot)) : ChildSnapshotRead heap tree node snapshot

theorem childSnapshotRead_contents {owners : StorageOwners} {heap : Heap} {layout : ChildLayout N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children) (node : N)
    (snapshot : List Value) (read : ChildSnapshotRead heap (.reference layout.tree) (layout.label node) snapshot) :
    snapshot = children node := by
  cases read with
  | @read dictionary cell fieldRead cellRead arrayRead =>
    have dictionaryEqual : dictionary = .reference layout.dictionary :=
      Option.some.inj (fieldRead.symm.trans memory.fieldRead)
    rw [dictionaryEqual] at cellRead
    have cellEqual : cell = layout.cell node :=
      Value.reference.inj (Option.some.inj (cellRead.symm.trans (memory.cellRead node)))
    rw [cellEqual, memory.arrays node] at arrayRead
    exact Object.array.inj (Option.some.inj arrayRead.symm)

inductive HeapChildCopyRun (before : OwnedHeap) (tree : Value) (node : Int)
    (token address : Nat) (snapshot : List Value) : OwnedHeap → Prop where
  | copy {after : OwnedHeap} (read : ChildSnapshotRead before.heap tree node snapshot)
      (allocate : allocateOwned before address (.privateStorage token) (.array snapshot) = some after) :
      HeapChildCopyRun before tree node token address snapshot after

theorem heapChildCopyRun_contents {before after : OwnedHeap} {layout : ChildLayout N}
    {children : N → List N} (memory : ChildMemory before.owners before.heap layout (encodedChildren layout children))
    (node : N) (token address : Nat) (snapshot : List N)
    (run : HeapChildCopyRun before (.reference layout.tree) (layout.label node) token address
      (encodeNodes layout.label snapshot) after) : snapshot = children node := by
  cases run with
  | copy read allocate =>
    exact encodeNodes_injective layout.label layout.label_injective (childSnapshotRead_contents memory node _ read)

theorem childMemory_afterAllocation {before after : OwnedHeap} {layout : ChildLayout N}
    {children : N → List Value} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (memory : ChildMemory before.owners before.heap layout children)
    (run : allocateOwned before address role object = some after) :
    ChildMemory after.owners after.heap layout children := by
  obtain ⟨entries, order, dictionary⟩ := memory.dictionaryTyped
  have treeFrame := allocateOwned_old_frame live memory.treeOwned run
  have dictFrame := allocateOwned_old_frame live memory.dictionaryOwned run
  refine { fieldRead := ?_, dictionaryTyped := ⟨entries, order, dictFrame.1.trans dictionary⟩
           cellRead := ?_, arrays := ?_, treeOwned := treeFrame.2.trans memory.treeOwned
           dictionaryOwned := dictFrame.2.trans memory.dictionaryOwned, cellsOwned := ?_ }
  · simpa only [readAttribute, treeFrame.1] using memory.fieldRead
  · intro node
    simpa only [readSubscript, dictFrame.1] using memory.cellRead node
  · intro node
    exact (allocateOwned_old_frame live (memory.cellsOwned node) run).1.trans (memory.arrays node)
  · intro node
    exact (allocateOwned_old_frame live (memory.cellsOwned node) run).2.trans (memory.cellsOwned node)

theorem heapChildCopyRun_childMemory {before after : OwnedHeap} {layout : ChildLayout N}
    {children : N → List Value} {node : Int} {token address : Nat} {snapshot : List Value}
    (live : StorageLive before) (memory : ChildMemory before.owners before.heap layout children)
    (run : HeapChildCopyRun before (.reference layout.tree) node token address snapshot after) :
    ChildMemory after.owners after.heap layout children := by
  cases run with
  | copy read allocate => exact childMemory_afterAllocation live memory allocate

end LNF.Reducible.DfsD3
