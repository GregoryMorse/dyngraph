module

public import LNF.Reducible.SourceUfGraphRegistrationMemory

public section

/-! Literal UF add_node loop dictionary assignments and final work increment.
    The makeSet call intervenes before work; these source segments are kept
    separate for full caller composition. NONHEADER is the frozen integer 0.
    Frames derive native writes and BEFORE receiver ownership, not AFTER data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfLoopRegistrationRun (self parents types : Nat) (node : Int) : OwnedHeap → OwnedHeap → Prop
  | assign {before : OwnedHeap} {parentHeap typeHeap : Heap}
      (parentRead : readAttribute before.heap (.reference self) "loopParent" = some (.reference parents))
      (parentWrite : dictionaryWrite before.heap (.reference parents) node (.integer 0) = some parentHeap)
      (typeRead : readAttribute parentHeap (.reference self) "looptype" = some (.reference types))
      (typeWrite : dictionaryWrite parentHeap (.reference types) node (.integer 0) = some typeHeap) :
      SourceUfLoopRegistrationRun self parents types node before ⟨typeHeap,before.owners⟩

inductive SourceUfRegistrationWorkRun (self : Nat) : OwnedHeap → OwnedHeap → Prop
  | increment {before after : OwnedHeap} {work : Int}
      (read : readAttribute before.heap (.reference self) "work" = some (.integer work))
      (write : ownedTreeAttributeAssign before self "work" (.integer (work + 1)) = some after) :
      SourceUfRegistrationWorkRun self before after

theorem sourceUfAttributeAssign_payloadFrame {before after : OwnedHeap} {self : Nat}
    {name : String} {value : Value} {role : StorageRole}
    (owned : before.owners self = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    SnapshotPayloadFrame before after := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap self <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rename_i entries order
  have heapFrame : RoleHeapFrame before.owners before.heap after.heap role := by
    rw [← actual]
    exact replaceOwned_roleFrame _ owned
  intro address addressRole original member
  have different : addressRole ≠ role := by
    intro same
    exact excluded (same ▸ member)
  exact ⟨heapFrame address addressRole original different,
    congrFun (ownedTreeAttributeAssign_owners run) address⟩

theorem sourceUfLoopRegistration_payloadFrame {before after : OwnedHeap}
    {self parents types : Nat} {node : Int} {parentRole typeRole : StorageRole}
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (run : SourceUfLoopRegistrationRun self parents types node before after) :
    SnapshotPayloadFrame before after := by
  cases run with
  | assign parentRead parentWrite typeRead typeWrite =>
    exact snapshotPayloadFrame_trans (snapshotDictionaryWrite_frame parentOwned parentExcluded parentWrite)
      (snapshotDictionaryWrite_frame typeOwned typeExcluded typeWrite)

theorem sourceUfLoopRegistration_savedMemoryFrame {before after : OwnedHeap}
    {self parents types : Nat} {node : Int} {parentRole typeRole : StorageRole} {saved : UfInsertionSaved}
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceUfLoopRegistrationRun self parents types node before after) :
    UfInsertionSavedMemory after saved :=
  ufInsertionSavedMemory_payloadFrame memory
    (sourceUfLoopRegistration_payloadFrame parentOwned typeOwned parentExcluded typeExcluded run)

theorem sourceUfRegistrationWork_savedMemoryFrame {before after : OwnedHeap}
    {self : Nat} {role : StorageRole} {saved : UfInsertionSaved}
    (owned : before.owners self = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceUfRegistrationWorkRun self before after) : UfInsertionSavedMemory after saved := by
  cases run with
  | increment read write =>
    exact ufInsertionSavedMemory_payloadFrame memory (sourceUfAttributeAssign_payloadFrame owned excluded write)

theorem sourceUfRegistrationWork_value {before after : OwnedHeap} {self : Nat}
    (run : SourceUfRegistrationWorkRun self before after) :
    ∃ work : Int, readAttribute before.heap (.reference self) "work" = some (.integer work) ∧
      readAttribute after.heap (.reference self) "work" = some (.integer (work + 1)) := by
  cases run with
  | increment read write =>
    exact ⟨_,read,by rw [ufAttributeAssign_read write "work"]; simp⟩

end LNF.Reducible.DfsD3
