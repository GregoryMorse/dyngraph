module

public import LNF.Reducible.SourceDfsDictionaryUpdate

public section

/-! The COMPLETE copy comprehension is built in a fresh temporary dictionary,
    before update touches the target. Actual source item/list reads supply every
    value. The registry and current backend frames are derived along the trace. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def restoreTemporaryRole : StorageRole := .privateStorage 7

theorem jointBackendStorage_temporaryWrite {before : OwnedHeap} {after : Heap} {tree children intervals reverse temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {key : Int} {value : Value}
    {entries : Int → Option Value} {order : List Int}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (typed : before.heap temporary = some (.dictionary entries order))
    (owned : before.owners temporary = some restoreTemporaryRole)
    (run : dictionaryWrite before.heap (.reference temporary) key value = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  have frame := dictionaryWrite_roleFrame typed owned run
  obtain ⟨clock⟩ := storage.clock
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (dictionaryWrite_dictionaryMutation run)
  exact ⟨live storage.live, fields,
    childRegistry_afterRole storage.children frame (by simp [restoreTemporaryRole]) (by intro node; simp [restoreTemporaryRole]),
    ⟨timestampStorage_afterRoleFrame clock frame (by simp [restoreTemporaryRole])⟩,
    graphSource_afterRoleFrame storage.graph frame (by decide) (by decide)⟩

theorem jointBackendStorage_temporaryCopy {before after : OwnedHeap} {tree children intervals reverse temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {source : Value} {key : Int} {address : Nat} {role : StorageRole}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (typed : ∃ entries order, before.heap temporary = some (.dictionary entries order))
    (owned : before.owners temporary = some restoreTemporaryRole)
    (run : OwnedArrayCopyStoreRun before source (.reference temporary) key address role after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors ∧
      after.owners temporary = some restoreTemporaryRole := by
  cases run with
  | copy reference read allocate assign =>
    have allocated := jointBackendStorage_allocate storage allocate
    have nextTyped := dictionaryType_allocate typed allocate
    have nextOwned := (allocateOwned_old_frame storage.live owned allocate).2.trans owned
    obtain ⟨entries, order, dictionary⟩ := nextTyped
    exact ⟨jointBackendStorage_temporaryWrite allocated dictionary nextOwned assign, nextOwned⟩

inductive DictionaryListCopyLoop (source temporary : Nat) (family : Int → StorageRole) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : DictionaryListCopyLoop source temporary family [] state state
  | step {key : Int} {keys : List Int} {before middle after : OwnedHeap} {value : Value} {address : Nat}
      (item : readSubscript before.heap (.reference source) (.integer key) = some value)
      (copy : OwnedArrayCopyStoreRun before value (.reference temporary) key address (family key) middle)
      (tail : DictionaryListCopyLoop source temporary family keys middle after) :
      DictionaryListCopyLoop source temporary family (key :: keys) before after

theorem dictionaryListCopyLoop_projection {before after : OwnedHeap} {tree children intervals reverse source temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {family : Int → StorageRole} {keys : List Int}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (registry : ArrayCellRegistry before temporary family) (owned : before.owners temporary = some restoreTemporaryRole)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors ∧
      ArrayCellRegistry after temporary family ∧ after.owners temporary = some restoreTemporaryRole := by
  induction run with
  | done => exact ⟨storage, registry, owned⟩
  | step item copy tail ih =>
    obtain ⟨nextStorage, nextOwner⟩ := jointBackendStorage_temporaryCopy storage registry.typed owned copy
    exact ih nextStorage (arrayCellRegistry_copyStore storage.live registry copy) nextOwner

inductive SourceListComprehensionRun (source temporary : Nat) (family : Int → StorageRole)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | build {entries : Int → Option Value} {order : List Int} {allocated after : OwnedHeap}
      (items : before.heap source = some (.dictionary entries order))
      (allocate : allocateOwned before temporary restoreTemporaryRole (.dictionary (fun _ => none) []) = some allocated)
      (loop : DictionaryListCopyLoop source temporary family order allocated after) :
      SourceListComprehensionRun source temporary family before after

theorem sourceListComprehension_projection {before after : OwnedHeap} {tree children intervals reverse source temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {family : Int → StorageRole}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : SourceListComprehensionRun source temporary family before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors ∧
      ArrayCellRegistry after temporary family ∧ after.owners temporary = some restoreTemporaryRole := by
  cases run with
  | build items allocate loop =>
    exact dictionaryListCopyLoop_projection (jointBackendStorage_allocate storage allocate)
      (arrayCellRegistry_empty allocate) (allocateOwned_new_role allocate).1 loop

theorem dictionaryListCopyLoop_attributeFrame {before after : OwnedHeap} {tree source temporary : Nat}
    {entries : String → Option Value} {order : List String} {keys : List Int} {family : Int → StorageRole}
    (typed : before.heap tree = some (.attributes entries order))
    (run : DictionaryListCopyLoop source temporary family keys before after) : after.heap tree = before.heap tree := by
  induction run with
  | done => rfl
  | step item copy tail ih =>
    have frame := ownedArrayCopyStore_attributeObjectFrame typed copy
    exact (ih (frame.trans typed)).trans frame

theorem sourceListComprehension_attributeFrame {before after : OwnedHeap} {tree source temporary : Nat}
    {entries : String → Option Value} {order : List String} {family : Int → StorageRole}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceListComprehensionRun source temporary family before after) : after.heap tree = before.heap tree := by
  cases run with
  | build items allocate loop =>
    have frame := allocateOwned_existingObjects allocate tree _ typed
    exact (dictionaryListCopyLoop_attributeFrame (frame.trans typed) loop).trans frame

theorem dictionaryListCopyLoop_dictionaryType {before after : OwnedHeap} {dictionary source temporary : Nat}
    {keys : List Int} {family : Int → StorageRole}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | step item copy tail ih => exact ih (dictionaryType_ownedArrayCopy typed copy)

theorem sourceListComprehension_dictionaryType {before after : OwnedHeap} {dictionary source temporary : Nat}
    {family : Int → StorageRole}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceListComprehensionRun source temporary family before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | build items allocate loop => exact dictionaryListCopyLoop_dictionaryType (dictionaryType_allocate typed allocate) loop

theorem dictionaryWrite_addressFrame {heap after : Heap} {target address : Nat} {key : Int} {value : Value}
    (run : dictionaryWrite heap (.reference target) key value = some after) (different : address ≠ target) :
    after address = heap address := by
  cases typed : heap target <;> simp [dictionaryWrite, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  exact replaceObject_other _ _ _ _ different

theorem dictionaryListCopyLoop_sourceFrame {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    {keys : List Int} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap source = some (.dictionary entries order)) (different : source ≠ temporary)
    (run : DictionaryListCopyLoop source temporary family keys before after) : after.heap source = before.heap source := by
  induction run with
  | done => rfl
  | step item copy tail ih =>
    cases copy with
    | copy reference read allocate assign =>
      have frame := (dictionaryWrite_addressFrame assign different).trans (allocateOwned_existingObjects allocate _ _ typed)
      exact (ih (frame.trans typed)).trans frame

theorem sourceListComprehension_sourceFrame {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    (run : SourceListComprehensionRun source temporary family before after) : after.heap source = before.heap source := by
  cases run with
  | build items allocate loop =>
    have fresh := allocateOwned_fresh allocate
    have different : source ≠ temporary := by
      intro same
      rw [← same, items] at fresh
      cases fresh
    have frame := allocateOwned_existingObjects allocate _ _ items
    exact (dictionaryListCopyLoop_sourceFrame (frame.trans items) different loop).trans frame

end LNF.Reducible.DfsD3
