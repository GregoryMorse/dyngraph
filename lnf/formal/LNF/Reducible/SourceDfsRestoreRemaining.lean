module

public import LNF.Reducible.SourceDfsRestoreCopiedDictionary

public section

/-! Literal shallow clear/update, root list slice assignment and conditional
    level restore. These construct mutation footprints from successful native
    operations and actual field reads; no correct after payload is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem treeFieldRegistry_readOwner {state : OwnedHeap} {tree address : Nat} {name : String} {role : StorageRole}
    (fields : TreeFieldRegistry state tree) (declared : treePointerFieldRole name = some role)
    (read : readAttribute state.heap (.reference tree) name = some (.reference address)) : state.owners address = some role := by
  obtain ⟨location, reference, owned⟩ := fields.fields name role declared _ read
  have same : address = location := Value.reference.inj reference
  simpa [same] using owned

theorem jointBackendStorage_auxiliaryClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse address : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {role : StorageRole}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (owned : before.owners address = some role) (allowed : AuxiliaryDictionaryRole role)
    (run : dictionaryClear before.heap (.reference address) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  have actual := run
  cases typed : before.heap address <;> simp [dictionaryClear, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [dictionaryClear_result typed actual]
  exact jointBackendStorage_auxiliaryDictionary storage (.change typed owned allowed)

theorem jointBackendStorage_auxiliaryUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse target source : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {role : StorageRole}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (owned : before.owners target = some role) (allowed : AuxiliaryDictionaryRole role)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  have actual := run
  cases typed : before.heap target <;> simp [dictionaryUpdate, typed] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceRead : before.heap source <;> simp [sourceRead] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [dictionaryUpdate_result typed sourceRead actual]
  exact jointBackendStorage_auxiliaryDictionary storage (.change typed owned allowed)

inductive SourceShallowDictionaryRestoreRun (target source : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {cleared after : Heap}
      (clear : dictionaryClear before.heap (.reference target) = some cleared)
      (update : dictionaryUpdate cleared (.reference target) (.reference source) = some after) :
      SourceShallowDictionaryRestoreRun target source before ⟨after, before.owners⟩

theorem sourceShallowRestore_projection {before after : OwnedHeap} {tree children intervals reverse target source : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {role : StorageRole}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (owned : before.owners target = some role) (allowed : AuxiliaryDictionaryRole role)
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | @restore cleared afterHeap clear update =>
    exact jointBackendStorage_auxiliaryUpdate (before := ⟨cleared, before.owners⟩)
      (jointBackendStorage_auxiliaryClear storage owned allowed clear) owned allowed update

theorem sourceShallowRestore_attributeFrame {before after : OwnedHeap} {tree target source : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceShallowDictionaryRestoreRun target source before after) : after.heap tree = before.heap tree := by
  cases run with
  | restore clear update =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryClear_mutation clear)
    exact (dictionaryMutation_attributeObjectFrame (frame.trans typed) (dictionaryUpdate_dictionaryMutation update)).trans frame

theorem sourceShallowRestore_dictionaryType {before after : OwnedHeap} {dictionary target source : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | restore clear update =>
    exact dictionaryType_dictionaryMutation (dictionaryType_dictionaryMutation typed (dictionaryClear_mutation clear))
      (dictionaryUpdate_dictionaryMutation update)

@[expose] def arraySliceAssign (heap : Heap) (target source : Value) : Option Heap :=
  match target, source with
  | .reference targetAddress, .reference sourceAddress =>
    match heap targetAddress, heap sourceAddress with
    | some (.array _), some (.array values) => some (replaceObject heap targetAddress (.array values))
    | _, _ => none
  | _, _ => none

theorem arraySliceAssign_mutation {heap after : Heap} {target source : Value}
    (run : arraySliceAssign heap target source = some after) : ArrayMutation heap after := by
  cases target <;> simp [arraySliceAssign] at run
  rename_i targetAddress
  cases source <;> simp [arraySliceAssign] at run
  rename_i sourceAddress
  cases typed : heap targetAddress <;> simp [typed] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : heap sourceAddress <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [← run]
  exact .change typed

inductive SourceOptionalLevelRestoreRun (tree : Nat) : Value → OwnedHeap → OwnedHeap → Prop where
  | skipped (state : OwnedHeap) : SourceOptionalLevelRestoreRun tree .none state state
  | enabled {before after : OwnedHeap} {target source : Nat}
      (field : readAttribute before.heap (.reference tree) "level" = some (.reference target))
      (restore : SourceShallowDictionaryRestoreRun target source before after) :
      SourceOptionalLevelRestoreRun tree (.reference source) before after

theorem sourceOptionalLevelRestore_projection {before after : OwnedHeap} {tree children intervals reverse : Nat} {source : Value}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : SourceOptionalLevelRestoreRun tree source before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | skipped => exact storage
  | enabled field restore =>
    exact sourceShallowRestore_projection storage (treeFieldRegistry_readOwner storage.fields (by decide) field)
      AuxiliaryDictionaryRole.level restore

theorem sourceOptionalLevelRestore_attributeFrame {before after : OwnedHeap} {tree : Nat} {source : Value}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.heap tree = before.heap tree := by
  cases run with
  | skipped => rfl
  | enabled field restore => exact sourceShallowRestore_attributeFrame typed restore

theorem sourceOptionalLevelRestore_dictionaryType {before after : OwnedHeap} {tree dictionary : Nat} {source : Value}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceOptionalLevelRestoreRun tree source before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | skipped => exact typed
  | enabled field restore => exact sourceShallowRestore_dictionaryType typed restore

end LNF.Reducible.DfsD3
