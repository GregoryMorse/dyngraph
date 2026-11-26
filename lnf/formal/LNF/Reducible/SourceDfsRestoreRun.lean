module

public import LNF.Reducible.SourceDfsRestoreRemaining

public section

/-! All six literal restore fields in source order. The input references are
    ordinary unpacked snapshot values, not a correct snapshot certificate.
    Both complete copy comprehensions precede their target bulk updates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure DfsRestoreInputs where
  children : Nat
  parents : Nat
  roots : Nat
  level : Value
  intervals : Nat
  reverse : Nat

inductive SourceDfsRestoreRun (tree children intervals reverse : Nat) (snapshot : DfsRestoreInputs)
    (childTemporary intervalTemporary : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {childRestored parentRestored leveled intervalRestored after : OwnedHeap}
      {sliced : Heap} {parent rootChildren : Nat}
      (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
      (child : SourceCopiedDictionaryRestoreRun children snapshot.children childTemporary StorageRole.childList before childRestored)
      (parentField : readAttribute childRestored.heap (.reference tree) "pred" = some (.reference parent))
      (pred : SourceShallowDictionaryRestoreRun parent snapshot.parents childRestored parentRestored)
      (rootField : readAttribute parentRestored.heap (.reference tree) "root_succ" = some (.reference rootChildren))
      (roots : arraySliceAssign parentRestored.heap (.reference rootChildren) (.reference snapshot.roots) = some sliced)
      (level : SourceOptionalLevelRestoreRun tree snapshot.level ⟨sliced, parentRestored.owners⟩ leveled)
      (clock : SourceCopiedDictionaryRestoreRun intervals snapshot.intervals intervalTemporary StorageRole.intervalList leveled intervalRestored)
      (rev : SourceShallowDictionaryRestoreRun reverse snapshot.reverse intervalRestored after) :
      SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after

theorem sourceDfsRestore_projection {before after : OwnedHeap} {tree children intervals reverse childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have childStorage := sourceCopiedChildRestore_projection storage child
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.fields (by decide) parentField
    have parentStorage := sourceShallowRestore_projection childStorage parentOwner AuxiliaryDictionaryRole.parent pred
    have rootStorage := jointBackendStorage_array parentStorage (arraySliceAssign_mutation roots)
    have levelStorage := sourceOptionalLevelRestore_projection rootStorage level
    have intervalStorage := sourceCopiedIntervalRestore_projection levelStorage clock
    obtain ⟨events⟩ := intervalStorage.clock
    have same : reverse = events.reverseAddress := Value.reference.inj events.reverseReference
    have reverseOwner : intervalRestored.owners reverse = some .reverseDictionary := by simpa [same] using events.reverseOwned
    exact sourceShallowRestore_projection intervalStorage reverseOwner AuxiliaryDictionaryRole.reverse rev

theorem sourceDfsRestore_attributeFrame {before after : OwnedHeap} {tree children intervals reverse childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    after.heap tree = before.heap tree := by
  cases run with
  | restore childField child parentField pred rootField roots level clock rev =>
    have first := sourceCopiedRestore_attributeFrame typed child
    have second := sourceShallowRestore_attributeFrame (first.trans typed) pred
    have third := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (second.trans (first.trans typed))
    have fourth := sourceOptionalLevelRestore_attributeFrame (third.trans (second.trans (first.trans typed))) level
    have fifth := sourceCopiedRestore_attributeFrame (fourth.trans (third.trans (second.trans (first.trans typed)))) clock
    have sixth := sourceShallowRestore_attributeFrame (fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed))))) rev
    exact sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans first))))

theorem sourceDfsRestore_dictionaryType {before after : OwnedHeap} {tree children intervals reverse childTemporary intervalTemporary dictionary : Nat}
    {snapshot : DfsRestoreInputs}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | restore childField child parentField pred rootField roots level clock rev =>
    exact sourceShallowRestore_dictionaryType
      (sourceCopiedRestore_dictionaryType
        (sourceOptionalLevelRestore_dictionaryType
          (dictionaryType_arrayMutation
            (sourceShallowRestore_dictionaryType (sourceCopiedRestore_dictionaryType typed child) pred)
            (arraySliceAssign_mutation roots)) level) clock) rev

end LNF.Reducible.DfsD3
