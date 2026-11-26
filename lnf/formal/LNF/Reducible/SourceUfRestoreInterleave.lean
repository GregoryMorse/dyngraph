module

public import LNF.Reducible.SourceUfRestorePrefix
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Literal pred/root/optional-level restore between the old-row blocks.
    Ordinary field owners distinguish the root slice from child rows and
    saved private arrays. All frames follow actual native mutations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfShallowRestore_owners {before after : OwnedHeap} {target source : Nat}
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    after.owners = before.owners := by
  cases run
  rfl

theorem sourceUfOptionalLevel_privateFrame {before after : OwnedHeap} {tree : Nat} {source : Value}
    (registry : TreeFieldRegistry before tree)
    (run : SourceOptionalLevelRestoreRun tree source before after) : PrivateStorageFrame before after := by
  cases run with
  | skipped => exact fun _ _ _ => ⟨rfl,rfl⟩
  | enabled field restore =>
    exact sourceShallowRestore_privateFrame
      (treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) field)
      (by intro token; simp) restore

inductive SourceUfDfsInterleaveRun (tree : Nat) (snapshot : DfsRestoreInputs)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {parent root : Nat} {parentRestored after : OwnedHeap} {sliced : Heap}
      (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parent))
      (pred : SourceShallowDictionaryRestoreRun parent snapshot.parents before parentRestored)
      (rootField : readAttribute parentRestored.heap (.reference tree) "root_succ" = some (.reference root))
      (roots : arraySliceAssign parentRestored.heap (.reference root) (.reference snapshot.roots) = some sliced)
      (level : SourceOptionalLevelRestoreRun tree snapshot.level ⟨sliced,parentRestored.owners⟩ after) :
      SourceUfDfsInterleaveRun tree snapshot before after

theorem sourceUfInterleave_arrayFrame {before after : OwnedHeap} {tree address : Nat}
    {snapshot : DfsRestoreInputs} {values : List Value} {role : StorageRole}
    (registry : TreeFieldRegistry before tree)
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some role) (nonRoot : role ≠ .rootChildren)
    (run : SourceUfDfsInterleaveRun tree snapshot before after) :
    after.heap address = before.heap address := by
  obtain ⟨entries,order,treeTyped⟩ := registry.attributes
  cases run with
  | @restore parent root parentRestored after sliced parentField pred rootField roots level =>
    have treeFrame := sourceShallowRestore_attributeFrame treeTyped pred
    have rootAtBefore : readAttribute before.heap (.reference tree) "root_succ" = some (.reference root) := by
      simpa only [readAttribute,treeFrame] using rootField
    have rootOwned := treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) rootAtBefore
    have different : address ≠ root := by
      intro same
      have sameOwner := owned
      rw [same,rootOwned] at sameOwner
      exact nonRoot (Option.some.inj sameOwner).symm
    have first := sourceShallowRestore_arrayFrame typed pred
    have second := restoreSlice_otherArray different roots
    have third := sourceOptionalLevelRestore_arrayFrame (second.trans (first.trans typed)) level
    exact third.trans (second.trans first)

theorem sourceUfInterleave_privateFrame {before after : OwnedHeap} {tree : Nat}
    {snapshot : DfsRestoreInputs} (registry : TreeFieldRegistry before tree)
    (run : SourceUfDfsInterleaveRun tree snapshot before after) : PrivateStorageFrame before after := by
  obtain ⟨entries,order,treeTyped⟩ := registry.attributes
  cases run with
  | @restore parent root parentRestored after sliced parentField pred rootField roots level =>
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
    have first := sourceShallowRestore_privateFrame parentOwned (by intro token; simp) pred
    have treeFrame := sourceShallowRestore_attributeFrame treeTyped pred
    have rootAtBefore : readAttribute before.heap (.reference tree) "root_succ" = some (.reference root) := by
      simpa only [readAttribute,treeFrame] using rootField
    have rootOwned := treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) rootAtBefore
    have owners := sourceUfShallowRestore_owners pred
    have currentRootOwned : _ := rootOwned
    rw [← owners] at currentRootOwned
    have second := restoreSlice_privateFrame currentRootOwned (by intro token; simp) roots
    have sliceTree := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (treeFrame.trans treeTyped)
    have currentRegistry : TreeFieldRegistry ⟨sliced,before.owners⟩ tree :=
      treeFieldRegistry_heapFrame registry (sliceTree.trans treeFrame)
    have registryAfter : TreeFieldRegistry ⟨sliced,parentRestored.owners⟩ tree := by
      simpa only [owners] using currentRegistry
    have third := sourceUfOptionalLevel_privateFrame registryAfter level
    exact privateStorageFrame_trans (privateStorageFrame_trans first second) third

theorem sourceUfInsertionRestore_interleavedRowsFrame {before after : OwnedHeap}
    {tree savedIntervalRows : Nat} {snapshot : DfsRestoreInputs} {rows intervalRows : List UfSavedRow}
    (registry : TreeFieldRegistry before tree)
    (childReads : UfOriginalRowsReads before.heap rows)
    (childOwners : ∀ row, row ∈ rows → before.owners row.row = some (.childList row.key))
    (savedDictionaryOwner : before.owners savedIntervalRows = some (.privateStorage 30))
    (savedArrayOwners : ∀ row, row ∈ intervalRows → before.owners row.source = some (.privateStorage 34))
    (run : SourceUfDfsInterleaveRun tree snapshot before after) :
    UfOriginalRowsReads after.heap rows ∧
    after.heap savedIntervalRows = before.heap savedIntervalRows ∧
    (∀ row, row ∈ intervalRows → after.heap row.source = before.heap row.source) := by
  have savedFrame := sourceUfInterleave_privateFrame registry run
  refine ⟨?_,(savedFrame _ _ savedDictionaryOwner).1,?_⟩
  · intro row member
    exact (sourceUfInterleave_arrayFrame registry (childReads row member) (childOwners row member)
      (by simp) run).trans (childReads row member)
  · intro row member
    exact (savedFrame _ _ (savedArrayOwners row member)).1

end LNF.Reducible.DfsD3
