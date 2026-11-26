module

public import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Actual all-six restore composition. Ordinary CURRENT saved-source reads,
    native key completeness, Boolean depth mode and constructed before storage
    suffice. Every later target/source frame is derived through SAME heaps.
    Protection during an intervening caller probe remains a separate claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDfsRestore_targetData {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (childUnique : data.childOrder.Nodup) (childComplete : ∀ key, data.children key ≠ none → key ∈ data.childOrder)
    (intervalUnique : data.intervalOrder.Nodup) (intervalComplete : ∀ key, data.intervals key ≠ none → key ∈ data.intervalOrder)
    (mode : SnapshotDepthMode before.heap tree data.level)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree := by
  have full := run
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := storage.core.fields.attributes
  have treeFinal := sourceDfsRestore_attributeFrame treeTyped full
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have p1 := sourceCopiedChildRestore_privateFrame storage child
    have s1 := sourceCopiedChildRestore_maintained storage child
    have m1 := snapshotSavedMemory_privateFrame saved p1
    have d1 := snapshotContents_privateFrame saved contents p1
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) s1.core.fields (by decide) parentField
    have p2 := sourceShallowRestore_privateFrame parentOwner (by intro token; simp) pred
    have s2 := sourceShallowRestore_maintained s1 parentOwner MaintainedAuxiliaryRole.parent pred
    have m2 := snapshotSavedMemory_privateFrame m1 p2
    have d2 := snapshotContents_privateFrame m1 d1 p2
    have rootOwner := treeFieldRegistry_readOwner (role := .rootChildren) s2.core.fields (by decide) rootField
    have p3 := restoreSlice_privateFrame rootOwner (by intro token; simp) roots
    have s3 := maintainedStorage_array s2 (arraySliceAssign_mutation roots)
    have m3 := snapshotSavedMemory_privateFrame m2 p3
    have d3 := snapshotContents_privateFrame m2 d2 p3
    have p4 := sourceOptionalLevelRestore_privateFrame s3 level
    have s4 := sourceOptionalLevelRestore_maintained s3 level
    have m4 := snapshotSavedMemory_privateFrame m3 p4
    have d4 := snapshotContents_privateFrame m3 d3 p4
    have p5 := sourceCopiedIntervalRestore_privateFrame s4 clock
    have s5 := sourceCopiedIntervalRestore_maintained s4 clock
    have m5 := snapshotSavedMemory_privateFrame m4 p5
    have d5 := snapshotContents_privateFrame m4 d4 p5
    obtain ⟨events⟩ := s5.core.clock
    have reverseOwner : intervalRestored.owners reverse = some .reverseDictionary := by
      have same : reverse = events.reverseAddress := Value.reference.inj events.reverseReference
      simpa [same] using events.reverseOwned
    have childData := sourceCopiedRestore_data contents.children (snapshotChildren_separate storage saved) childUnique childComplete child
    have parentData := sourceShallowRestore_data d1.parents
      (snapshotReceiver_separate m1.parentsOwned parentOwner (by intro token; simp)) pred
    have rootData := snapshotRootSlice_data d2.roots roots
    have t1 := sourceCopiedRestore_attributeFrame treeTyped child
    have t2 := sourceShallowRestore_attributeFrame (t1.trans treeTyped) pred
    have t3 := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (t2.trans (t1.trans treeTyped))
    have t4 := sourceOptionalLevelRestore_attributeFrame (t3.trans (t2.trans (t1.trans treeTyped))) level
    have t5 := sourceCopiedRestore_attributeFrame (t4.trans (t3.trans (t2.trans (t1.trans treeTyped)))) clock
    have t6 := sourceShallowRestore_attributeFrame (t5.trans (t4.trans (t3.trans (t2.trans (t1.trans treeTyped))))) rev
    have mode3 := snapshotDepthMode_attributeFrame mode (t3.trans (t2.trans t1))
    have levelData := sourceOptionalLevelRestore_data s3 m3.levelOwned d3.level mode3 level
    have intervalData := sourceCopiedRestore_data d4.intervals (snapshotIntervals_separate s4 m4) intervalUnique intervalComplete clock
    have reverseData := sourceShallowRestore_data d5.reverse
      (snapshotReceiver_separate m5.reverseOwned reverseOwner (by intro token; simp)) rev
    have childF2 := sourceShallowRestore_region (region := RestoreChildrenRegion) parentOwner (by intro role member; cases role <;> simp [RestoreChildrenRegion] at member ⊢) pred
    have childF3 := restoreSlice_region (region := RestoreChildrenRegion) rootOwner (by intro role member; cases role <;> simp [RestoreChildrenRegion] at member ⊢) roots
    have childF4 := sourceOptionalLevelRestore_region (region := RestoreChildrenRegion) s3 (by intro role member; cases role <;> simp [RestoreChildrenRegion] at member ⊢) level
    have childF5 := sourceCopiedIntervalRestore_region (region := RestoreChildrenRegion) s4 (by intro role member; cases role <;> simp [RestoreChildrenRegion] at member ⊢) clock
    have childF6 := sourceShallowRestore_region (region := RestoreChildrenRegion) reverseOwner (by intro role member; cases role <;> simp [RestoreChildrenRegion] at member ⊢) rev
    have childTail := (storedRegionFrame_trans childF2 (storedRegionFrame_trans childF3 (storedRegionFrame_trans childF4 (storedRegionFrame_trans childF5 childF6))))
    have parentF3 := restoreSlice_region (region := (fun role => role = .parentDictionary)) rootOwner (by intro role member; cases role <;> simp at member ⊢) roots
    have parentF4 := sourceOptionalLevelRestore_region (region := (fun role => role = .parentDictionary)) s3 (by intro role member; cases role <;> simp at member ⊢) level
    have parentF5 := sourceCopiedIntervalRestore_region (region := (fun role => role = .parentDictionary)) s4 (by intro role member; cases role <;> simp at member ⊢) clock
    have parentF6 := sourceShallowRestore_region (region := (fun role => role = .parentDictionary)) reverseOwner (by intro role member; cases role <;> simp at member ⊢) rev
    have parentTail := (storedRegionFrame_trans parentF3 (storedRegionFrame_trans parentF4 (storedRegionFrame_trans parentF5 parentF6)))
    have rootF4 := sourceOptionalLevelRestore_region (region := (fun role => role = .rootChildren)) s3 (by intro role member; cases role <;> simp at member ⊢) level
    have rootF5 := sourceCopiedIntervalRestore_region (region := (fun role => role = .rootChildren)) s4 (by intro role member; cases role <;> simp at member ⊢) clock
    have rootF6 := sourceShallowRestore_region (region := (fun role => role = .rootChildren)) reverseOwner (by intro role member; cases role <;> simp at member ⊢) rev
    have rootTail := (storedRegionFrame_trans rootF4 (storedRegionFrame_trans rootF5 rootF6))
    have levelF5 := sourceCopiedIntervalRestore_region (region := (fun role => role = .levelDictionary)) s4 (by intro role member; cases role <;> simp at member ⊢) clock
    have levelF6 := sourceShallowRestore_region (region := (fun role => role = .levelDictionary)) reverseOwner (by intro role member; cases role <;> simp at member ⊢) rev
    have levelTail := (storedRegionFrame_trans levelF5 levelF6)
    have intervalF6 := sourceShallowRestore_region (region := RestoreIntervalsRegion) reverseOwner (by intro role member; cases role <;> simp [RestoreIntervalsRegion] at member ⊢) rev
    have intervalTail := intervalF6
    have childrenFinal := restoreChildren_dataFrame s1.core.children childData childTail
    have parentsFinal := restoreRegion_exactObject (treeFieldRegistry_readOwner (name := "pred") (role := .parentDictionary) s2.core.fields (by decide)
      (by simpa only [readAttribute, t2] using parentField)) parentData parentTail
    have rootsFinal := restoreRegion_exactObject (treeFieldRegistry_readOwner (name := "root_succ") (role := .rootChildren) s3.core.fields (by decide)
      (by simpa only [readAttribute, t3] using rootField)) rootData rootTail
    have levelsFinal := snapshotLevelReads_region s4 levelData (t6.trans t5) levelTail
    obtain ⟨currentClock⟩ := s5.core.clock
    have intervalsFinal := restoreIntervals_dataFrame currentClock intervalData intervalTail
    have parentFinalField : readAttribute after.heap (.reference tree) "pred" = some (.reference parent) := by
      simpa only [readAttribute, t6, t5, t4, t3, t2] using parentField
    have rootFinalField : readAttribute after.heap (.reference tree) "root_succ" = some (.reference rootChildren) := by
      simpa only [readAttribute, t6, t5, t4, t3] using rootField
    exact ⟨⟨⟨treeEntries, treeOrder, treeFinal.trans treeTyped⟩, childrenFinal, childUnique, childComplete,
      ⟨parent, parentFinalField, parentsFinal⟩, ⟨rootChildren, rootFinalField, rootsFinal⟩,
      levelsFinal, intervalsFinal, intervalUnique, intervalComplete, reverseData⟩, treeFinal⟩

theorem snapshotLevelReads_depthMode {heap : Heap} {tree : Nat} {level : Option ((Int → Option Value) × List Int)}
    (reads : SnapshotLevelReads heap tree level) : SnapshotDepthMode heap tree level := by
  cases level with
  | none => exact reads
  | some payload => cases payload; exact reads.1

theorem sourceDfsSnapshot_thenRestore_data {before captured after : OwnedHeap}
    {tree children intervals reverse graph tuple childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (capture : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary captured after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree := by
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have frame := sourceDfsSnapshot_existingFrame capture
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) (frame _ _ treeTyped)
  have result := sourceDfsRestore_targetData (sourceDfsSnapshot_maintained storage capture)
    (sourceDfsSnapshot_savedMemory storage capture) (sourceDfsSnapshot_contents reads capture)
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  exact ⟨result.1, result.2.trans (frame _ _ treeTyped)⟩

end LNF.Reducible.DfsD3
