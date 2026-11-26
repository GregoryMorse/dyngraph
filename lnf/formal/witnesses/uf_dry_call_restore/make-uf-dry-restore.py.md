import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryRunExtend.lean').read_text();a=s.index('theorem sourceUfCaller_registrationDfsDryRun_savedInputs');b=s.index(' :\n    UfInsertionSavedMemory after saved',a)
stmt=s[a:b].replace('sourceUfCaller_registrationDfsDryRun_savedInputs','sourceUfDryRunExtend_restore_forest').replace('inserted probed after : OwnedHeap','inserted probed changed : OwnedHeap').replace('probed after result body','probed changed result body')
stmt+='''
    {restored after : OwnedHeap}
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have savedData := sourceUfCaller_registrationDfsDryRun_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have forest := sourceShallowRestore_data savedData.2.2.1.forest
    (sourceUfInsertionCapture_forestSeparate reads.forest capture) forestRestore
  have list := (sourceShallowRestore_arrayFrame savedData.2.2.2.2.2.1 forestRestore).trans savedData.2.2.2.2.2.1
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (savedData.2.2.2.2.2.2 link member) forestRestore).trans
      (savedData.2.2.2.2.2.2 link member)
  have result := sourceUfRestoreValues_originalLinks linkData.1 list contents linksRestore
  have finalForest : after.heap targets.forest = restored.heap targets.forest := by
    cases linksRestore with
    | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame forest loop
  refine ⟨finalForest.trans (forest.trans reads.forest.symm),?_⟩
  intro key item entry
  have member : key ∈ data.forestOrder := complete key (by rw [entry]; intro h; cases h)
  rw [← linkData.2.2.2.2] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := linkData.2.2.2.1 link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := linkData.1 link inList
  have restoredLink := result link inList
  exact ⟨by simpa only [same] using restoredLink.1.trans old.1.symm,
    by simpa only [same] using restoredLink.2.trans old.2.symm⟩
'''
(f/'SourceUfDryRunRestore.lean').write_text('''import LNF.Reducible.SourceUfDryRunExtend

/-! Complete capture/registration/candidate/DFS/dry-run prefix followed by actual
    forest clear/update and saved-value restore loop. Original coverage is BEFORE
    data. This is the forest/link subphase, not the full source-ordered helper. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+stmt+'\nend LNF.Reducible.DfsD3\n')
