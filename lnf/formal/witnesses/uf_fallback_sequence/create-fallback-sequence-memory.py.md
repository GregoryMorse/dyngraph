from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackRestoreSequence.lean').read_text()
header=s[s.index('theorem '):s.index(' :\n    afterReverse.heap targets.reverse')].replace('sourceUfFallbackReject_restoreRows_sequence','sourceUfFallbackReject_restoreRows_entryMemory')
pre=s[s.index('  have contents :='):s.index('  have reverseSourceOwner :=')]
body='''  have reverseFrame := sourceShallowRestore_privateFrame reverseTarget (by intro token; simp) reverseRestore
  have suffixFrame := privateStorageFrame_trans interFrame (privateStorageFrame_trans intervalFrame.1 reverseFrame)
  have savedMemory := ufInsertionSavedMemory_privateFrame childMemory.2.1 suffixFrame
  have frame := privateStorageFrame_trans childMemory.2.2.2.1 suffixFrame
  have owners : ∀ address role, captured.owners address = some role → afterReverse.owners address = some role := by
    intro address role owned
    simpa only [sourceUfShallowRestore_owners reverseRestore] using rowOwners address role owned
  obtain ⟨entries,order,typed⟩ := intervalFrame.2.1.attributes
  have heapFrame := sourceShallowRestore_attributeFrame typed reverseRestore
  have registry : TreeFieldRegistry afterReverse targets.tree := by
    have framed := treeFieldRegistry_heapFrame intervalFrame.2.1 heapFrame
    have stateEqual : (⟨afterReverse.heap, restored.owners⟩ : OwnedHeap) = afterReverse := by
      have eq := sourceUfShallowRestore_owners reverseRestore
      cases afterReverse
      simp_all only
    exact stateEqual ▸ framed
  exact ⟨registry,savedMemory,owners,frame⟩
'''
(f/'SourceUfFallbackSequenceMemory.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperSequence

/-! Native reverse-endpoint memory for the indispensable forest/link/loop
    composition. Original tree registry, saved payload ownership, old owners and
    private frames are derived from actual restore blocks, not supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+''' :
    TreeFieldRegistry afterReverse targets.tree ∧
    UfInsertionSavedMemory afterReverse saved ∧
    (∀ address role, captured.owners address = some role → afterReverse.owners address = some role) ∧
    PrivateStorageFrame after afterReverse := by
'''+pre+body+'\nend LNF.Reducible.DfsD3\n')
