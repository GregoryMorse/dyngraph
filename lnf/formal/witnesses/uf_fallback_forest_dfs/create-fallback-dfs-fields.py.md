from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackRestoreSequence.lean').read_text()
header=s[s.index('theorem '):s.index(' :\n    afterReverse.heap targets.reverse')].replace('sourceUfFallbackReject_restoreRows_sequence','sourceUfFallbackReject_restoreRows_dfsFields')
conclusion=s[s.index(' :\n    afterReverse.heap targets.reverse'):s.index(' := by')]
conclusion=conclusion.replace(' :\n    afterReverse.heap',' :\n    UfDfsAuxiliaryRestored afterReverse.heap targets.tree data.dfs ∧\n    afterReverse.heap',1)
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore'
pre='  have allRows := sourceUfFallbackReject_restoreRows_sequence '+args+'\n'
pre+=s[s.index('  have contents :='):s.index('  have reverseSourceOwner :=')]
body='''  have protectedContents := snapshotContents_privateFrame inputs.1.dfs inputs.2.2.1.dfs childMemory.2.2.2.1
  have auxInputs : UfDfsAuxiliaryContents childState.heap saved.dfs data.dfs :=
    ⟨protectedContents.parents,protectedContents.roots,protectedContents.level⟩
  have auxiliary := sourceUfInterleave_contents childMemory.1 childMemory.2.1.dfs auxInputs interleave
  have reverseOwner : interState.owners targets.reverse = some .reverseDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ reverseOwnerCaptured
  exact ⟨sourceUfAuxiliary_tailFrame interRegistry auxiliary intervalOwners intervalTarget reverseOwner
    intervalNormalized.1 reverseRestore,allRows⟩
'''
(f/'SourceUfFallbackDfsFields.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperForest
import LNF.Reducible.SourceUfDfsFields

/-! Derive pred/root/enabled-level restoration from protected native snapshot
    contents and actual interleaving. Compose interval/reverse frames and exact
    original row restoration; no desired AFTER premises or SourceOuterMemory. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+pre+body+'\nend LNF.Reducible.DfsD3\n')
