import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallLoopState.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreLoop_state'):];sig=b[:b.index(' :\n    final.heap')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
caller=args+' lpOwned forestOwned reads items capture registration edge dfs'
full=caller+' dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun'
state='''  have state := sourceUfDryCall_restoreLoop_state '''+full+'''
  have dictionaries := And.intro state.1 state.2.1
  have counts := And.intro state.2.2.1 (And.intro state.2.2.2.1 state.2.2.2.2.1)
  have savedInputs := sourceUfCaller_registrationDfsDryCall_savedInputs '''+args+''' forestOwned reads items capture registration edge dfs dry
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans savedInputs.2.2.2.2.1))
'''
s='''import LNF.Reducible.SourceUfTreeReceiver

/-! All restored DFS observations and original forest links survive the actual
final loop suffix, including aliases with loop targets. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
# Actual caller tree-pointer frame through dry call and complete helper.
psig=sig.replace('sourceUfDryCall_restoreLoop_state','sourceUfDryCall_restoreLoop_treePointerFrame')
psig+='''
    {name : String} {target : Nat}
    (field : readAttribute before.heap (.reference targets.tree) name = some (.reference target))
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (nonLp : name ≠ "lp") (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")'''
old=(f/'SourceUfLoopDfsFrames.lean').read_text();p=old[old.index('  obtain ⟨currentEntries'):old.index('\ntheorem sourceUfInsertionRestore_loopDfsFrames')]
s+=psig+''' : readAttribute final.heap (.reference targets.tree) name = some (.reference target) := by
  have caller := sourceUfCaller_registrationDfs_treeAttributeFrame '''+caller+'''
  have probedField : readAttribute probed.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,caller] using field
  have dryFrame := sourceUfDryCall_namedField nonParent probedField dry
  have prefixFrame := sourceUfPrefix_namedFieldFrame (address := targets.tree) nonTree nonIntervals nonReverse prefixRun
  have prefixField := prefixFrame.trans dryFrame
'''+p.replace('(.reference address)','(.reference targets.tree)')
# Six actual DFS observations.
old=(f/'SourceUfLoopDfsFrames.lean').read_text();b=old[old.index('  have dictionaryFrame :',old.index('theorem sourceUfInsertionRestore_loopDfsFrames')):old.index('\nend LNF.Reducible.DfsD3')]
a=b.index('  have pointerFrame :');frames=b[:a];aux=b[a:]
a=aux.index('    exact sourceUfCapture_restore_pointerFrame');z=aux.index('\n  have bindReceiver',a)
aux=aux[:a]+'''    exact sourceUfDryCall_restoreLoop_treePointerFrame '''+full+''' field nonParent nonRank nonTree nonIntervals nonReverse nonLp
      nonLoopParent nonType nonCount nonWork nonSize
'''+aux[z:]
aux=aux.replace('dfs.1.','dfsResult.1.')
result='''    UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address)'''
s+=sig.replace('sourceUfDryCall_restoreLoop_state','sourceUfDryCall_restoreLoop_dfsFields')+' :\n'+result+' := by\n  have dfsResult := sourceUfDryCall_restoreDfs_forestLinks_dfsFields '+full.removesuffix(' loopRun')+'\n'+state+frames+'  have auxiliary : UfDfsAuxiliaryRestored final.heap targets.tree data.dfs := by\n'+''.join('  '+line+'\n' for line in aux.rstrip().splitlines())+'''  refine ⟨auxiliary,
    (dictionaryFrame _ _ _ reads.dfs.reverseData (dfsResult.2.1.trans reads.dfs.reverseData)).trans reads.dfs.reverseData.symm,
    (dictionaryFrame _ _ _ reads.children (dfsResult.2.2.1.trans reads.children)).trans reads.children.symm,?_,
    (dictionaryFrame _ _ _ reads.intervals (dfsResult.2.2.2.2.1.trans reads.intervals)).trans reads.intervals.symm,?_⟩
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.children key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.children] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.childrenData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact (arrayFrame address values typed ((dfsResult.2.2.2.1 key address ref).trans typed)).trans typed.symm
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.intervals key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.intervals] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.intervalData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact (arrayFrame address values typed ((dfsResult.2.2.2.2.2 key address ref).trans typed)).trans typed.symm

'''
# Add forest restoration and package the DFS result in the whole suffix root.
fsig=sig.replace('sourceUfDryCall_restoreLoop_state','sourceUfDryCall_restoreLoop_dfsForestFields')+'\n    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)'
old=(f/'SourceUfLoopForestLinks.lean').read_text();tail=old[old.index('  have forestFinal :'):old.index('\nend LNF.Reducible.DfsD3')]
tail=tail.replace('  refine ⟨forestFinal,lpFinal,?_⟩','  refine ⟨dfsResult,forestFinal,lpFinal,?_⟩')
s+=fsig+' :\n'+result+''' ∧
    final.heap targets.forest = before.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item) := by
  have dfsResult := sourceUfDryCall_restoreLoop_dfsFields '''+full+'''
  have forest := sourceUfDryCall_restoreDfs_forestLinks '''+caller+''' dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestComplete forestRun
'''+state+tail+'\nend LNF.Reducible.DfsD3\n'
# Explicitly group six-part DFS result before forest conjunction.
start=s.index('theorem sourceUfDryCall_restoreLoop_dfsForestFields');before=s[:start];part=s[start:]
part=part.replace(' :\n'+result+' ∧',' :\n    ('+result.strip()+') ∧',1)
s=before+part
(f/'SourceUfDryCallLoopFields.lean').write_text(s)
