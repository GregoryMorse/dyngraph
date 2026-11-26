from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');src=(f/'SourceUfFallbackRejectCounter.lean').read_text()
s='''import LNF.Reducible.SourceUfFallbackGraphSets
import LNF.Reducible.SourceUfRejectPairedRollback

/-! Both actual graph dictionaries and every referenced set survive insertion
DFS, the fallback counter write, fresh rebuild and interrupted sweep. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+src[src.index('private theorem assign_set'):src.index('theorem sourceUfFallbackReject_counterAndCompletion')]
s+='''theorem sourceUfFallbackFailure_graphSetFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.set values))
    (owned : before.owners address = some graphSuccessorRole)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_graphSetFrame live registry typed owned dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    have owners := sourceUfRebuild_dfsOldOwners live registry dfs _ _ owned
    exact ⟨(memory.objects _ _ (first.trans typed)).trans first,
      (memory.owners _ _ owners).trans owned.symm⟩

private theorem segment_set {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {count : Int} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.set values)) (owned : before.owners address = some graphSuccessorRole)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have first := assign_set typed increment
  have owners := ownedTreeAttributeAssign_owners increment
  have second := sourceUfFallbackFailure_graphSetFrame (ownedTreeAttributeAssign_live live increment)
    (assign_graph registry increment) (by simpa only [owners] using callerOwned)
    (first.trans typed) (by simpa only [owners] using owned) run
  exact ⟨second.1.trans first,by simpa only [owners] using second.2⟩

private theorem segment_dictionary {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {count : Int} {entries : Int → Option Value} {order : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some graphDictionaryRole)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have first := ufAttributeAssign_dictionaryFrame typed increment
  have owners := ownedTreeAttributeAssign_owners increment
  have second := sourceUfFallbackFailure_savedDictionaryFrame (ownedTreeAttributeAssign_live live increment)
    (assign_graph registry increment) (by simpa only [owners] using callerOwned)
    (first.trans typed) (by simpa only [owners] using owned) run
  exact ⟨second.1.trans first,second.2.trans owned.symm⟩

private theorem segment_registry {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token dictionary : Nat}
    {mode : Option Nat} {count : Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (old : GraphCellRegistry before dictionary)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    GraphCellRegistry after dictionary ∧ after.heap dictionary = before.heap dictionary := by
  obtain ⟨entries,order,typed⟩ := old.typed
  have dict := segment_dictionary live registry callerOwned typed old.owned increment run
  refine ⟨⟨dict.2.trans old.owned,⟨entries,order,dict.1.trans typed⟩,?_⟩,dict.1⟩
  intro key value read
  have original : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript,dict.1] using read
  obtain ⟨cell,values,reference,owned,cellTyped⟩ := old.cells key value original
  have row := segment_set live registry callerOwned cellTyped owned increment run
  exact ⟨cell,values,reference,row.2.trans owned,row.1.trans cellTyped⟩

'''
src=(f/'SourceUfRejectPairedRollback.lean').read_text();part=src[src.index('theorem sourceUfReject_graphRows_afterDryCall'):src.index('private def conditionalDiscard')]
part=part.replace('sourceUfReject_graphRows_afterDryCall','sourceUfFallbackReject_graphRows').replace('{inserted probed after : OwnedHeap}','{inserted probed entered after : OwnedHeap}').replace('{layout : UfDryRunLayout} {body : Nat} {result : UfDryRunOutcome}', '''{layout : TreeConstructorLayout}
    {self sources allsources stack visited freshIntervals freshReverse parents types lp forest token : Nat}
    {mode : Option Nat} {count : Int}''').replace('    (dry : SourceUfDryCallRun layout x y probed after result body)', '''    (callerOwned : inserted.owners self = some (.privateStorage token))
    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self succ pred sources allsources stack visited freshIntervals freshReverse parents types lp forest mode entered after)''')
part=part.replace('  have succDry := dry_registry dfsResult.1.successors dry\n  have predDry := dry_registry dfsResult.1.predecessors dry', '''  have probedOwned := sourceCallerInsertionDfsRun_oldOwners storage.maintained dfs _ _ callerOwned
  have succDry := segment_registry dfsResult.1.maintained.core.live dfsResult.1.successors probedOwned dfsResult.1.successors increment fallback
  have predDry := segment_registry dfsResult.1.maintained.core.live dfsResult.1.successors probedOwned dfsResult.1.predecessors increment fallback''')
part=part.replace('sourceUfDryCall_setFrame (first.1.trans typed) dry','segment_set dfsResult.1.maintained.core.live dfsResult.1.successors probedOwned (first.1.trans typed) (first.2.trans owned) increment fallback')
s+=part+'end LNF.Reducible.DfsD3\n';(f/'SourceUfFallbackGraphRows.lean').write_text(s)
