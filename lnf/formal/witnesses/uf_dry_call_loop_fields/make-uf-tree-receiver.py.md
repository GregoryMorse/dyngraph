import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfDryCallLoopState

/-! The actual caller preserves native DFS receiver attributes. Original roles
supply separation from self writes and DFS private frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfAddNode_treeAttributeFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp nodeToken : Nat}
    {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage nodeToken))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    after.heap tree = before.heap tree := by
  obtain ⟨attrs,keys,typed⟩ := storage.core.fields.attributes
  have different : tree ≠ self := by
    intro same
    have equal := Option.some.inj (storage.core.fields.owned.symm.trans (same ▸ selfOwned))
    cases equal
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have a1 := graphCellStore_attributeFrame typed succ
    have a2 := graphCellStore_attributeFrame (a1.trans typed) pred
    have history := sourceAddNodeDfs_history s2 dfs
    have a3 := maintainedHistory_anyAttributeFrame (a2.trans (a1.trans typed)) history
    have initial := a3.trans (a2.trans a1)
    cases loops with
    | assign parentRead parentWrite typeRead typeWrite =>
      have a4 := dictionaryMutation_attributeObjectFrame (initial.trans typed) (dictionaryWrite_dictionaryMutation parentWrite)
      have a5 := dictionaryMutation_attributeObjectFrame (a4.trans (initial.trans typed)) (dictionaryWrite_dictionaryMutation typeWrite)
      have atLoop := a5.trans (a4.trans initial)
      have a6 := sourceUfMakeSetRun_attributeFrame (atLoop.trans typed) makeSet
      cases work with
      | increment read write => exact (ufAttributeAssign_other different write).trans (a6.trans atLoop)

'''
old=(f/'SourceUfCallerRegistration.lean').read_text();b=old[old.index('theorem sourceUfRegisterNodesRun_frames'):old.index('\ntheorem sourceUfCaller_registrationProbeSavedMemory')]
sig=b[:b.index(' :\n    MaintainedBackendStorage')].replace('sourceUfRegisterNodesRun_frames','sourceUfRegisterNodesRun_treeAttributeFrame')
s+=sig+''' : after.heap targets.tree = before.heap targets.tree := by
  induction run with
  | done => rfl
  | @next node nodes before middle after head tail ih =>
    have domain := sourceUfAddNode_registrationMemory storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed notGraph notSet lpTyped different forestRead forestOwned head
    have currentForest : sourceOfflineDsuForest middle.heap targets.lp = some targets.forest := by
      simpa only [sourceOfflineDsuForest,readAttribute,domain.2.2.1] using forestRead
    have rest := ih domain.1 domain.2.1
      (domain.2.2.2 _ _ parentOwned) (domain.2.2.2 _ _ typeOwned) (domain.2.2.2 _ _ selfOwned)
      (domain.2.2.1.trans lpTyped) currentForest (domain.2.2.2 _ _ forestOwned)
    exact rest.trans (sourceUfAddNode_treeAttributeFrame storage predRegistry selfOwned head)

'''
old=(f/'SourceUfDryCallForestReceiver.lean').read_text();b=old[old.index('theorem sourceUfCaller_registrationDfs_forestReceiver'):old.index('\ntheorem sourceUfDryCall_restoreDfs_forestReceiver')]
sig=b[:b.index(' :\n    readAttribute')].replace('sourceUfCaller_registrationDfs_forestReceiver','sourceUfCaller_registrationDfs_treeAttributeFrame')
body=b[b.index('  have history :='):b.index('  have lpAtRegistered :=')]
body=body.replace('∧ registered.heap targets.lp = captured.heap targets.lp ∧','∧ registered.heap targets.tree = captured.heap targets.tree ∧')
body=body.replace('exact ⟨actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩','''have treeFrame := sourceUfRegisterNodesRun_treeAttributeFrame current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,treeFrame,actual.2.2.2.1⟩''')
s+=sig+''' : probed.heap targets.tree = before.heap targets.tree := by
'''+body+'''  obtain ⟨entries,keys,typed⟩ := storage.core.fields.attributes
  have treeAtRegistered := reg.2.2.1.trans (frame _ _ typed)
  have treeAtInserted := (sourceCallerEdgeRun_nonSetFrame edge _ _ (treeAtRegistered.trans typed) trivial).trans treeAtRegistered
  have treeOwnerInserted : inserted.owners targets.tree = some .treeAttributes := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2.2 _ _ (owners _ _ storage.core.fields.owned)
  exact (sourceCallerInsertionDfsRun_observerAttributeFrame insertedStorage
    (treeAtInserted.trans typed) treeOwnerInserted (by decide) dfs).trans treeAtInserted

end LNF.Reducible.DfsD3
'''
(f/'SourceUfTreeReceiver.lean').write_text(s)
