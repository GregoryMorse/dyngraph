from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfFallbackSavedDictionaries.lean').write_text('''import LNF.Reducible.SourceUfRebuildSavedDictionaries

/-! Original saved native dictionaries are protected through the actual first
_rebuild statement and interrupted sweep. Only BEFORE dictionary reads and
owners are premises; saved arrays/rows and the fallback catch remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem setupFrame {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    StorageLive after ∧ PrivateStorageFrame before after := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have live2 := allocateOwned_live live1 concatenate
    have live3 := allocateOwned_live live2 initialTuple
    have live4 := allocateOwned_live live3 initialStack
    exact ⟨allocateOwned_live live4 initialVisited,
      privateStorageFrame_trans (privateStorageFrame_trans (privateStorageFrame_trans
        (privateStorageFrame_trans (privateStorageFrame_allocation live filterList)
          (privateStorageFrame_allocation live1 concatenate))
          (privateStorageFrame_allocation live2 initialTuple))
          (privateStorageFrame_allocation live3 initialStack))
          (privateStorageFrame_allocation live4 initialVisited)⟩

theorem sourceUfRebuild_dfsSavedDictionaryFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse address token : Nat}
    {mode : Option Nat} {entries : Int → Option Value} {order : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse mode before after) :
    after.heap address = before.heap address ∧ after.owners address = some (.privateStorage token) := by
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have first := allocateOwned_old_frame live owned rootList
    have argumentsLive := allocateOwned_live live rootList
    have argumentsRegistry := graphRegistry_allocate live registry rootList
    obtain ⟨controlsLive,controlsFrame⟩ := setupFrame argumentsLive setup
    have second := controlsFrame _ _ (first.2.trans owned)
    obtain ⟨constructedLive,constructedFrame⟩ := sourceBackendSeed_privateFrame controlsLive seed
    have third := constructedFrame _ _ (second.2.trans (first.2.trans owned))
    have constructedStorage := sourceRebuildSetupSeed_maintained argumentsLive argumentsRegistry setup seed
    have fourth := sourceRebuildWhile_savedDictionaryFrame constructedStorage
      (third.1.trans (second.1.trans (first.1.trans typed)))
      (third.2.trans (second.2.trans (first.2.trans owned))) loop
    have loopedStorage := sourceRebuildWhile_maintained constructedStorage loop
    have fifth := allocateOwned_old_frame loopedStorage.core.live fourth.2 returnTuple
    have initial := fifth.1.trans (fourth.1.trans (third.1.trans (second.1.trans first.1)))
    have sixth := ufAttributeAssign_dictionaryFrame (initial.trans typed) treeWrite
    have seventh := ufAttributeAssign_dictionaryFrame (sixth.trans (initial.trans typed)) intervalWrite
    exact ⟨(ufAttributeAssign_dictionaryFrame (seventh.trans (sixth.trans (initial.trans typed))) reverseWrite).trans
      (seventh.trans (sixth.trans initial)),
      by simpa only [ownedTreeAttributeAssign_owners reverseWrite,ownedTreeAttributeAssign_owners intervalWrite,
        ownedTreeAttributeAssign_owners treeWrite] using fifth.2.trans fourth.2⟩

theorem sourceUfFallbackFailure_savedDictionaryFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest callerToken address token : Nat}
    {mode : Option Nat} {entries : Int → Option Value} {order : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage callerToken))
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = some (.privateStorage token) := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_dfsSavedDictionaryFrame live registry typed owned dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    exact ⟨(memory.objects _ _ (first.1.trans typed)).trans first.1,memory.owners _ _ first.2⟩

end LNF.Reducible.DfsD3
''')
