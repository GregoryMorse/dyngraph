from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildOwners.lean').write_text('''import LNF.Reducible.SourceUfSweepOwnerFrame
import LNF.Reducible.SourceUfRebuildForestRestore

/-! Normal rebuild creates and retains the exact auxiliary owners required by
    registration frames. All owners are derived from actual allocation runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem returned_owners {before after : OwnedHeap}
    {pred tree intervals reverse parents types lp forest tuple : Nat}
    (live : StorageLive before)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types lp forest tuple before after) :
    StorageLive after ∧ after.owners parents = some (.privateStorage 0) ∧
      after.owners types = some (.privateStorage 0) ∧
      after.owners lp = some (.privateStorage 71) ∧ after.owners forest = some (.privateStorage 72) := by
  cases run with
  | @returned traversedState finalState traversal allocate =>
    have traversed : StorageLive traversedState ∧ traversedState.owners parents = some (.privateStorage 0) ∧
        traversedState.owners types = some (.privateStorage 0) ∧ traversedState.owners lp = some (.privateStorage 71) ∧
        traversedState.owners forest = some (.privateStorage 72) := by
      cases traversal with
      | traverse prefixRun keys outer =>
        have seed := sourceUfSweep_seedDsuAuxiliaryOwners live prefixRun
        have frame := (sourceUfSweep_outerOwnerFrame outer).preserve seed.1
        exact ⟨frame.1,frame.2 _ _ seed.2.1,frame.2 _ _ seed.2.2.1,
          frame.2 _ _ seed.2.2.2.1,frame.2 _ _ seed.2.2.2.2⟩
    refine ⟨allocateOwned_live traversed.1 allocate,?_,?_,?_,?_⟩
    · exact (allocateOwned_old_frame traversed.1 traversed.2.1 allocate).2.trans traversed.2.1
    · exact (allocateOwned_old_frame traversed.1 traversed.2.2.1 allocate).2.trans traversed.2.2.1
    · exact (allocateOwned_old_frame traversed.1 traversed.2.2.2.1 allocate).2.trans traversed.2.2.2.1
    · exact (allocateOwned_old_frame traversed.1 traversed.2.2.2.2 allocate).2.trans traversed.2.2.2.2

private theorem sweep_owners {before after : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple : Nat}
    (live : StorageLive before)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    StorageLive after ∧ after.owners parents = some (.privateStorage 0) ∧
      after.owners types = some (.privateStorage 0) ∧
      after.owners lp = some (.privateStorage 71) ∧ after.owners forest = some (.privateStorage 72) := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have result := returned_owners live sweep
    have finalLive := ownedTreeAttributeAssign_live
      (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live result.1 lpWrite) parentWrite) typeWrite
    simpa only [ownedTreeAttributeAssign_owners typeWrite,ownedTreeAttributeAssign_owners parentWrite,
      ownedTreeAttributeAssign_owners lpWrite] using
      (show StorageLive _ ∧ _ from ⟨finalLive,result.2⟩)

theorem sourceUfRebuild_counterSuffixOwnerFrame {before after : OwnedHeap} {self counter counts : Nat}
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) : UfSweepOwnerFrame before after := by
  constructor
  intro live
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have countedLive := allocateOwned_live live counterCall
    have listedLive := allocateOwned_live countedLive listCall
    refine ⟨ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live
      (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live listedLive countsWrite) workWrite) sizeWrite) rebuildsWrite,?_⟩
    intro address role owned
    have first := (allocateOwned_old_frame live owned counterCall).2.trans owned
    have second := (allocateOwned_old_frame countedLive first listCall).2.trans first
    simpa only [ownedTreeAttributeAssign_owners rebuildsWrite,ownedTreeAttributeAssign_owners sizeWrite,
      ownedTreeAttributeAssign_owners workWrite,ownedTreeAttributeAssign_owners countsWrite] using second

theorem sourceUfRebuild_sweepCounterAuxiliaryOwners {before swept rebuilt : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple counter counts : Nat}
    (live : StorageLive before)
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept rebuilt) :
    StorageLive rebuilt ∧ rebuilt.owners parents = some (.privateStorage 0) ∧
      rebuilt.owners types = some (.privateStorage 0) ∧
      rebuilt.owners lp = some (.privateStorage 71) ∧ rebuilt.owners forest = some (.privateStorage 72) := by
  have first := sweep_owners live sweep
  have frame := (sourceUfRebuild_counterSuffixOwnerFrame suffix).preserve first.1
  exact ⟨frame.1,frame.2 _ _ first.2.1,frame.2 _ _ first.2.2.1,
    frame.2 _ _ first.2.2.2.1,frame.2 _ _ first.2.2.2.2⟩

end LNF.Reducible.DfsD3
''')
