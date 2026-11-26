from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfSeedOwners.lean')
p.write_text('''import LNF.Reducible.SourceUfSweepSeedDsuPrefix
import LNF.Reducible.SourceUfDryCallForestReceiver

/-! Owners of the actual seed allocations, derived through initialization.
    No post-state ownership or freshness certificate is a premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rows_liveOwners {before after : OwnedHeap} {target : Nat} {value : Value}
    {keys : List Int} (live : StorageLive before) (run : UfConstantRowsRun target value keys before after) :
    StorageLive after ∧ after.owners = before.owners := by
  induction run with
  | done => exact ⟨live,rfl⟩
  | step write tail ih => exact ih (dictionaryWrite_storageLive live write)

private theorem constant_liveOwners {before after : OwnedHeap} {source target token : Nat} {value : Value}
    (live : StorageLive before) (run : SourceUfConstantDictionaryRun source target token value before after) :
    StorageLive after ∧ after.owners target = some (.privateStorage token) ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  cases run with
  | build read allocate rows =>
    have result := rows_liveOwners (allocateOwned_live live allocate) rows
    refine ⟨result.1,?_,?_⟩
    · rw [result.2]; exact (allocateOwned_new_role allocate).1
    · intro address role owned
      rw [result.2]
      exact (allocateOwned_old_frame live owned allocate).2.trans owned

theorem sourceUfSweep_parentTypeSeedOwners {before after : OwnedHeap} {pred parents types : Nat}
    (live : StorageLive before) (run : SourceUfSweepParentTypeSeedRun pred parents types before after) :
    StorageLive after ∧ after.owners parents = some (.privateStorage 0) ∧
      after.owners types = some (.privateStorage 0) := by
  cases run with
  | @seed parentState typeState parentZero finalHeap parent type parentWrite typeWrite =>
    have first := constant_liveOwners live parent
    have second := constant_liveOwners first.1 type
    have middleLive := dictionaryWrite_storageLive second.1 parentWrite
    exact ⟨dictionaryWrite_storageLive (state := ⟨parentZero,typeState.owners⟩) middleLive typeWrite,
      second.2.2 _ _ first.2.1,second.2.1⟩

private theorem item_liveOwners {before after : OwnedHeap} {key : Int} {item : Nat}
    (live : StorageLive before) (run : SourceOfflineDsuItemRun key item before after) :
    StorageLive after ∧ ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | item allocate value parent rank =>
    refine ⟨ownedTreeAttributeAssign_live
      (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live (allocateOwned_live live allocate) value) parent) rank,?_⟩
    intro address role owned
    simpa only [ownedTreeAttributeAssign_owners rank,ownedTreeAttributeAssign_owners parent,
      ownedTreeAttributeAssign_owners value] using (allocateOwned_old_frame live owned allocate).2.trans owned

private theorem init_liveOwners {before after : OwnedHeap} {self : Nat} {keys : List Int}
    (live : StorageLive before) (run : SourceOfflineDsuInitItemsRun self keys before after) :
    StorageLive after ∧ ∀ address role, before.owners address = some role → after.owners address = some role := by
  induction run with
  | done => exact ⟨live,fun _ _ h => h⟩
  | next item forest write tail ih =>
    have first := item_liveOwners live item
    have rest := ih (dictionaryWrite_storageLive first.1 write)
    exact ⟨rest.1,fun address role owned => rest.2 address role (first.2 address role owned)⟩

theorem sourceOfflineDsuConstructor_auxiliaryOwners {before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (live : StorageLive before) (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    StorageLive after ∧ after.owners self = some (.privateStorage 71) ∧
      after.owners forest = some (.privateStorage 72) ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  cases run with
  | create allocate dictionary assign items =>
    have firstLive := allocateOwned_live live allocate
    have secondLive := allocateOwned_live firstLive dictionary
    have assignedLive := ownedTreeAttributeAssign_live secondLive assign
    have final := init_liveOwners assignedLive items
    have selfOwner := (allocateOwned_old_frame firstLive (allocateOwned_new_role allocate).1 dictionary).2.trans
      (allocateOwned_new_role allocate).1
    have forestOwner := (allocateOwned_new_role dictionary).1
    rw [← ownedTreeAttributeAssign_owners assign] at selfOwner forestOwner
    refine ⟨final.1,final.2 _ _ selfOwner,final.2 _ _ forestOwner,?_⟩
    intro address role owned
    have first := (allocateOwned_old_frame live owned allocate).2.trans owned
    have second := (allocateOwned_old_frame firstLive first dictionary).2.trans first
    rw [← ownedTreeAttributeAssign_owners assign] at second
    exact final.2 _ _ second

theorem sourceUfSweep_seedDsuAuxiliaryOwners {before after : OwnedHeap}
    {pred parents types self forest : Nat} (live : StorageLive before)
    (run : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before after) :
    StorageLive after ∧ after.owners parents = some (.privateStorage 0) ∧
      after.owners types = some (.privateStorage 0) ∧
      after.owners self = some (.privateStorage 71) ∧ after.owners forest = some (.privateStorage 72) := by
  cases run with
  | execute seed call =>
    have first := sourceUfSweep_parentTypeSeedOwners live seed
    cases call with
    | call read constructor =>
      have second := sourceOfflineDsuConstructor_auxiliaryOwners first.1 constructor
      exact ⟨second.1,second.2.2.2 _ _ first.2.1,second.2.2.2 _ _ first.2.2,second.2.1,second.2.2.1⟩

end LNF.Reducible.DfsD3
''')
