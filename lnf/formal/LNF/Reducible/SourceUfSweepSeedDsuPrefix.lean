module

public import LNF.Reducible.SourceUfSweepDisjointSetRows

public section

/-! Chronological composition of the first four sweep statements. The actual
    predecessor dictionary is framed through the seed; no key equality oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rows_other {before after : OwnedHeap} {target address : Nat} {value : Value}
    {keys : List Int} (different : address ≠ target)
    (run : UfConstantRowsRun target value keys before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | step write tail ih => exact ih.trans (dictionaryWrite_addressFrame write different)

private theorem constant_oldObject {before after : OwnedHeap} {source target token address : Nat}
    {value : Value} {object : Object} (typed : before.heap address = some object)
    (run : SourceUfConstantDictionaryRun source target token value before after) :
    after.heap address = before.heap address := by
  cases run with
  | build read allocate rows =>
    have different : address ≠ target := by
      intro same
      rw [same,allocateOwned_fresh allocate] at typed
      cases typed
    exact (rows_other different rows).trans (allocateOwned_existingObjects allocate _ _ typed)

private theorem seed_predFrame {before after : OwnedHeap} {pred parents types : Nat}
    (run : SourceUfSweepParentTypeSeedRun pred parents types before after) :
    after.heap pred = before.heap pred := by
  cases run with
  | seed parent type parentWrite typeWrite =>
    have typed : ∃ entries keys, before.heap pred = some (.dictionary entries keys) := by
      cases parent with
      | build read allocate rows => exact ⟨_,_,read⟩
    obtain ⟨entries,keys,typed⟩ := typed
    have parentFrame := constant_oldObject typed parent
    have typeFrame := constant_oldObject (parentFrame.trans typed) type
    have nonParent : pred ≠ parents := by
      cases parent with
      | build read allocate rows =>
        intro same
        rw [same,allocateOwned_fresh allocate] at typed
        cases typed
    have nonType : pred ≠ types := by
      cases type with
      | build read allocate rows =>
        have current := parentFrame.trans typed
        intro same
        rw [same,allocateOwned_fresh allocate] at current
        cases current
    exact (dictionaryWrite_addressFrame typeWrite nonType).trans
      ((dictionaryWrite_addressFrame parentWrite nonParent).trans (typeFrame.trans parentFrame))

inductive SourceUfSweepSeedDsuPrefixRun (pred parents types self forest : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | execute {seeded after : OwnedHeap}
      (seed : SourceUfSweepParentTypeSeedRun pred parents types before seeded)
      (call : SourceUfSweepDsuCallRun pred self forest seeded after) :
      SourceUfSweepSeedDsuPrefixRun pred parents types self forest before after

theorem sourceUfSweep_seedDsuPrefix {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
    GraphCellRegistry after pred ∧
    readAttribute after.heap (.reference self) "djs_forest" = some (.reference forest) ∧
    ∃ predEntries keys parentOrder typeOrder entries order,
      before.heap pred = some (.dictionary predEntries keys) ∧
      after.heap pred = some (.dictionary predEntries keys) ∧
      after.heap parents = some (.dictionary
        (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) parentOrder) ∧
      after.heap types = some (.dictionary
        (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) typeOrder) ∧
      after.heap forest = some (.dictionary entries order) ∧
      (∀ key, entries key = none ↔ key ∉ keys) ∧
      (∀ key value, entries key = some value →
        ∃ item, value = .reference item ∧ UfInitialItemReads after.heap key item) := by
  cases run with
  | execute seed call =>
    obtain ⟨seedStorage,seedRegistry,predEntries,keys,parentOrder,typeOrder,
      predTyped,parentTyped,typeTyped⟩ := sourceUfSweep_parentTypeSeed storage registry seed
    have predSeeded := (seed_predFrame seed).trans predTyped
    have result := sourceUfSweep_disjointSetSeed seedStorage seedRegistry call
    have rows := sourceUfSweep_disjointSetSeed_rows seedStorage seedRegistry parentTyped typeTyped call
    obtain ⟨actualPred,actualKeys,entries,order,actualRead,forestTyped,absent,valid⟩ :=
      sourceUfSweep_disjointSetRows call
    have equal := Object.dictionary.inj (Option.some.inj (actualRead.symm.trans predSeeded))
    obtain ⟨rfl,rfl⟩ := equal
    exact ⟨result.1,result.2.1,result.2.2.2.2.2.2.1,
      actualPred,actualKeys,parentOrder,typeOrder,entries,order,predTyped,
      (result.2.2.1 _ _ predSeeded).trans predSeeded,
      rows.1,rows.2,forestTyped,absent,valid⟩

end LNF.Reducible.DfsD3
