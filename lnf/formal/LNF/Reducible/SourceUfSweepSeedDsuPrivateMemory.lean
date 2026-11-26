module

public import LNF.Reducible.SourceUfSweepSeedDsuPrefix

public section

/-! Original-state private closure for the actual UF sweep prefix. Needed
    before admitting its parent/type mutations into the full sweep trace. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rows_memory {origin before after : OwnedHeap} {target : Nat} {value : Value}
    {keys : List Int} (memory : SourceOfflinePrivateMemory origin before)
    (fresh : origin.heap target = none) (valueFresh : sourceOfflineValueFresh origin.heap value)
    (run : UfConstantRowsRun target value keys before after) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | step write tail ih =>
    exact ih (sourceOfflinePrivateMemory_dictionaryWrite memory fresh write valueFresh)

private theorem constant_memory {origin before after : OwnedHeap} {source target token : Nat}
    {value : Value} (memory : SourceOfflinePrivateMemory origin before)
    (valueFresh : sourceOfflineValueFresh origin.heap value)
    (run : SourceUfConstantDictionaryRun source target token value before after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap target = none := by
  cases run with
  | build read allocate rows =>
    have first := sourceOfflinePrivateMemory_allocate memory (by intro _ _ read; cases read) allocate
    exact ⟨rows_memory first.1 first.2 valueFresh rows,first.2⟩

private theorem seed_memory {origin before after : OwnedHeap} {pred parents types : Nat}
    (memory : SourceOfflinePrivateMemory origin before)
    (run : SourceUfSweepParentTypeSeedRun pred parents types before after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap parents = none ∧ origin.heap types = none := by
  cases run with
  | @seed parentState typeState parentZero after parent type parentWrite typeWrite =>
    have first := constant_memory memory (by trivial) parent
    have second := constant_memory first.1 (by trivial) type
    have third := sourceOfflinePrivateMemory_dictionaryWrite second.1 first.2 parentWrite (by trivial)
    exact ⟨sourceOfflinePrivateMemory_dictionaryWrite (before := ⟨parentZero,typeState.owners⟩) third second.2 typeWrite (by trivial),first.2,second.2⟩

private theorem constructor_forestFresh {origin before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (memory : SourceOfflinePrivateMemory origin before)
    (run : SourceOfflineDsuConstructorRun self forest keys before after) : origin.heap forest = none := by
  cases run with
  | create allocate dictionary assign items =>
    have first := sourceOfflinePrivateMemory_allocate memory (by intro _ _ read; cases read) allocate
    exact sourceAllocation_originalFresh first.1.objects dictionary

theorem sourceUfSweep_seedDsuPrivateMemory {before after : OwnedHeap}
    {pred parents types self forest : Nat} (live : StorageLive before)
    (run : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before after) :
    SourceOfflinePrivateMemory before after ∧ before.heap parents = none ∧
      before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none := by
  cases run with
  | execute seed call =>
    have first := seed_memory (sourceOfflinePrivateMemory_start live) seed
    cases call with
    | call keysRead constructor =>
      have second := sourceOfflineDsuConstructorRun_memory first.1 constructor
      exact ⟨second.1,first.2.1,first.2.2,second.2,constructor_forestFresh first.1 constructor⟩

end LNF.Reducible.DfsD3
