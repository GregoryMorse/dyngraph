module

public import LNF.Reducible.SourceUfSweepOuter

public section

/-! Actual normal UF sweep return. ValueError traces do not allocate a return
    tuple. Caller result assignments and counters are separate source steps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfSweepReturnRun (pred tree intervals reverse parents types self forest tuple : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | returned {traversed after : OwnedHeap}
      (traversal : SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before traversed true)
      (allocate : allocateOwned traversed tuple (.privateStorage 76)
        (.array [.reference self,.reference parents,.reference types]) = some after) :
      SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after

theorem sourceUfSweep_returnMemory {before after : OwnedHeap}
    {pred tree intervals reverse parents types self forest tuple : Nat}
    (live : StorageLive before)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    SourceOfflinePrivateMemory before after ∧ before.heap parents = none ∧
      before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none ∧
      before.heap tuple = none := by
  cases run with
  | returned traversal allocate =>
    have first := sourceUfSweep_traversalMemory live traversal
    have second := sourceOfflinePrivateMemory_allocate
      (object := .array [.reference self,.reference parents,.reference types]) first.1 trivial allocate
    exact ⟨second.1,first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2,second.2⟩

theorem sourceUfSweep_returnTuple {before after : OwnedHeap}
    {pred tree intervals reverse parents types self forest tuple : Nat}
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    after.heap tuple = some (.array [.reference self,.reference parents,.reference types]) ∧
      after.owners tuple = some (.privateStorage 76) := by
  cases run with
  | returned traversal allocate =>
    exact ⟨(allocateOwned_new_role allocate).2,(allocateOwned_new_role allocate).1⟩

theorem sourceUfSweep_returnCallerStorage {before after : OwnedHeap}
    {pred tree children intervals reverse succ parents types self forest tuple : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    CallerGraphStorage after tree children intervals reverse succ pred :=
  sourceLnfPrivateMemory_callerStorage storage (sourceUfSweep_returnMemory storage.core.live run).1

end LNF.Reducible.DfsD3
