module

public import LNF.Reducible.SourceLnfNewHeads

public section

/-! Literal demotion list comprehension: current REDUCIBLE test before
    new_heads membership, actual append, and return of produced list reference.
    Private array metadata is derived from allocation and append effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfDemoteGuard (heap : Heap) (types newHeads : Nat) (head : Int) : Option Bool := do
  let kind ← readSubscript heap (.reference types) (.integer head)
  if kind ≠ .integer 1 then return false
  let member ← nativeIntSetContains heap (.reference newHeads) head
  return !member

theorem sourceLnfDemoteArrayAppend_protect {origin : Heap} {before : OwnedHeap} {after : Heap}
    {layout : SourceLnfOverlayLayout} {target : Nat} {values : List Value} {head : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin target = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (typed : before.heap target = some (.array values)) (owned : before.owners target = some (.privateStorage 69))
    (append : arrayAppend before.heap (.reference target) (.integer head) = some after) :
    ExistingObjectFrame origin after ∧ SourceLnfOverlayMemory origin ⟨after, before.owners⟩ layout ∧
      after target = some (.array (values ++ [.integer head])) := by
  have roleFrame := arrayAppend_roleFrame typed owned append
  have appended : after target = some (.array (values ++ [.integer head])) := by
    simp only [arrayAppend, typed, Option.some.injEq] at append
    rw [← append]
    exact replaceObject_at _ _ _
  obtain ⟨entries, order, heads⟩ := memory.headsTyped
  obtain ⟨committedValues, committed⟩ := memory.committedTyped
  exact ⟨sourceLnfFreshArrayAppend_oldFrame fresh oldFrame append,
    ⟨arrayMutation_storageLive memory.live (arrayAppend_mutation _ _ _ _ append),
      memory.headsFresh, memory.committedFresh, memory.tupleFresh,
      memory.headsOwned, memory.committedOwned, memory.tupleOwned,
      ⟨entries, order, (roleFrame _ _ memory.headsOwned (by decide)).trans heads⟩,
      ⟨committedValues, (roleFrame _ _ memory.committedOwned (by decide)).trans committed⟩,
      (roleFrame _ _ memory.tupleOwned (by decide)).trans memory.tupleTyped⟩, appended⟩

inductive SourceLnfDemoteListRun (types newHeads target : Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfDemoteListRun types newHeads target [] state state
  | skip {head : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfDemoteGuard before.heap types newHeads head = some false)
      (tail : SourceLnfDemoteListRun types newHeads target rest before after) : SourceLnfDemoteListRun types newHeads target (head :: rest) before after
  | add {head : Int} {rest : List Int} {before after : OwnedHeap} {appended : Heap}
      (guard : sourceLnfDemoteGuard before.heap types newHeads head = some true)
      (append : arrayAppend before.heap (.reference target) (.integer head) = some appended)
      (tail : SourceLnfDemoteListRun types newHeads target rest ⟨appended, before.owners⟩ after) : SourceLnfDemoteListRun types newHeads target (head :: rest) before after

theorem sourceLnfDemoteListRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types newHeads target : Nat} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin target = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (typed : ∃ values, before.heap target = some (.array values)) (owned : before.owners target = some (.privateStorage 69))
    (run : SourceLnfDemoteListRun types newHeads target nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout ∧ ∃ values, after.heap target = some (.array values) := by
  induction run with
  | done => exact ⟨oldFrame, memory, typed⟩
  | skip guard tail ih => exact ih memory oldFrame typed owned
  | add guard append tail ih =>
    obtain ⟨values, actual⟩ := typed
    have first := sourceLnfDemoteArrayAppend_protect memory fresh oldFrame actual owned append
    exact ih first.2.1 first.1 ⟨_, first.2.2⟩ owned

inductive SourceLnfDemotionReturnRun (layout : SourceLnfOverlayLayout) (types affected : Nat)
    (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | result {newHeads target : Nat} {collected started after : OwnedHeap} {nodes : List Int}
      (collect : SourceLnfNewHeadsRun layout before newHeads collected)
      (enumerate : deletionSetInts collected.heap (.reference affected) = some nodes)
      (allocate : allocateOwned collected target (.privateStorage 69) (.array []) = some started)
      (loop : SourceLnfDemoteListRun types newHeads target nodes started after) : SourceLnfDemotionReturnRun layout types affected before target after

theorem sourceLnfDemotionReturnRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types affected target : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfDemotionReturnRun layout types affected before target after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout ∧ ∃ values, after.heap target = some (.array values) := by
  cases run with
  | result collect enumerate allocate loop =>
    have first := sourceLnfNewHeadsRun_protect memory oldFrame collect
    exact sourceLnfDemoteListRun_protect (sourceLnfOverlayMemory_allocate first.2 allocate)
      (sourceAllocation_originalFresh first.1 allocate) (existingObjects_trans first.1 (allocateOwned_existingObjects allocate))
      ⟨[], (allocateOwned_new_role allocate).2⟩ (allocateOwned_new_role allocate).1 loop

end LNF.Reducible.DfsD3
