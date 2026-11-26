module

public import LNF.Reducible.SourceUfSweepParentTypeSeed
import LNF.Reducible.SourceUfDryCallForestReceiver
import LNF.Reducible.SourceUfMakeSetFrames
import LNF.Reducible.SourceLnfStateCallerBinding

public section

/-! Bind the actual pred.keys() / DisjointSet constructor in the UF sweep.
    Existing constructor privacy derives the unchanged prior objects; this
    is not a supplied frame or a claim about the later find/union loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem init_forestField {before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (field : readAttribute before.heap (.reference self) "djs_forest" = some (.reference forest))
    (run : SourceOfflineDsuInitItemsRun self keys before after) :
    readAttribute after.heap (.reference self) "djs_forest" = some (.reference forest) := by
  induction run with
  | done => exact field
  | @next key rest itemAddress forestAddress beforeState madeState afterState written item forestRead write tail ih =>
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType field
    have frame := sourceOfflineDsuItemRun_existingFrame item _ _ typed
    have next : readAttribute madeState.heap (.reference self) "djs_forest" = some (.reference forest) := by
      simpa only [readAttribute,frame] using field
    exact ih ((dictionaryWrite_attribute_read _ _ _ _ _ _ _ write).trans next)

private theorem constructor_forestField {before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    readAttribute after.heap (.reference self) "djs_forest" = some (.reference forest) := by
  cases run with
  | create allocate dictionary assign items =>
    apply init_forestField (run := items)
    rw [ufAttributeAssign_read assign "djs_forest"]
    rfl

inductive SourceUfSweepDsuCallRun (pred self forest : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | call {entries : Int → Option Value} {keys : List Int} {after : OwnedHeap}
      (keysRead : before.heap pred = some (.dictionary entries keys))
      (constructor : SourceOfflineDsuConstructorRun self forest keys before after) :
      SourceUfSweepDsuCallRun pred self forest before after

theorem sourceUfSweep_disjointSetSeed {before after : OwnedHeap}
    {tree children intervals reverse graph pred self forest : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepDsuCallRun pred self forest before after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
    GraphCellRegistry after pred ∧ ExistingObjectFrame before.heap after.heap ∧
    after.owners self = some (.privateStorage 71) ∧
    before.heap self = none ∧ before.heap forest = none ∧
    readAttribute after.heap (.reference self) "djs_forest" = some (.reference forest) ∧
    ∃ entries keys, before.heap pred = some (.dictionary entries keys) ∧
      after.heap pred = some (.dictionary entries keys) ∧
      SourceOfflineDsuConstructorRun self forest keys before after := by
  cases run with
  | call keysRead constructor =>
    obtain ⟨memory,selfFresh⟩ := sourceOfflineDsuConstructorRun_memory
      (sourceOfflinePrivateMemory_start storage.core.live) constructor
    have caller := sourceLnfPrivateMemory_callerStorage
      (show CallerGraphStorage before tree children intervals reverse graph pred from
        ⟨storage.core,storage.graph,registry⟩) memory
    have field := constructor_forestField constructor
    have forestRead : sourceOfflineDsuForest after.heap self = some forest := by
      unfold sourceOfflineDsuForest
      rw [field]
      rfl
    exact ⟨⟨caller.core,caller.successors⟩,caller.predecessors,memory.objects,
      (sourceOfflineDsuConstructorRun_receiverOwner storage.core.live constructor).1,
      selfFresh,sourceOfflineDsuForest_fresh memory selfFresh forestRead,field,
      _,_,keysRead,(memory.objects _ _ keysRead).trans keysRead,constructor⟩

theorem sourceUfSweep_disjointSetSeed_rows {before after : OwnedHeap}
    {tree children intervals reverse graph pred self forest parents types : Nat}
    {parentEntries typeEntries : Int → Option Value} {parentOrder typeOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (parentRead : before.heap parents = some (.dictionary parentEntries parentOrder))
    (typeRead : before.heap types = some (.dictionary typeEntries typeOrder))
    (run : SourceUfSweepDsuCallRun pred self forest before after) :
    after.heap parents = some (.dictionary parentEntries parentOrder) ∧
    after.heap types = some (.dictionary typeEntries typeOrder) := by
  have frame := (sourceUfSweep_disjointSetSeed storage registry run).2.2.1
  exact ⟨(frame _ _ parentRead).trans parentRead,(frame _ _ typeRead).trans typeRead⟩

end LNF.Reducible.DfsD3
