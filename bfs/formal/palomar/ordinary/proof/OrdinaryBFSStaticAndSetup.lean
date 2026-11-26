module
public import OrdinaryBFSPublishedLocality

@[expose] public section

set_option autoImplicit false

/-! BFS:08, BFS:14 and S07.cost. The same graph registration and metered
certificate construction used by the initialized update history have a
linear setup charge. This theorem counts graph registration separately
from the FIFO bound for an already given adjacency list. -/
namespace DynamicLexBFS.OrdinaryBFSStaticAndSetup
open OrdinaryBFSAdjacencyStorage OrdinaryBFSGraphHistory
open OrdinaryBFSFifoRecords OrdinaryBFSInitializationCost OrdinaryBFSHistoryRecords
open OrdinaryBFSPublishedLocality OrdinaryBFSGraphEdit OrdinaryBFSInitialize
open OrdinaryBFSIndexedInitializationSpace OrdinaryBFSState OrdinaryBFSMixedStepRecords
variable {α : Type} [DecidableEq α]

theorem static_bfs (E : α → α → Bool) (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup) :
    let out := runMetered succ vertices.length 0 (OrdinaryBFSQueue.seed r)
    out.1 = initializeBFS succ r vertices ∧ Valid E r out.1.state ∧
    12+out.2 ≤ 20*(1+vertices.length+(outgoing vertices succ).length) ∧
    FifoRecordTrace vertices succ vertices.length 0 (OrdinaryBFSQueue.seed r) := by
  obtain ⟨same,valid,_,_,cost⟩ := fifo_cost E r vertices all succ rows distinct
  have trace := initialized_fifo_states E r vertices all succ rows distinct
  have slots : childSlots vertices (OrdinaryBFSQueue.seed r) ≤ (OrdinaryBFSQueue.seed r).order.length := by
    rw [seed_child_slots]
    exact Nat.zero_le _
  exact ⟨same,valid,cost,fifo_records vertices unique succ vertices.length 0 _ trace slots⟩

theorem initialized_setup_and_update_cost (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    let inputArcs := outgoing vertices succ
    let registered := buildInto inputArcs indexedEmpty
    ∃ start final initTime time volume,
      start.graph = registered.1 ∧ initializeMetered succ r vertices = some (start.cert,initTime) ∧
      Maintains E r start ∧ HistoryRecords r vertices E start ops final time volume ∧
      HistoryFrames r start ops final ∧ Maintains (graphAfterEdits E ops) r final ∧
      CutRecords vertices final ∧
      registered.2+initTime+time ≤ 120*(1+vertices.length+inputArcs.length)+4116*volume := by
  obtain ⟨start,final,initTime,time,volume,graph,initialized,valid,history,frames,last,storage,cost⟩ :=
    initialized_published_locality E r vertices all unique succ rows distinct ops
  have added := (build_from_rows E vertices all succ rows).2
  exact ⟨start,final,initTime,time,volume,graph,initialized,valid,history,frames,last,storage,by omega⟩

end DynamicLexBFS.OrdinaryBFSStaticAndSetup
