module
public import OrdinaryBFSPaperSpace

@[expose] public section

set_option autoImplicit false

/-! S08.reconcile, BFS:08, BFS:14, BFS:18–20, BFS:34, BFS:37 and
BFS:revised:accounting. At every prefix of the same initialized metered
execution, split the trace without dropping its read and write locality,
and use that very certificate for queries, storage and exact charge. -/
namespace DynamicLexBFS.OrdinaryBFSPaperCuts
open OrdinaryBFSGraphEdit OrdinaryBFSGraphHistory OrdinaryBFSGraphStep OrdinaryBFSAdjacencyStorage
open OrdinaryBFSMixedStepRecords OrdinaryBFSPaperHistory OrdinaryBFSPaperSpace OrdinaryBFSHistoryQueries
open OrdinaryBFSInitializationCost
variable {α : Type} [DecidableEq α]

theorem paper_cut (r : α) (vertices : List α) (E : α → α → Bool) (start final : Snapshot α)
    (passed pending : List (ArcEdit α)) (time volume : Nat)
    (valid : Maintains E r start) (trace : PaperHistory r vertices E start (passed ++ pending) final time volume) :
    ∃ cut leftTime rightTime leftVolume rightVolume,
      PaperHistory r vertices E start passed cut leftTime leftVolume ∧
      PaperHistory r vertices (graphAfterEdits E passed) cut pending final rightTime rightVolume ∧
      Maintains (graphAfterEdits E passed) r cut ∧ CutRecords vertices cut ∧
      QueryReady (graphAfterEdits E passed) r cut.cert ∧
      time = leftTime+rightTime ∧ volume = leftVolume+rightVolume := by
  induction passed generalizing E start time volume with
  | nil =>
    have fit : CutRecords vertices start := by
      cases trace with
      | nil _ fit => exact fit
      | cons step _ _ _ => exact step.before
    exact ⟨start,0,time,0,volume,.nil valid fit,trace,valid,fit,
      certified_queries E r start.cert valid.valid,by simp,by simp⟩
  | cons op rest ih =>
    obtain ⟨add,x,y⟩ := op
    cases trace with
    | cons step writes reads tail =>
      obtain ⟨cut,lt,rt,lv,rv,left,right,holds,fit,queries,sameTime,sameVolume⟩ :=
        ih _ _ _ _ step.valid tail
      exact ⟨cut,_,rt,_,rv,.cons step writes reads left,right,holds,fit,queries,by omega,by omega⟩

theorem initialized_paper_cuts (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    let arcs := outgoing vertices succ
    let registered := buildInto arcs indexedEmpty
    ∃ start final initTime time volume,
      start.graph = registered.1 ∧ initializeMetered succ r vertices = some (start.cert,initTime) ∧
      PaperHistory r vertices E start ops final time volume ∧
      registered.2+initTime+time ≤ 120*(1+vertices.length+arcs.length)+4116*volume ∧
      ∀ passed pending, ops = passed ++ pending →
        ∃ cut leftTime rightTime leftVolume rightVolume,
          PaperHistory r vertices E start passed cut leftTime leftVolume ∧
          PaperHistory r vertices (graphAfterEdits E passed) cut pending final rightTime rightVolume ∧
          Maintains (graphAfterEdits E passed) r cut ∧ CutRecords vertices cut ∧
          QueryReady (graphAfterEdits E passed) r cut.cert ∧
          time = leftTime+rightTime ∧ volume = leftVolume+rightVolume := by
  obtain ⟨start,final,i,t,v,graph,init,holds,trace,_,_,cost⟩ :=
    initialized_paper_history E r vertices all unique succ rows distinct ops
  exact ⟨start,final,i,t,v,graph,init,trace,cost,fun passed pending split =>
    paper_cut r vertices E start final passed pending t v holds (split ▸ trace)⟩

end DynamicLexBFS.OrdinaryBFSPaperCuts
