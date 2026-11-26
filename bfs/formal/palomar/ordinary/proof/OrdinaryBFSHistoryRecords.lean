module
public import OrdinaryBFSMixedStepRecords
public import OrdinaryBFSInitializationLifetime
public import OrdinaryBFSFifoRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:08, BFS:14, BFS:18–20 and BFS:revised:accounting. A single
initialized mixed execution carries published certificates, phase
records, and the exact sum of the charged calls. Its trace is a proof
object over the executed sequence, separate from the algorithm state. -/
namespace DynamicLexBFS.OrdinaryBFSHistoryRecords
open OrdinaryBFSMixedStepRecords OrdinaryBFSPersistentRecords OrdinaryBFSGraphHistory OrdinaryBFSGraphEdit
open OrdinaryBFSAdjacencyStorage OrdinaryBFSInitializationLifetime OrdinaryBFSIndexedInitializationSpace
open OrdinaryBFSInitializedHistory OrdinaryBFSInitializationCost OrdinaryBFSDeletionCost
open OrdinaryBFSFifoRecords
variable {α : Type} [DecidableEq α]

inductive HistoryRecords (r : α) (vertices : List α) :
    (α → α → Bool) → Snapshot α → List (ArcEdit α) → Snapshot α → Nat → Nat → Prop where
  | nil {E s} (holds : Maintains E r s) (fit : CutRecords vertices s) :
      HistoryRecords r vertices E s [] s 0 0
  | cons {E s t f add x y rest counts units time volume}
      (step : StepRecords r vertices E s t add x y counts units)
      (tail : HistoryRecords r vertices (Dynamic.update add E x y) t rest f time volume) :
      HistoryRecords r vertices E s ((add,x,y)::rest) f ((edit add s.graph x y).2+units+time) (counts.volume+volume)

theorem mixed_history_records (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (ops : List (ArcEdit α)) (E : α → α → Bool) (start : Snapshot α) (holds : Maintains E r start) :
    ∃ final time volume, HistoryRecords r vertices E start ops final time volume := by
  induction ops generalizing E start with
  | nil => exact ⟨start,0,0,.nil holds (persistent_records E r start holds vertices all unique)⟩
  | cons op rest ih =>
    obtain ⟨add,x,y⟩ := op
    obtain ⟨next,counts,units,current⟩ := step_records E r start holds vertices all unique add x y
    obtain ⟨final,time,volume,tail⟩ := ih _ next current.valid
    exact ⟨final,_,_,.cons current tail⟩

theorem history_properties (r : α) (vertices : List α) (E : α → α → Bool) (start : Snapshot α)
    (ops : List (ArcEdit α)) (final : Snapshot α) (time volume : Nat)
    (trace : HistoryRecords r vertices E start ops final time volume) :
    WithGraph r (vertices.length+1) E start ops final ∧
      Maintains (graphAfterEdits E ops) r final ∧ CutRecords vertices final ∧ time ≤ 4116*volume := by
  induction trace with
  | nil holds fit => exact ⟨.nil _ _,holds,fit,by simp⟩
  | cons current _ ih =>
    have each := current.cost
    exact ⟨.cons current.graph current.evaluated current.valid ih.1,ih.2.1,ih.2.2.1,by omega⟩

theorem history_cut_records (r : α) (vertices : List α) (E : α → α → Bool) (start final : Snapshot α)
    (passed pending : List (ArcEdit α)) (time volume : Nat)
    (holds : Maintains E r start) (trace : HistoryRecords r vertices E start (passed ++ pending) final time volume) :
    ∃ s leftTime leftVolume rightTime rightVolume,
      HistoryRecords r vertices E start passed s leftTime leftVolume ∧
      HistoryRecords r vertices (graphAfterEdits E passed) s pending final rightTime rightVolume ∧
      Maintains (graphAfterEdits E passed) r s ∧ CutRecords vertices s ∧
      time = leftTime+rightTime ∧ volume = leftVolume+rightVolume := by
  induction passed generalizing E start time volume with
  | nil =>
    have fit : CutRecords vertices start := by
      cases trace with
      | nil _ fit => exact fit
      | cons current _ => exact current.before
    exact ⟨start,0,0,time,volume,.nil holds fit,trace,holds,fit,by simp,by simp⟩
  | cons op rest ih =>
    obtain ⟨add,x,y⟩ := op
    cases trace with
    | cons current later =>
      obtain ⟨s,lt,lv,rt,rv,first,last,valid,fit,timeEq,volumeEq⟩ := ih _ _ _ _ current.valid later
      exact ⟨s,_,_,rt,rv,.cons current first,last,valid,fit,by omega,by omega⟩

theorem initialized_history_records (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    let inputArcs := outgoing vertices succ
    let n := vertices.length
    ∃ start final initTime time volume linked linkUnits,
      start.graph = (buildInto inputArcs indexedEmpty).1 ∧
      BuildSpace n inputArcs.length indexedEmpty inputArcs ∧ FifoRecordTrace vertices succ n 0 (OrdinaryBFSQueue.seed r) ∧
      initializeCertificate succ r vertices = some start.cert ∧ initializeMetered succ r vertices = some (start.cert,initTime) ∧
      linkMetered r start.cert.view start.cert.view.order.tail (OrdinaryBFSLinkedInit.seed r) = some (linked,linkUnits) ∧
      LinkStages r start.cert.view n start.cert.view.order.tail (OrdinaryBFSLinkedInit.seed r) linked ∧ linked.tree = start.cert.tree ∧
      Maintains E r start ∧ CutRecords vertices start ∧ HistoryRecords r vertices E start ops final time volume ∧
      WithGraph r (n+1) E start ops final ∧ Maintains (graphAfterEdits E ops) r final ∧ CutRecords vertices final ∧
      initTime+time ≤ 100*(1+n+inputArcs.length)+4116*volume := by
  let inputArcs := outgoing vertices succ
  obtain ⟨c,initTime,linked,linkUnits,build,fifo,linkRan,linkTrace,linkedTree,initialized,meter,initial,_,budget⟩ :=
    initialization_lifetime E r vertices all unique succ rows distinct
  let start : Snapshot α := ⟨(buildInto inputArcs indexedEmpty).1,c⟩
  obtain ⟨final,time,volume,trace⟩ := mixed_history_records r vertices all unique ops E start initial
  obtain ⟨executed,holds,fit,spent⟩ := history_properties r vertices E start ops final time volume trace
  have fifoTrace := fifo_records vertices unique succ vertices.length 0 _ fifo (by rw [seed_child_slots]; exact Nat.zero_le _)
  exact ⟨start,final,initTime,time,volume,linked,linkUnits,rfl,build,fifoTrace,initialized,meter,linkRan,linkTrace,linkedTree,
    initial,persistent_records E r start initial vertices all unique,trace,executed,holds,fit,by omega⟩

end DynamicLexBFS.OrdinaryBFSHistoryRecords
