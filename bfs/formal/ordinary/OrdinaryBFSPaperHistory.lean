module
public import OrdinaryBFSInsertionWholeReads
public import OrdinaryBFSRepairReadTrace
public import OrdinaryBFSStaticAndSetup

@[expose] public section

set_option autoImplicit false

/-! S06.histories, BFS:18-20 and BFS:37. The per-call locality and
operation bounds are attached to the same published states and the
same metered transitions in an arbitrary initialized history. -/
namespace DynamicLexBFS.OrdinaryBFSPaperHistory
open OrdinaryBFSInsertionWholeReads OrdinaryBFSRepairReadTrace OrdinaryBFSStaticAndSetup
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory OrdinaryBFSAdjacencyStorage
open OrdinaryBFSInsertionCost OrdinaryBFSDeletionCost OrdinaryBFSDeletionPublication
open OrdinaryBFSMixedStepRecords OrdinaryBFSMixedStep OrdinaryBFSUpdateAccounting
open OrdinaryBFSNumberingSweep OrdinaryBFSPublishedLocality OrdinaryBFSHistoryRecords
variable {α : Type} [DecidableEq α]

def UpdateReads (r : α) (vertices : List α) (s t : Snapshot α) (x y : α) (counts : Work) (units : Nat) : Bool → Prop
  | true => ∃ result,
    insertMetered (rowsOf t.graph.successor) r s.cert.tree (fromState s.cert.view 1)
      s.cert.sizes s.cert.ends x y (vertices.length+1) = some result ∧
    counts = insertCounts result ∧ units = insertUnits result ∧
    MeteredReadTrace (rowsOf t.graph.successor) r x y s.cert result
  | false => ∃ result,
    deleteMetered s.cert.view r s.cert.tree s.cert.sizes s.cert.ends (fromState s.cert.view 1)
      x y (rowsOf t.graph.predecessor) = some result ∧
    Published r s.cert t.cert result.value ∧ counts = result.work ∧ units = result.units ∧
    DeletionReads r x y s.cert (rowsOf t.graph.predecessor) result ∧
    (if s.cert.view.parent y = some x then RepairAndCleanupReads r x y s result else result = inactive)

theorem update_reads (E : α → α → Bool) (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (s t : Snapshot α) (old : Maintains E r s) (add : Bool) (x y : α) (counts : Work) (units : Nat)
    (step : StepRecords r vertices E s t add x y counts units) : UpdateReads r vertices s t x y counts units add := by
  cases add with
  | true =>
    unfold UpdateReads
    rw [step.graph]
    obtain ⟨result,ran,_,p,xu⟩ := step.phases
    let graph := (edit true s.graph x y).1
    let succ := rowsOf graph.successor
    have graphSpec := (edit_correct true E s.graph _ _ old.graph x y).1
    have unique : ∀ v, (succ v).Nodup := by
      unfold succ
      rw [(rows_exact (Dynamic.update true E x y) graph _ _ graphSpec).1]
      exact OwnedChildMove.row_nodup _ _ graphSpec.forward.rows_linked
    have input : Inputs E r vertices (.add x y succ) := (updated_input true E s.graph _ _ old.graph r x y vertices all).1
    exact ⟨result,ran,p,xu,metered_reads E r x y s.cert old.valid old.sparse succ input.1 vertices all unique _ result ran⟩
  | false =>
    obtain ⟨result,ran,published,p,xu,path⟩ := step.phases
    have input := (updated_input false E s.graph _ _ old.graph r x y vertices all).1
    have reads := deleted_reads E r x y s.cert old.valid _ input result ran
    have graph : rowsOf t.graph.predecessor = rowsOf (edit false s.graph x y).1.predecessor := by rw [step.graph]
    unfold UpdateReads
    rw [graph]
    refine ⟨result,ran,published,p,xu,reads,?_⟩
    rcases path with ⟨away,unchanged⟩ | ⟨cut,repair⟩
    · simpa [away] using unchanged
    · simpa [cut] using deletion_owner_and_cleanup_reads r x y s vertices result ran repair

inductive PaperHistory (r : α) (vertices : List α) :
    (α → α → Bool) → Snapshot α → List (ArcEdit α) → Snapshot α → Nat → Nat → Prop where
  | nil {E s} (holds : Maintains E r s) (fit : CutRecords vertices s) : PaperHistory r vertices E s [] s 0 0
  | cons {E s t f add x y rest counts units time volume}
      (step : StepRecords r vertices E s t add x y counts units)
      (writes : RetainedStep r s t add x y)
      (reads : UpdateReads r vertices s t x y counts units add)
      (tail : PaperHistory r vertices (Dynamic.update add E x y) t rest f time volume) :
      PaperHistory r vertices E s ((add,x,y)::rest) f ((edit add s.graph x y).2+units+time) (counts.volume+volume)

theorem framed_execution (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (E : α → α → Bool) (start final : Snapshot α) (ops : List (ArcEdit α)) (time volume : Nat)
    (old : Maintains E r start) (trace : HistoryRecords r vertices E start ops final time volume) :
    PaperHistory r vertices E start ops final time volume := by
  induction trace with
  | nil holds fit => exact .nil holds fit
  | cons step _ ih =>
    exact .cons step (retained_step r vertices all _ _ _ old _ _ _ _ _ step)
      (update_reads _ r vertices all _ _ old _ _ _ _ _ step) (ih step.valid)

theorem initialized_paper_history (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    let inputArcs := outgoing vertices succ
    let registered := buildInto inputArcs indexedEmpty
    ∃ start final initTime time volume,
      start.graph = registered.1 ∧
      OrdinaryBFSInitializationCost.initializeMetered succ r vertices = some (start.cert,initTime) ∧
      Maintains E r start ∧ PaperHistory r vertices E start ops final time volume ∧
      Maintains (graphAfterEdits E ops) r final ∧ CutRecords vertices final ∧
      registered.2+initTime+time ≤ 120*(1+vertices.length+inputArcs.length)+4116*volume := by
  obtain ⟨start,final,i,t,v,graph,init,holds,steps,_,last,records,cost⟩ :=
    initialized_setup_and_update_cost E r vertices all unique succ rows distinct ops
  exact ⟨start,final,i,t,v,graph,init,holds,framed_execution r vertices all E start final ops t v holds steps,last,records,cost⟩

end DynamicLexBFS.OrdinaryBFSPaperHistory
