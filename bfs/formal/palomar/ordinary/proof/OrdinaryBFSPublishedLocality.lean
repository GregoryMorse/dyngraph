module
public import OrdinaryBFSHistoryRecords
public import OrdinaryBFSInsertionNumberingFrame
public import OrdinaryBFSDeletionLocality
public import OrdinaryBFSAdjacencyFrame
public import OrdinaryBFSHistoryQueries
public import OrdinaryBFSInsertionFootprint
public import OrdinaryBFSDeletionFootprint
public import OrdinaryBFSDeletionReadTrace

@[expose] public section

set_option autoImplicit false

/-! BFS:37 and S06.histories. Bind the retained numbering and earlier
level endpoints to the actual published certificates of the mixed
execution. The same step also carries the concrete adjacency edit frame. -/
namespace DynamicLexBFS.OrdinaryBFSPublishedLocality
open OrdinaryBFSState OrdinaryBFSMixedStep OrdinaryBFSMixedStepRecords OrdinaryBFSGraphHistory
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyFrame
open OrdinaryBFSInsertionEntry OrdinaryBFSInsertionNumberingFrame OrdinaryBFSInsertionResultState
open OrdinaryBFSInsertionWindow OrdinaryBFSDeletionLocality OrdinaryBFSDeletionCost
open OrdinaryBFSDeletionPublication OrdinaryBFSInsertionLabels
open OrdinaryBFSHistoryRecords OrdinaryBFSHistoryQueries
open OrdinaryBFSTreeFootprint OrdinaryBFSUpdateAccounting OrdinaryBFSInsertionCost
open OrdinaryBFSNumberingSweep OrdinaryBFSIndexedActiveInsertion OrdinaryBFSAdjacencyStorage
open OrdinaryBFSDeletionReadTrace OrdinaryBFSDeletionLinkedScan OrdinaryBFSMeteredPrescan
variable {α : Type} [DecidableEq α]

def PrefixFrame (before after : Certificate α) (through : Nat) : Prop :=
  (∀ i, 0 < i → i ≤ through → after.view.order[i-1]? = before.view.order[i-1]?) ∧
  ∀ v i, before.view.index v = some i → i ≤ through → after.view.index v = some i

theorem order_at_same_index (G : α → α → Bool) (r : α) (a b : State α)
    (left : Valid G r a) (right : Valid G r b) (same : a.index = b.index) : a.order = b.order := by
  have propagate (s t : State α) (first : Valid G r s) (second : Valid G r t) (index : s.index = t.index)
      (i : Nat) (v : α) (atSource : s.order[i]? = some v) : t.order[i]? = some v := by
    obtain ⟨bound,slot⟩ := List.getElem?_eq_some_iff.mp atSource
    have located : Relabel.position s.order r i = v := (Relabel.position_eq s.order r i bound).trans slot
    have f := (inverse G r s first).2 i bound
    rw [located,index] at f
    obtain ⟨_,rank,position⟩ := (inverse G r t second).1 v (i+1) f
    have inside : i < t.order.length := by omega
    rw [Nat.add_sub_cancel,Relabel.position_eq t.order r i inside] at position
    exact List.getElem?_eq_some_iff.mpr ⟨inside,position⟩
  apply List.ext_getElem?
  intro i
  cases here : a.order[i]? with
  | some v => exact (propagate a b left right same i v here).symm
  | none =>
    cases there : b.order[i]? with
    | none => rfl
    | some v =>
      have found := propagate b a right left same.symm i v there
      rw [here] at found
      cases found

def InsertionFrame (r x y : α) (before after : Certificate α) : Prop :=
  match ArxivBFSInsertionGuard.start (guardState before.view) x y with
  | .unchanged => after = before
  | .missing => False
  | .sweep target => ∃ w, window before.view r x target = some w ∧ PrefixFrame before after w.last ∧
      ∀ k ≤ before.view.level x, after.ends[k]? = before.ends[k]?

theorem inserted_frame (E : α → α → Bool) (r x y : α) (before after : Certificate α)
    (old : ValidCertificate E r before) (new : ValidCertificate (Dynamic.update true E x y) r after)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (succ : α → List α)
    (input : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (ran : Evaluates r (vertices.length+1) (.add x y succ) before after) : InsertionFrame r x y before after := by
  let fuel := vertices.length+1
  cases start : ArxivBFSInsertionGuard.start (guardState before.view) x y with
  | unchanged =>
    rw [InsertionFrame,start]
    rcases ran with ⟨_,same⟩ | ⟨out,order,done,_⟩
    · exact same
    · simp [OrdinaryBFSInsertionEntry.insert,start] at done
  | missing =>
    rw [InsertionFrame,start]
    exact guard_defined E r before.view old.view x y start
  | sweep target =>
    obtain ⟨out,w,done,active,interval,returned⟩ := run_active_complete E succ r before.view old.view before.tree
      old.linked before.sizes old.cached before.ends old.endpoints x y target fuel vertices start input
      (fun v _ => all v) (Nat.le_refl _)
    obtain ⟨executed,numbered,indexed,boundaries⟩ := inserted_prefix_frame E succ r before.view old.view before.tree
      before.sizes before.ends old.endpoints x y target fuel w out done start interval active returned
    rcases ran with ⟨idle,_⟩ | ⟨result,order,ran,shape⟩
    · rw [executed] at idle
      cases idle
    · have eq := Option.some.inj (executed.symm.trans ran)
      cases eq
      rw [InsertionFrame,start]
      have snapshot := returned_joint_state E r before.view old.view x y w.write out done returned
      have validOrder : Valid (Dynamic.update true E x y) r (returnedState r out order) := by
        have changed := new.view
        rw [shape] at changed
        exact changed
      have orderEq : order = done := order_at_same_index (Dynamic.update true E x y) r
        (returnedState r out order) (returnedState r out done) validOrder snapshot.1 rfl
      rw [shape,orderEq]
      refine ⟨w,interval,⟨?_,indexed⟩,boundaries⟩
      intro i positive within
      exact (snapshot.2.2.2 i positive).symm.trans (numbered i positive within)

def DeletionFrame (x y : α) (before after : Certificate α) : Prop :=
  if before.view.parent y = some x then
    ∃ limit, before.view.ends (before.view.level x) = some limit ∧ PrefixFrame before after limit ∧
      (∀ k < before.view.level x, after.ends[k]? = before.ends[k]?) ∧
      ∀ v ∈ before.view.order, ¬ OrdinaryBFSDeletionPrescan.Below before.view.parent y v →
        v ∈ after.view.order ∧ after.view.parent v = before.view.parent v ∧ after.view.level v = before.view.level v
  else after = before

def DeletionReads (r x y : α) (before : Certificate α) (pred : α → List α) (out : MeteredReturn α) : Prop :=
  if before.view.parent y = some x then
    ∃ visits, linkedWalk r before.tree before.sizes x y before.view.order.length = some visits ∧
      (∀ v, (∃ p, (p,v) ∈ visits) ↔ OrdinaryBFSDeletionPrescan.Below before.view.parent y v) ∧
      out.work.adjacency = (scannedArcs pred visits).length ∧
      out.work.ancestorReads = (scannedPointers before.view.parent before.view.order.length y pred visits).length
  else out = inactive

theorem deleted_reads (E : α → α → Bool) (r x y : α) (before : Certificate α)
    (old : ValidCertificate E r before) (pred : α → List α)
    (input : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) (result : MeteredReturn α)
    (ran : deleteMetered before.view r before.tree before.sizes before.ends (fromState before.view 1)
      x y pred = some result) : DeletionReads r x y before pred result := by
  by_cases cut : before.view.parent y = some x
  · rw [DeletionReads,ite_eq_left cut]
    obtain ⟨out,visits,executed,plain,_,walk,region,degree⟩ := delete_cost_tree E r x y before.view old.view before.tree
      old.linked before.sizes old.cached before.ends old.endpoints (fromState before.view 1) rfl pred input cut
    have eq := Option.some.inj (executed.symm.trans ran)
    subst out
    obtain ⟨scan,sent,_,_,_⟩ := linked_meter_of_walk before.view r before.tree old.linked before.sizes old.cached x y pred visits walk
    obtain ⟨_,keys⟩ := prescan_reads before.view r x y before.tree old.linked before.sizes old.cached pred visits scan walk sent
    obtain ⟨body,ends,_,_,returned,_,_,_,_,_,_⟩ := delete_tree_frame E r x y before.view old.view before.tree old.linked
      before.sizes old.cached before.ends old.endpoints pred input cut
    have active : ∃ body ends, result.value = .repaired body ends := ⟨body,ends,Option.some.inj (plain.symm.trans returned)⟩
    have reads := metered_ancestor_count before.view r x y before.tree before.sizes before.ends (fromState before.view 1)
      pred result ran scan sent active
    exact ⟨visits,walk,region,degree.trans (scanned_arc_count pred visits).symm,reads.trans keys.symm⟩
  · rw [DeletionReads,ite_eq_right cut]
    have noScan := (delete_cost_inactive E r x y before.view old.view before.tree old.linked before.sizes before.ends
      (fromState before.view 1) pred cut).1
    exact Option.some.inj (ran.symm.trans noScan)

theorem deleted_frame (E : α → α → Bool) (r x y : α) (before after : Certificate α)
    (old : ValidCertificate E r before) (new : ValidCertificate (Dynamic.update false E x y) r after)
    (pred : α → List α) (input : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (result : MeteredReturn α)
    (ran : deleteMetered before.view r before.tree before.sizes before.ends (OrdinaryBFSNumberingSweep.fromState before.view 1)
      x y pred = some result)
    (real : Published r before after result.value) : DeletionFrame x y before after := by
  by_cases cut : before.view.parent y = some x
  · rw [DeletionFrame,ite_eq_left cut]
    obtain ⟨body,boundary,done,limit,executed,endpoint,numbered,indexed,ends,fields,_⟩ :=
      delete_tree_frame E r x y before.view old.view before.tree old.linked before.sizes old.cached
        before.ends old.endpoints pred input cut
    obtain ⟨out,metered,plain,_,_⟩ := delete_full_work E r x y before.view old.view before.tree old.linked
      before.sizes old.cached before.ends old.endpoints (OrdinaryBFSNumberingSweep.fromState before.view 1) rfl pred input
    have same : out = result := Option.some.inj (metered.symm.trans ran)
    subst out
    rw [Option.some.inj (plain.symm.trans executed)] at real
    obtain ⟨order,shape,reads⟩ := real
    rw [publish_flags] at shape
    refine ⟨limit,endpoint,⟨?_,?_⟩,?_,?_⟩
    · intro i positive within
      rw [shape]
      exact (reads i positive).symm.trans (numbered i positive within)
    · rw [shape]; exact indexed
    · rw [shape]; exact ends
    · intro v member away
      obtain ⟨_,parent,level⟩ := fields v member away
      have tree : after.tree = body.tree := congrArg Certificate.tree shape
      have reachable : v ∈ after.view.order := by
        have source := congrFun new.linked.levels v
        rw [tree,level] at source
        by_cases h : v ∈ after.view.order
        · exact h
        · simp [guardState,h] at source
      refine ⟨reachable,?_,?_⟩
      · rw [shape]; exact parent
      · rw [shape]
        simp [publish,OrdinaryBFSDeletionCertificate.representedState,storedLevel,level]
  · rw [DeletionFrame,ite_eq_right cut]
    have idle := (delete_cost_inactive E r x y before.view old.view before.tree old.linked before.sizes before.ends
      (OrdinaryBFSNumberingSweep.fromState before.view 1) pred cut).1
    have same : result = inactive := Option.some.inj (ran.symm.trans idle)
    subst result
    exact real

theorem published_tree_step (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (E : α → α → Bool) (s t : Snapshot α) (old : Maintains E r s)
    (add : Bool) (x y : α) (counts : Work) (units : Nat) (step : StepRecords r vertices E s t add x y counts units) :
    ∃ writes, Trace s.cert.tree t.cert.tree writes := by
  cases add with
  | false =>
    obtain ⟨out,ran,published,_,_,_⟩ := step.phases
    obtain ⟨writes,walk⟩ := OrdinaryBFSDeletionFootprint.deletion_footprint _ r x y _ _ _ _ _ out ran
    cases value : out.value with
    | unchanged =>
      rw [value] at published walk
      change t.cert = s.cert at published
      rw [published]
      exact ⟨Writes.empty,.idle _⟩
    | repaired body ends =>
      rw [value] at published walk
      obtain ⟨order,shape,_⟩ := published
      rw [shape]
      exact ⟨writes,walk⟩
  | true =>
    let graph := (edit true s.graph x y).1
    let succ := rowsOf graph.successor
    have graphSpec := (edit_correct true E s.graph _ _ old.graph x y).1
    have unique : ∀ v, (succ v).Nodup := by
      unfold succ
      rw [(rows_exact (Dynamic.update true E x y) graph _ _ graphSpec).1]
      exact OwnedChildMove.row_nodup _ _ graphSpec.forward.rows_linked
    have input : Inputs E r vertices (.add x y succ) := (updated_input true E s.graph _ _ old.graph r x y vertices all).1
    have metered := step.metered
    rw [step.graph] at metered
    change Metered r (vertices.length+1) (.add x y succ) s.cert t.cert counts units at metered
    obtain ⟨out,reference,ran,_,agrees,published,_,_⟩ := metered
    obtain ⟨writes,walk⟩ := OrdinaryBFSInsertionFootprint.insertion_footprint E r x y s.cert old.valid old.sparse
      succ input.1 vertices all unique (vertices.length+1) out ran
    cases out <;> cases reference
    · change t.cert = s.cert at published
      rw [published]
      exact ⟨Writes.empty,.idle _⟩
    · exact False.elim agrees
    · exact False.elim agrees
    · obtain ⟨order,shape⟩ := published
      rw [shape]
      exact ⟨writes,agrees.tree ▸ walk⟩

def GraphFrame (add : Bool) (before after : GraphIndex α) (x y : α) : Prop :=
  (∀ a ∉ linkWrites add before.successor x y,
    after.successor.links.next a = before.successor.links.next a ∧
    after.successor.links.prev a = before.successor.links.prev a) ∧
  (∀ a ∉ linkWrites add before.predecessor y x,
    after.predecessor.links.next a = before.predecessor.links.next a ∧
    after.predecessor.links.prev a = before.predecessor.links.prev a) ∧
  (∀ key, key ≠ (x,y) → after.successor.seen key = before.successor.seen key) ∧
  (∀ key, key ≠ (y,x) → after.predecessor.seen key = before.predecessor.seen key) ∧
  (∀ q, q ≠ x → after.successor.sizes q = before.successor.sizes q) ∧
  (∀ q, q ≠ y → after.predecessor.sizes q = before.predecessor.sizes q)

def RetainedStep (r : α) (before after : Snapshot α) (add : Bool) (x y : α) : Prop :=
  GraphFrame add before.graph after.graph x y ∧
    (∃ writes, Trace before.cert.tree after.cert.tree writes ∧ Outside before.cert.tree after.cert.tree writes) ∧
    match add with
    | true => InsertionFrame r x y before.cert after.cert
    | false => DeletionFrame x y before.cert after.cert ∧
        ∃ out, deleteMetered before.cert.view r before.cert.tree before.cert.sizes before.cert.ends
          (fromState before.cert.view 1) x y (rowsOf after.graph.predecessor) = some out ∧
          DeletionReads r x y before.cert (rowsOf after.graph.predecessor) out

theorem retained_step (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (E : α → α → Bool) (s t : Snapshot α) (old : Maintains E r s)
    (add : Bool) (x y : α) (counts : Work) (units : Nat) (step : StepRecords r vertices E s t add x y counts units) :
    RetainedStep r s t add x y := by
  have graph : GraphFrame add s.graph t.graph x y := by
    rw [step.graph]
    exact edit_frames add s.graph x y
  have input := (updated_input add E s.graph _ _ old.graph r x y vertices all).1
  have evaluated := step.evaluated
  rw [step.graph] at evaluated
  obtain ⟨writes,walk⟩ := published_tree_step r vertices all E s t old add x y counts units step
  refine ⟨graph,⟨writes,walk,walk.frame⟩,?_⟩
  cases add with
  | false =>
    have phase := step.phases
    obtain ⟨result,ran,real,_,_,_⟩ := phase
    refine ⟨deleted_frame E r x y s.cert t.cert old.valid step.valid.valid _ input result ran real,?_⟩
    rw [step.graph]
    exact ⟨result,ran,deleted_reads E r x y s.cert old.valid _ input result ran⟩
  | true =>
    exact inserted_frame E r x y s.cert t.cert old.valid step.valid.valid vertices all _ input.1 evaluated

inductive HistoryFrames (r : α) : Snapshot α → List (ArcEdit α) → Snapshot α → Prop where
  | nil (s : Snapshot α) : HistoryFrames r s [] s
  | cons {s t f add x y rest} (retained : RetainedStep r s t add x y)
      (tail : HistoryFrames r t rest f) : HistoryFrames r s ((add,x,y)::rest) f

theorem retained_history (r : α) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (E : α → α → Bool) (start final : Snapshot α) (ops : List (ArcEdit α)) (time volume : Nat)
    (old : Maintains E r start) (history : HistoryRecords r vertices E start ops final time volume) :
    HistoryFrames r start ops final := by
  induction history with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (retained_step r vertices all _ _ _ old _ _ _ _ _ step) (ih step.valid)

theorem initialized_published_locality (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    ∃ start final initTime time volume,
      start.graph = (buildInto (outgoing vertices succ) indexedEmpty).1 ∧
      OrdinaryBFSInitializationCost.initializeMetered succ r vertices = some (start.cert,initTime) ∧
      Maintains E r start ∧ HistoryRecords r vertices E start ops final time volume ∧
      HistoryFrames r start ops final ∧ Maintains (graphAfterEdits E ops) r final ∧ CutRecords vertices final ∧
      initTime+time ≤ 100*(1+vertices.length+(outgoing vertices succ).length)+4116*volume := by
  obtain ⟨start,final,i,t,v,_,_,stored,_,_,_,meter,_,_,_,valid,_,steps,_,last,fit,spent⟩ :=
    initialized_history_records E r vertices all unique succ rows distinct ops
  exact ⟨start,final,i,t,v,stored,meter,valid,steps,retained_history r vertices all E start final ops t v valid steps,last,fit,spent⟩

theorem query_at_recorded_cut (r : α) (vertices : List α) (E : α → α → Bool) (start final : Snapshot α)
    (passed pending : List (ArcEdit α)) (time volume : Nat) (old : Maintains E r start)
    (history : HistoryRecords r vertices E start (passed ++ pending) final time volume) :
    ∃ s leftTime leftVolume rightTime rightVolume,
      HistoryRecords r vertices E start passed s leftTime leftVolume ∧
      HistoryRecords r vertices (graphAfterEdits E passed) s pending final rightTime rightVolume ∧
      QueryReady (graphAfterEdits E passed) r s.cert ∧ CutRecords vertices s := by
  obtain ⟨s,lt,lv,rt,rv,left,right,holds,fit,_,_⟩ :=
    history_cut_records r vertices E start final passed pending time volume old history
  exact ⟨s,lt,lv,rt,rv,left,right,certified_queries _ r s.cert holds.valid,fit⟩

end DynamicLexBFS.OrdinaryBFSPublishedLocality
