module
public import OrdinaryBFSMixedPriority

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. A complete counted sweep establishes the same entry
invariant at the next depth. All fields concern the existing live
counted program and its queue rotation. -/
namespace DynamicLexBFS.OrdinaryBFSRepeatSweep
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSNumberingSweep
open OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit OrdinaryBFSInsertionWindow OrdinaryBFSInsertionQueues
open OrdinaryBFSFrontierPriority OrdinaryBFSLiveSweepRows OrdinaryBFSLiveSweepRun OrdinaryBFSLiveSweepOrder
open OrdinaryBFSMixedRotation OrdinaryBFSMixedPriority OrdinaryBFSMixedChildren OrdinaryBFSThirdRows
open OrdinaryBFSSecondWindow OrdinaryBFSSecondComplete OrdinaryBFSDispatchEntry OrdinaryBFSRowCounts
open OrdinaryBFSCountedSecond OrdinaryBFSCountedParent OrdinaryBFSPostTailRows
open OrdinaryBFSAfterHeadRows
open OrdinaryBFSInsertionLabels OrdinaryBFSLayerRecords OrdinaryBFSThirdFrontier
open OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

structure Sweep (G : α → α → Bool) (r y : α) (old : State α) (write lvl : Nat)
    (done layer scanned : List α) (s : OrdinaryBFSParentBody.State α) (sizes : α → Nat) : Prop where
  ready : OrdinaryBFSParentBody.Ready r (fromState old write) (done ++ layer) s
  counts : Correct r s.tree sizes
  levels : ∀ v ∈ layer, s.tree.level v = some lvl
  head : s.queues.exclude y = true
  idleLater : ∀ p, s.queues.later p = none
  entry : SweepEntry G r old lvl (done ++ layer) layer scanned s

theorem pending_at_next (G : α → α → Bool) (r : α) (old : State α) (depth : Nat)
    (start after : Queues α) (seen : List α) (log : List (Batch α))
    (rotated : Rotated start seen old log (rotate after))
    (sound : ∀ v ∈ targets log, AtDistance G r v (depth+1))
    (p : α) (active : after.later p ≠ none) : ∃ v, AtDistance G r v (depth+1) := by
  have scanned : p ∈ seen := by
    by_cases member : p ∈ seen
    · exact member
    · exact False.elim (active (rotated.emptyOthers p member))
  have found : p ∈ visited log := rotated.sequence.symm ▸ scanned
  obtain ⟨batch,listed,owner⟩ := List.mem_map.mp found
  have nonempty : batch.hits ≠ [] := by
    intro empty
    apply active
    change (rotate after).here p = none
    rw [←owner,rotated.rows batch listed,ite_eq_left empty]
  obtain ⟨v,member⟩ := List.exists_mem_of_ne_nil batch.hits nonempty
  exact ⟨v,sound v (List.mem_flatMap.mpr ⟨batch,listed,member⟩)⟩

theorem advance_sweep (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target write lvl : Nat) (done layer prior : List α)
    (s : OrdinaryBFSParentBody.State α) (sizes : α → Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (positive : 0 < lvl) (past : target ≤ lvl+1)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (start : Sweep (Dynamic.update true E x y) r y old write lvl done layer prior s sizes) :
    ∃ out written seen, runCountedRange succ r lvl layer.length done.length s sizes = some out ∧
      Sweep (Dynamic.update true E x y) r y old write (lvl+1) (done ++ layer) written seen
        (rotateState out.cursor.body.state) out.sizes ∧
      (∀ v ∈ written, ∃ p, Earliest (Dynamic.update true E x y) layer p v ∧
        VirtualTree.parent r out.cursor.body.state.tree v = some p ∧
        out.cursor.body.state.tree.level v = some (lvl+1)) ∧
      Writes succ r (lvl+1) (fromState old write) (done ++ layer) written seen s out.cursor.body.state ∧
      out.cursor.body.adjacencyVisits = (seen.map (fun v => (succ v).length)).sum ∧
      OrdinaryBFSParentBody.Ready r (fromState old write) ((done ++ layer) ++ written) out.cursor.body.state ∧
      (∀ p, out.cursor.body.state.queues.later p ≠ none → p ∈ written) ∧
      written.Pairwise (ParentOrder r out.cursor.body.state.tree layer) ∧
      (∀ p, out.cursor.body.state.queues.later p ≠ none →
        ∃ v, AtDistance (Dynamic.update true E x y) r v (lvl+2)) ∧
      (∀ p, p ∈ layer ∨ PrefixRow r s.tree (done ++ layer) p →
        PrefixRow r out.cursor.body.state.tree ((done ++ layer) ++ written) p) := by
  let G := Dynamic.update true E x y
  have first := initial_cut G r old lvl (done ++ layer) layer prior s start.entry
  obtain ⟨out,written,seen,run,post,counts,cut,labels,trace,visits,flags,order,parentOrder,linkedRows⟩ :=
    run_live_sweep E succ r old h x y lvl write 0 layer.length done layer prior [] s s sizes positive
      (by simp) start.entry first (by simpa only [List.append_nil] using start.ready) start.counts start.levels
  let t := out.cursor.body.state
  have ready : OrdinaryBFSParentBody.Ready r (fromState old write) ((done ++ layer) ++ written) t := by
    simpa only [List.nil_append] using post
  have full : ∀ v, v ∈ written ↔ AtDistance G r v (lvl+1) := by
    intro v
    have exactAt := cut.previous v
    simp only [List.nil_append,Nat.zero_add] at exactAt
    rw [exactAt]
    constructor
    · exact And.left
    · intro distance
      obtain ⟨p,earliest,_⟩ := start.entry.route v distance
      exact ⟨distance,p,List.idxOf_lt_length_of_mem earliest.1,earliest⟩
  have exactTrace : Writes succ r (lvl+1) (fromState old write) (done ++ layer) written seen s t := by
    simpa only [List.append_nil] using trace
  obtain ⟨log,rotation⟩ := record_sweep_exit E succ r old h x y target lvl write (done ++ layer) layer prior written
    seen s t begins past successors start.entry start.head start.idleLater exactTrace ready.written.unique full flags
  have quiet : written.Pairwise (fun b a => b ∉ seen → a ∈ old.order → old.level a = lvl+1 →
      old.order.idxOf b < old.order.idxOf a) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj prior quiet known depth
    have noMark : s.queues.exclude written[i] = false := Bool.eq_false_iff.mpr
      (fun yes => quiet ((flags _).mpr ⟨List.getElem_mem hi,yes⟩))
    exact List.pairwise_iff_getElem.mp order i j hi hj prior noMark known depth
  have priority := prioritize_rotation E succ r old h x y target lvl (done ++ layer) written seen s t log
    begins past successors (List.nodup_append.mp ready.written.unique).2.1 full rotation.active quiet
    (fun v member => ((flags v).mp member).1) start.entry.marked ready.marked rotation
  refine ⟨out,written,seen,by simpa only [Nat.add_zero] using run,?_,?_,exactTrace,visits,ready,?_,parentOrder,
    pending_at_next G r old (lvl+1) _ _ written log rotation.queues rotation.recorded.sound,?_⟩
  · refine ⟨rotate_ready r _ _ t ready,counts,?_,rotation.head,fun _ => rfl,?_⟩
    · intro v member
      obtain ⟨_,_,_,_,level⟩ := labels v member
      exact level
    · refine ⟨through_layer G r lvl (done ++ layer) written start.entry.through full,full,?_,?_,quiet,
        priority.route,priority.offers,priority.offerNodup,rotate_marked _ ready.marked,rotation.exclusions⟩
      · intro p d after metric
        simpa only [rotateState,List.nil_append] using cut.futureRows p d (by omega) metric
      · simpa only [rotateState,List.nil_append] using cut.original
  · intro v member
    obtain ⟨p,_,earliest,parent,level⟩ := labels v member
    exact ⟨p,earliest,parent,level⟩
  · intro p active
    by_cases member : p ∈ written
    · exact member
    · exact False.elim (active (rotation.queues.emptyOthers p member))
  · intro p completed
    apply (by simpa only [Nat.zero_add,List.append_nil,List.nil_append] using linkedRows p :
      (p ∈ layer ∧ 0 ≤ layer.idxOf p ∧ layer.idxOf p < layer.length) ∨
        PrefixRow r s.tree (done ++ layer) p → PrefixRow r t.tree ((done ++ layer) ++ written) p)
    exact completed.imp (fun mem => ⟨mem,Nat.zero_le _,List.idxOf_lt_length_of_mem mem⟩) id

theorem actual_third_configuration (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done second, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some second ∧
      Sweep (Dynamic.update true E x y) r y old w.write (target+1) done
        (secondLayer r old x y w done first.run.body.state) (headChildren old x y first.run.body.state)
        (rotateState second.cursor.body.state) second.sizes := by
  obtain ⟨w,first,done,second,read,runFirst,last,runSecond,ready,counts,_,levels,_,_,_,head,entry⟩ :=
    actual_third_dispatch_entry E succ r old h tree rel sizes counts x y target begins successors
  exact ⟨w,first,done,second,read,runFirst,last,runSecond,ready,counts,fun p member => (levels p member).2,
    head,fun _ => rfl,entry⟩

end DynamicLexBFS.OrdinaryBFSRepeatSweep
