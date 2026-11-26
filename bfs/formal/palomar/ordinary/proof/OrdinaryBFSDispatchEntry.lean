module
public import OrdinaryBFSFrontierPriority
public import OrdinaryBFSMixedParent

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The returned second-sweep cursor supplies the third
sweep's actual owner reads, maintained row sizes, and child guards. -/
namespace DynamicLexBFS.OrdinaryBFSDispatchEntry
open OrdinaryBFSFrontierPriority OrdinaryBFSMixedChildren OrdinaryBFSHeadEffects OrdinaryBFSState
open OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSSecondComplete
open OrdinaryBFSInsertionWindow OrdinaryBFSInsertionQueues OrdinaryBFSNumberingSweep OrdinaryBFSCountedSecond
open OrdinaryBFSPostTailRows OrdinaryBFSRowCounts
open OrdinaryBFSAfterHeadRows
variable {α : Type} [DecidableEq α]

theorem routed_mode (old : OrdinaryBFSState.State α) (s : OrdinaryBFSParentBody.State α)
    (r p v : α) (lvl : Nat) (scans : List α) (ownerRoot : p ≠ r) (initial : Queues α)
    (route : Route old initial scans p v lvl)
    (offers : s.queues.here p = initial.here p) (monitor : s.queues.monitor v = initial.monitor v)
    (parent : VirtualTree.parent r s.tree v = old.parent v) (level : s.tree.level v = (oldFields old).level v) :
    Mode r p v lvl s := by
  have bucketEq : bucket s.queues.here p = bucket initial.here p := by simp only [bucket,offers]
  cases route with
  | promote different offered unmonitored =>
    have notChild : s.tree.parent v ≠ some p := by
      intro raw
      exact different (parent.symm.trans ((VirtualTree.raw_nonroot r s.tree v p ownerRoot).mpr raw))
    refine .scan (by simp [Kind,bucketEq,monitor,offered,notChild,unmonitored]) ?_
    intro empty
    have absent := offers.symm.trans empty
    simp [bucket,absent] at offered
  | monitor retains watched active noOffer =>
    have child := (VirtualTree.raw_nonroot r s.tree v p ownerRoot).mp (parent.trans retains)
    exact .scan (by simp [Kind,bucketEq,monitor,noOffer p,child,watched]) (offers.symm ▸ active)
  | retain retains unmonitored noOffer known depth _ _ =>
    have stored : s.tree.level v = some lvl := by simpa [oldFields,guardState,known,depth] using level
    exact .retain (parent.trans retains) stored (bucketEq.symm ▸ noOffer p) (monitor.trans unmonitored)

theorem actual_third_dispatch_entry (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done out, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      let layer := secondLayer r old x y w done first.run.body.state
      let s := rotateState out.cursor.body.state
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) s ∧
      Correct r s.tree out.sizes ∧
      (∀ p, p ∈ layer ↔ AtDistance (Dynamic.update true E x y) r p (target+1)) ∧
      (∀ p ∈ layer, p ≠ r ∧ s.tree.level p = some (target+1)) ∧
      s.numbering.next = done.length+layer.length+1 ∧
      (∀ i (inside : i < layer.length), s.numbering.read (done.length+i+1) = some layer[i]) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+2) →
        ∃ p, Earliest (Dynamic.update true E x y) layer p v ∧ Mode r p v (target+2) s) ∧
      s.queues.exclude y = true ∧
      SweepEntry (Dynamic.update true E x y) r old (target+1) (done ++ layer) layer
        (headChildren old x y first.run.body.state) s := by
  obtain ⟨w,first,done,out,_,read,firstRun,last,secondRun,ready,sizesOk,coverage,levels,_,original,_,_,_,head,source⟩ :=
    actual_third_frontier_priority E succ r old h tree rel sizes counts x y target begins successors
  let layer := secondLayer r old x y w done first.run.body.state
  let s := rotateState out.cursor.body.state
  have rotatedReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) s :=
    rotate_ready _ _ _ _ ready
  have nonroot (p : α) (member : p ∈ layer) : p ≠ r := by
    intro eq
    subst p
    have impossible := ((coverage r).mp member).2 0 .root
    omega
  refine ⟨w,first,done,out,read,firstRun,last,secondRun,rotatedReady,sizesOk,coverage,
    fun p member => ⟨nonroot p member,levels p member⟩,?_,?_,?_,head,source⟩
  · change s.numbering.next = done.length+layer.length+1
    simpa only [List.length_append] using rotatedReady.written.next
  · intro i inside
    change i < layer.length at inside
    change out.cursor.body.state.numbering.read (done.length+i+1) = some layer[i]
    have inWritten : done.length+i < (done ++ layer).length := by rw [List.length_append]; omega
    have stored := ready.written.readDone (done.length+i) inWritten
    change out.cursor.body.state.numbering.read (done.length+i+1) = (done ++ layer)[done.length+i]? at stored
    rw [List.getElem?_eq_getElem inWritten] at stored
    simpa only [List.getElem_append_right (show done.length ≤ done.length+i by omega),Nat.add_sub_cancel_left]
      using stored
  · intro v distance
    obtain ⟨p,earliest,selected⟩ := source.route v distance
    obtain ⟨parent,level⟩ := original v distance
    exact ⟨p,earliest,routed_mode old s r p v (target+2) _ (nonroot p earliest.1) _ selected rfl rfl parent level⟩

end DynamicLexBFS.OrdinaryBFSDispatchEntry
