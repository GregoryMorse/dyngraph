module
public import OrdinaryBFSInsertionRangeSpace
public import OrdinaryBFSSecondBeforeHead

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Follow the second sweep's actual owner range before the
distinguished head. The already checked next numbering certifies
alignment whenever the indexed owner takes its fast branch. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionBeforeHeadSpace
open OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionEmissionSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSRemainingLayer OrdinaryBFSSecondFrontier
open OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveParent
open OrdinaryBFSSecondBeforeHead OrdinaryBFSInsertionQueues OrdinaryBFSPostTailRows OrdinaryBFSSecondWindow
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

theorem prefix_states (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (x y : α) (target : Nat) (w : Window) (done prior : List α)
    (first s : OrdinaryBFSParentBody.State α) (i fuel : Nat) (sizes : α → Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done first)
    (frontier : InitialRows (Dynamic.update true E x y) r old x y target done (rotateState first))
    (order : ∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
      old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q)
    (earliestHead : ∀ p ∈ prior, y ∈ old.order → old.level y = target → old.order.idxOf p < old.order.idxOf y)
    (headIndex : done.idxOf y = prior.length) (priorShape : prior = done.take prior.length)
    (beforeHead : w.last+i+fuel ≤ done.idxOf y) (tree : s.tree = first.tree)
    (queues : s.queues = (rotateState first).queues)
    (stored : ∀ p, sizes p = (afterRows old x y p).length)
    (ready : Ready r (fromState old w.write) (done ++ seenRows r old x y done w.last i) s)
    (idx : IndexedBody α) (model : BodyMatch idx s) (sparse : TreeSupport r idx.tree) :
    ∃ run, rangeIndexed succ r target false fuel (w.last+i) idx sizes = some run ∧
      RangeStates succ r target vertices.length false fuel (w.last+i) idx sizes run.body ∧
      TreeSupport r run.body.tree := by
  induction fuel generalizing i s idx with
  | zero =>
    exact ⟨empty idx sizes 1,rfl,.stop (body_fits E r old valid w.write _ vertices all idx s model ready sparse),sparse⟩
  | succ fuel ih =>
    let j := w.last+i
    let p := Relabel.position done r j
    let row := afterRows old x y p
    let written := done ++ seenRows r old x y done w.last i
    obtain ⟨out,lookup,executed,nextTree,nextQueues,nextReady,_,_,_,_⟩ :=
      step E succ r old valid x y target w done prior first s i sizes begins read cut frontier order
        earliestHead headIndex priorShape (by omega) tree queues stored ready
    have within : j < done.length := by have upper := List.idxOf_le_length (a := y) (l := done); dsimp [j]; omega
    have member : p ∈ done := Relabel.position_mem done r j within
    have rank : done.idxOf p = j := ActualDistances.position_index done r cut.ready.written.unique j within
    have different : p ≠ y := by intro equal; rw [equal] at rank; dsimp [j] at rank; omega
    have physical : ChildRow r s.tree p row := tree.symm ▸ cut.rows p
    have correct : Correct r s.tree sizes := fun v => ⟨_,tree.symm ▸ cut.rows v,stored v⟩
    have missing : s.queues.here p = none := by rw [queues]; exact frontier.emptyOthers p different
    have noBucket : bucket s.queues.here p = [] := by simp [bucket,missing]
    have after : Ready r (fromState old w.write) (written ++ row) out.body.state := by
      simpa only [seenRows,List.append_assoc,written,j,p,row] using nextReady
    have align : fast s p row → Aligned s.numbering row := by
      intro guard k v atRow
      have fastGuard := (live_fast_iff r s p row (sizes p) physical (stored p)).mpr guard
      have shape : out = ⟨⟨{s with numbering := advance s.numbering (sizes p)},0,0,0⟩,guardReads s p (sizes p)⟩ := by
        have actual : runLiveParent succ r p (target+1) s (sizes p) = some out := executed
        simpa only [runLiveParent,ite_eq_left fastGuard,Option.some.injEq] using actual.symm
      have next : s.numbering.next = written.length+1 := ready.written.next
      have slot : written.length+k+1 = s.numbering.next+k := by omega
      have here : (written ++ row)[written.length+k]? = some v := by
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact atRow
      have inside : written.length+k < (written ++ row).length := by
        have found := (List.getElem?_eq_some_iff.mp atRow).1
        simp only [List.length_append]
        omega
      have forward := after.written.indexDone _ v here
      have backward := (after.written.readDone _ inside).trans here
      rw [slot,shape] at forward backward
      exact ⟨forward,backward⟩
    have distinct : (written ++ (row ++ bucket s.queues.here p)).Nodup := by
      rw [noBucket,List.append_nil]
      exact after.written.unique
    obtain ⟨run,other,actual,plain,related,_,supported,counts,observed⟩ :=
      owner_fits succ r p (target+1) false E old valid w.write written vertices all rows idx s model ready sparse
        (List.mem_append_left _ member) row physical sizes correct distinct align
    have equal : other = out := Option.some.inj (plain.symm.trans executed)
    subst other
    have readOwner : idx.numbering.read (w.last+i+1) = some p := by rw [model.numbering]; exact lookup
    obtain ⟨tail,tailRan,trace,kept⟩ := ih (i := i+1) (s := out.body.state) (by omega) nextTree nextQueues nextReady
      run.body related.model supported
    have sameSizes : run.sizes = sizes := counts
    have nextSlot : w.last+(i+1) = w.last+i+1 := by omega
    rw [nextSlot,←sameSizes] at tailRan trace
    exact ⟨joinRuns run tail 8,by simp [rangeIndexed,readOwner,actual,tailRan],.visit readOwner actual observed trace,kept⟩

end DynamicLexBFS.OrdinaryBFSInsertionBeforeHeadSpace
