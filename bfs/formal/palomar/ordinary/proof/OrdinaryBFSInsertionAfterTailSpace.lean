module
public import OrdinaryBFSInsertionRangeSpace
public import OrdinaryBFSRemainingLayer

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The remainder of the first sweep uses the corrected
post-relocation rows and cached counts. Instantiate the indexed owner
trace at every read of the retained parent interval. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionAfterTailSpace
open OrdinaryBFSInsertionRangeSpace OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedEmission OrdinaryBFSVirtualTreeStorage OrdinaryBFSState OrdinaryBFSInsertionWindow
open OrdinaryBFSAfterTailCut OrdinaryBFSRemainingLayer OrdinaryBFSRemainingParent OrdinaryBFSPostTailRows
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSFirstLayerMetric OrdinaryBFSRowCounts
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

theorem remaining_states (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (rows : ∀ v, (succ v).Nodup) (sizes : α → Nat) (x y : α) (target : Nat) (w : Window)
    (i fuel : Nat) (done : List α) (plain : OrdinaryBFSParentBody.State α)
    (counts : ∀ p, sizes p = (afterRows old x y p).length)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (cut : AtCut r old x y target w i done plain) (past : old.order.idxOf x < i)
    (parents : ∀ j, i ≤ j → j < i+fuel → j < old.order.length ∧ j < w.last ∧
      old.level (Relabel.position old.order r j) = old.level x)
    (s : IndexedBody α) (model : BodyMatch s plain) (sparse : TreeSupport r s.tree) :
    ∃ run, rangeIndexed succ r (target-1) false fuel i s sizes = some run ∧
      RangeStates succ r (target-1) vertices.length false fuel i s sizes run.body ∧ TreeSupport r run.body.tree := by
  induction fuel generalizing i done plain s with
  | zero =>
    exact ⟨empty s sizes 1,rfl,.stop (body_fits E r old valid w.write done vertices all s plain model cut.ready sparse),sparse⟩
  | succ fuel ih =>
    obtain ⟨inside,inParents,depth⟩ := parents i (Nat.le_refl _) (by omega)
    let owner := Relabel.position old.order r i
    let row := afterRows old x y owner
    have known : owner ∈ old.order := Relabel.position_mem old.order r i inside
    have rank : old.order.idxOf owner = i := ActualDistances.position_index old.order r valid.view.bfs.2.1 i inside
    have different : owner ≠ x := fun eq => by rw [eq] at rank; omega
    have atOwner : CoveredPlus old x y (old.order.idxOf owner) done := rank.symm ▸ cut.covered
    have active : owner ∈ done := (atOwner owner).mpr (Or.inr ⟨known,Or.inl (Nat.le_of_eq depth)⟩)
    have original : (fromState old w.write).index owner = some (i+1) := by
      simp [fromState,valid.index owner,known,rank]
    have firstRead : s.numbering.read (i+1) = some owner := by
      rw [model.numbering,cut.inverse _ (by omega)]
      exact ((base_inverse E r old valid w.write).1 owner _ original).2
    have missing : plain.queues.here owner = none := by simp [cut.here,OrdinaryBFSInsertionQueues.start,setRow,different]
    have noQueue : bucket plain.queues.here owner = [] := by simp [bucket,missing]
    have quiet : ∀ v ∈ row, plain.queues.monitor v = false := fun v child =>
      cut.quiet v (retained_level E r old valid x y owner v target plain begins depth
        ((later_mem E r old valid x y owner v different).mp child).1 cut.fields)
    have separate := (plus_step E r old valid x y owner done different known depth atOwner).1
    have distinct : (done ++ (row ++ bucket plain.queues.here owner)).Nodup := by
      rw [noQueue,List.append_nil]
      refine List.nodup_append.mpr ⟨cut.ready.written.unique,?_,?_⟩
      · simp only [row,later_row E r old valid x y owner different,valid.childLists]
        exact (valid.view.bfs.2.1.filter _).filter _
      · intro v prior q child same
        subst q
        exact separate v child prior
    have aligned := later_aligned E r old valid x y owner w.write done plain different known depth atOwner cut.ready.written
    have correct : Correct r plain.tree sizes := fun p => ⟨_,cut.rows p,counts p⟩
    have slot : target-1+1 = target := by have targetEq := (active_bounds old x y target begins).2.1; omega
    obtain ⟨run,reference,actual,ran,matched,_,supported,sizesSame,observed⟩ :=
      owner_fits succ r owner target false E old valid w.write done vertices all rows s plain model cut.ready sparse
        active row (cut.rows owner) sizes correct distinct aligned
    obtain ⟨first,firstRan,firstShape,ready,next,_,_⟩ :=
      dispatch E succ r old valid x y owner target w.write done plain depth known different cut.ready atOwner
        (cut.rows owner) (sizes owner) (counts owner) missing quiet
    have same := Option.some.inj (firstRan.symm.trans ran)
    subst first
    have advanced : AtCut r old x y target w (i+1) (done ++ row) reference.body.state := by
      rw [firstShape]
      refine ⟨firstShape ▸ ready,by simpa only [rank] using next,cut.fields,cut.quiet,cut.here,cut.rows,?_,?_⟩
      · intro j limited
        change (emit plain.numbering row).read j = _
        rw [emit_keeps_early plain.numbering row j (by have cursor := cut.cursor; omega)]
        exact cut.inverse j limited
      · change w.last < (emit plain.numbering row).next
        rw [emit_next]
        have cursor := cut.cursor
        omega
    obtain ⟨tail,tailRan,trace,kept⟩ := ih (i+1) (done ++ row) reference.body.state advanced (by omega)
      (fun j low high => parents j (by omega) (by omega)) run.body matched.model supported
    have sameSizes : run.sizes = sizes := sizesSame
    have call : rangeIndexed succ r (target-1) false fuel (i+1) run.body run.sizes = some tail := by
      rw [sameSizes]
      exact tailRan
    have step : OwnerFits succ r owner (target-1+1) vertices.length false s sizes run := by rw [slot]; exact observed
    have generic : parentIndexed succ r owner (target-1+1) false s sizes (sizes owner) = some run := by
      rw [slot]
      exact actual
    have rest : RangeStates succ r (target-1) vertices.length false fuel (i+1) run.body run.sizes tail.body := by
      rw [sameSizes]
      exact trace
    exact ⟨joinRuns run tail 8,by simp [rangeIndexed,firstRead,generic,call],.visit firstRead generic step rest,kept⟩

end DynamicLexBFS.OrdinaryBFSInsertionAfterTailSpace
