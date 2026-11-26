module
public import CertificateSweep

@[expose] public section


/-! The mapped pop locates its persistent leaf, edits partition and
certificate, and updates the live-cell map. The ghost context is derived
from the old map and never supplied to or searched by the program. -/
namespace DynamicLexBFS.CertificateMachinePop
open History CertificateHeap CertificateContext CertificateMachine
variable {α : Type} [DecidableEq α]

def pop (state : State α) (source : Nat) (v : α) (time : Nat) : State α × Nat :=
  let target := (state.cellNode source).getD 0
  let removed := IndexedFront.pop state.partition
  let empty := IndexedCells.emptyCell removed.2.1.members source
  let recorded := CertificatePop.record state.certificate target source v time empty
  (⟨removed.2.1,recorded.1,
    CertificateCellMap.popMap state.cellNode source state.certificate.next empty,state.nextSlot⟩,
    removed.2.2+recorded.2+5)

theorem pop_projection (state : State α) (source : Nat) (v : α) (time : Nat) :
    (pop state source v time).1.partition = (IndexedFront.pop state.partition).2.1 ∧
      (pop state source v time).1.nextSlot = state.nextSlot := by
  exact ⟨rfl,rfl⟩

theorem pop_flag (partition : IndexedRefinement.State α) (cells : Nat → List α)
    (source : Nat) (cs : List Nat) (v : α) (vs : List α)
    (hp : IndexedRefinement.Valid partition cells (source :: cs)) (hc : cells source = v :: vs) :
    IndexedCells.emptyCell (IndexedFront.pop partition).2.1.members source = vs.isEmpty := by
  have hremoved := IndexedFront.pop_front_correct_cost partition cells source cs v vs hp hc
  have hflag := IndexedCells.empty_cell_iff (IndexedFront.pop partition).2.1.members
    (IndexedOwners.eraseMembers cells source v) hremoved.2.1.members source
  have hmembers : IndexedOwners.eraseMembers cells source v source = vs := by
    simp [IndexedOwners.eraseMembers,hc]
  rw [hmembers] at hflag
  cases vs with
  | nil => exact hflag.mpr rfl
  | cons w ws =>
    apply Bool.eq_false_iff.mpr
    intro htrue
    have impossible := hflag.mp htrue
    contradiction

omit [DecidableEq α] in
theorem pop_other_slot (ctx : Context α) (target source next : Nat) (v : α) (time : Nat)
    (empty : Bool) (c : Nat) (hc : c ∈ slots (plug ctx (.cell target source))) (hne : c ≠ source) :
    c ∈ slots (plug ctx (CertificatePop.popShape target source next v time empty)) := by
  rw [mem_slots_plug] at hc ⊢
  rcases hc with ho | hs
  · exact Or.inl ho
  · exact False.elim (hne (List.mem_singleton.mp hs))

theorem pop_correct_cost (state : State α) (cells : Nat → List α) (source : Nat) (cs : List Nat)
    (shape : Shape α) (v : α) (vs : List α) (time : Nat)
    (hm : Model state cells (source :: cs) shape) (hc : cells source = v :: vs) :
    ∃ target ctx, state.cellNode source = some target ∧ shape = plug ctx (.cell target source) ∧
      Model (pop state source v time).1 (IndexedOwners.eraseMembers cells source v)
        (IndexedFront.afterOrder source cs vs)
        (plug ctx (CertificatePop.popShape target source state.certificate.next v time vs.isEmpty)) ∧
      interpret (IndexedOwners.eraseMembers cells source v)
        (plug ctx (CertificatePop.popShape target source state.certificate.next v time vs.isEmpty)) =
        History.pop v time (interpret cells shape) ∧
      (pop state source v time).2 ≤ 30 := by
  obtain ⟨target,ctx,hlookup,hshape⟩ := CertificateCellMap.lookup_context state.cellNode shape source
    hm.cellMap (hm.active source (by simp))
  subst shape
  have hlocal := CertificatePop.pop_correct_cost state.partition state.certificate cells ctx target source cs
    v vs time hm.partition hc hm.certificate hm.slotsUnique hm.verticesUnique
  have hflag := pop_flag state.partition cells source cs v vs hm.partition hc
  have hhistory := hlocal.2.2.2.1
  have hvertices : (vertices (interpret (IndexedOwners.eraseMembers cells source v)
      (plug ctx (CertificatePop.popShape target source state.certificate.next v time vs.isEmpty)))).Nodup := by
    rw [hhistory]
    exact (History.pop_vertices v time _).symm.nodup hm.verticesUnique
  have hmodel : Model (pop state source v time).1 (IndexedOwners.eraseMembers cells source v)
      (IndexedFront.afterOrder source cs vs)
      (plug ctx (CertificatePop.popShape target source state.certificate.next v time vs.isEmpty)) := by
    simp only [pop,hlookup,Option.getD_some,hflag]
    refine ⟨hlocal.1,?_,?_,?_,hlocal.2.2.1,hvertices,hm.positive,?_,?_⟩
    · simpa only [CertificatePop.pop,hflag] using hlocal.2.1
    · exact CertificateFootprint.record_pop_exact state.certificate ctx target source v time vs.isEmpty
        hm.certificate hm.footprint
    · exact CertificateCellMap.pop_rep state.cellNode ctx target source state.certificate.next v time vs.isEmpty
        hm.cellMap hm.slotsUnique
    · exact CertificateCellMap.pop_bound ctx target source state.nextSlot state.certificate.next v time vs.isEmpty
        hm.slotBound
    · intro c hmem
      by_cases hcs : c = source
      · subst c
        have hnon := (hlocal.1.live source).mpr hmem
        have hvs : vs ≠ [] := by simpa [IndexedOwners.eraseMembers,hc] using hnon
        have he : vs.isEmpty = false := by cases vs <;> simp_all
        apply (mem_slots_plug ctx _ source).mpr
        exact Or.inr (by simp [CertificatePop.popShape,he,CertificateRecord.forkShape,
          CertificateRecord.childShape,slots])
      · have hold := IndexedFront.after_order_subset source cs vs c hmem
        exact pop_other_slot ctx target source state.certificate.next v time vs.isEmpty c (hm.active c hold) hcs
  refine ⟨target,ctx,hlookup,rfl,hmodel,hhistory,?_⟩
  have hcost := hlocal.2.2.2.2
  simp only [CertificatePop.pop,hflag] at hcost
  simp only [pop,hlookup,Option.getD_some,hflag]
  omega

end DynamicLexBFS.CertificateMachinePop
