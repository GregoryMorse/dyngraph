module
public import PaperWholeSpaceSweepLoop

@[expose] public section

/-! At a completed split, the real suffix uses the prefix's registers,
records and cursor. Count the two resident families at that boundary. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem prefix_continuation {width : Nat} (bits : Nat) (left right : List (Nat × List Nat))
    (pivot time next slot : Nat) (records : List Entry) (c : Cursor) :
    let first := meaning (loop width bits left pivot time next slot) c records
    let later := meaning (loop width bits right pivot time first.answer.1 first.answer.2) first.cursor first.records
    let whole := meaning (loop width bits (left++right) pivot time next slot) c records
    whole.answer=later.answer ∧ whole.records=later.records ∧ whole.cursor=later.cursor := by
  induction left generalizing next slot records c with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons group left ih =>
    rcases group with ⟨source,hits⟩
    let first := meaning (PaperWholeSpaceInstalled.split width bits next slot source hits pivot time) c records
    have tail := ih first.answer.1 first.answer.2 first.records first.cursor
    simpa only [List.cons_append,loop,meaning_charge,meaning_bind] using tail

theorem prefix_core_bound {width : Nat} (bits : Nat) (left right : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (hgroups : CertificateSweep.Matches cells (left++right) A) (unique : ((left++right).map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state) (wf : PaperHashHistory.WellFormed width records)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g ∈ left++right, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*(left++right).length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+(left++right).length+1)) :
    let client := loop width bits left pivot time state.certificate.next state.nextSlot
    let first := meaning client c records
    let counted := (first.records.map Prod.fst).filter
      (fun q => @decide (PaperWholeSpaceCoreInventory.Counted bits q) (Classical.propDecidable _))
    counted.length ≤ 10*(CertificateFootprint.allocated (result left pivot time state).certificate).length+2 := by
  let client := loop width bits left pivot time state.certificate.next state.nextSlot
  have ids : (left.map Prod.fst).Nodup := by
    rw [List.map_append] at unique
    exact (List.nodup_append.mp unique).1
  have leftBound : left.length ≤ (left++right).length := by simp
  obtain ⟨outOrder,outShape,ok,semantic,owned,legal,_,_,_⟩ := loop_correct (width:=width) bits left pivot time
    records state c cells order shape A model (fun g h => hgroups g (List.mem_append_left _ h)) ids
    hm hc ho hu hw hsize (fun g h => hg g (List.mem_append_left _ h)) hpivot htime (by omega)
    (PaperMachineWordLoop.cell_mono bits _ _ (by omega) hslot)
  have wf' := meaning_wellFormed client c records wf
  exact PaperWholeSpaceCoreInventory.core_records_bound bits _ _ _ outOrder outShape
    semantic ok.represented wf' legal owned

end DynamicLexBFS.PaperWholeSpaceSweep
