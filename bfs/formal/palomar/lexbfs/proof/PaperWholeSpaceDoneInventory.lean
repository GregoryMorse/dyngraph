module
public import PaperWholeSpaceStoredStep

@[expose] public section

/-! S04.space. The done bank has one packed row, indexed by the vertex that
the stored pop actually completes. A key in this bank names a real done leaf,
so the registered vertex universe bounds its entire resident entry count. -/
namespace DynamicLexBFS.PaperWholeSpaceDoneInventory
open History CertificateHeap PaperHashBuckets PaperWordKeys PaperLinearCursor
open PaperHashChain (putRecords)
open PaperBankProgram

def DoneKey (bits q : Nat) : Prop :=
  ∃ v,v<2^bits ∧ q=pack bits 3 0 v

def OnlyDone (bits : Nat) (records : List Entry) : Prop :=
  ∀ q ∈ records.map Prod.fst, DoneKey bits q

theorem empty (bits : Nat) : OnlyDone bits [] := by simp [OnlyDone]

theorem write_only {width : Nat} (bits v target : Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+2≤width) (hv : v<2^bits) (only : OnlyDone bits records) :
    OnlyDone bits (PaperRequestProgram.meaning (PaperFringeMean.put width bits v target) c records).records := by
  let k := key width bits 3 0 v
  have keyValue : k.val=pack bits 3 0 v :=
    key_value width 2 bits 3 0 v (by decide) (Nat.two_pow_pos bits) hv hw
  intro q present
  change q ∈ (putRecords k.val (PaperHashWords.word width target).val records).map Prod.fst at present
  rw [putRecords,List.map_cons] at present
  rcases List.mem_cons.mp present with he | old
  · exact ⟨v,hv,he.trans keyValue⟩
  · obtain ⟨entry,mapped,rfl⟩ := List.mem_map.mp old
    exact only _ (List.mem_map.mpr ⟨entry,PaperHashHistory.drop_subset k.val records mapped,rfl⟩)

theorem stored_pop_only {width : Nat} (bits next slot source v time : Nat) (records : Records) (cursors : Cursors)
    (hw : 2*bits+2≤width) (hv : v<2^bits) (only : OnlyDone bits (records .done)) :
    OnlyDone bits ((meaning (PaperWholeSpaceStoredStep.pop width bits next slot source v time) records cursors).records .done) := by
  let a := meaning (lift .certificate (PaperCellMapWord.read width bits source)) records cursors
  let b := meaning (lift .certificate (PaperWholeSpaceInstalled.pop width bits next slot source v time)) a.records a.cursors
  let c := meaning (lift .certificate (PaperMemberWordEmpty.program width bits source)) b.records b.cursors
  have notCert : Bank.done ≠ .certificate := by decide
  have same : c.records .done=records .done := by
    simp only [c,b,a,meaning_lift,put,ite_eq_right notCert]
  have checked := write_only (width:=width) bits v
    (CertificateLeafMap.poppedHandle (a.answer.getD 0) next c.answer) (c.records .done) (c.cursors .done)
    hw hv (by rw [same]; exact only)
  simpa only [PaperWholeSpaceStoredStep.pop,meaning_charge,meaning_bind,meaning_lift,meaning,put,ite_true,a,b,c]
    using checked

theorem stored_advance_only {width : Nat} (bits next slot source v time : Nat) (records : Records) (cursors : Cursors)
    (outgoing : PaperRowWordModel.Native) (hw : 2*bits+2≤width) (hv : v<2^bits)
    (only : OnlyDone bits (records .done)) :
    OnlyDone bits ((meaning (PaperWholeSpaceStoredStep.advance width bits next slot source v time outgoing)
      records cursors).records .done) := by
  have notCert : Bank.done ≠ .certificate := by decide
  have notOut : Bank.done ≠ .outgoing := by decide
  simpa only [PaperWholeSpaceStoredStep.advance,PaperStoredSearchRead.read,
    meaning_charge,meaning_bind,meaning_lift,put,ite_eq_right notCert,ite_eq_right notOut]
    using stored_pop_only (width:=width) bits next slot source v time records cursors hw hv only

theorem bank_bound {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (done : CertificateLeafMap.Map Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (word : PaperPositionWordModel.Rep bits records done)
    (shapeRep : CertificateLeafMap.Rep done shape)
    (registered : History.vertices (interpret cells shape) ⊆ vertices)
    (wf : PaperHashHistory.WellFormed width records) (only : OnlyDone bits records) :
    records.length ≤ vertices.length := by
  have support : records.map Prod.fst ⊆ vertices.map (pack bits 3 0) := by
    intro q present
    obtain ⟨v,hv,rfl⟩ := only q present
    have occupied : lookup records (pack bits 3 0 v) ≠ none :=
      fun h => (PaperRowLookup.none_iff records _).mp h present
    cases value : done v with
    | none => exact (occupied ((word v hv).trans value)).elim
    | some target =>
      have location := (shapeRep v target).mp value
      exact List.mem_map.mpr ⟨v,registered (CertificateLeafMap.row_vertex cells shape v target location),rfl⟩
  simpa only [List.length_map] using List.Nodup.length_le_of_subset wf.1 support

end DynamicLexBFS.PaperWholeSpaceDoneInventory
