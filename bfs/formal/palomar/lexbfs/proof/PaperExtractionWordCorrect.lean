module
public import PaperExtractionWordRead

@[expose] public section

/-! Mathematical certificate extraction, not a host-language execution claim.
The source shape/root/fuel invariant supplies correctness and linear visits;
encoded cell bounds are derived from that actual invariant, not assumed.
The finite-word representation hypotheses have the same local scope as the
accepted initialized search. Global storage/domain instantiation stays open. -/
namespace DynamicLexBFS.PaperExtractionWordCorrect
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperMachineWord

theorem extract_correct {width : Nat} (bits fuel memberFuel : Nat) (records : List Entry)
    (state : StoredMachine.State Nat) (seen : List Nat) (h : Tree Nat) (c : Cursor)
    (hm : StoredMachine.Model state seen h) (hroot : RootHeader.Safe state.base.certificate 1)
    (hf : Size.nodes h≤fuel) (hv : (vertices h).length≤memberFuel)
    (hr : Rep bits records state.base) (hc : Closed bits state.base)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) :
    let view := meaning (PaperExtractionWordRead.extract width bits fuel memberFuel) c records
    ∃ out,view.answer=some out ∧ Equiv out h ∧ view.records=records ∧
      view.words≤524288*(Size.nodes h+(vertices h).length+1) ∧
      view.calls≤8192*(Size.nodes h+(vertices h).length+1) := by
  have hcell := PaperExtractionWordDomain.stored_model_cells bits state seen h hm hc
  have hp := PaperExtractionWordRead.extract_meaning bits fuel memberFuel records state c hr hc hw hsize hcell
  have hb := PaperExtractionWordRead.extract_complete_units bits fuel memberFuel records state c hr hc hw hsize hcell
  have hn := PaperRecordingExtract.extract_refines state fuel memberFuel
  obtain ⟨out,he,heq,hcost⟩ := StoredReadModel.extract_correct_cost state seen h fuel memberFuel hm hroot hf hv
  refine ⟨out,hp.1.trans (hn.1.trans he),heq,hp.2.1,?_,?_⟩
  · have hw' := hb.1;have hc' := hn.2;omega
  · have hw' := hb.2;have hc' := hn.2;omega

theorem extract_mean {width : Nat} (bits fuel memberFuel : Nat) (records : List Entry)
    (state : StoredMachine.State Nat) (seen : List Nat) (h : Tree Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records)
    (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : StoredMachine.Model state seen h) (hroot : RootHeader.Safe state.base.certificate 1)
    (hf : Size.nodes h≤fuel) (hv : (vertices h).length≤memberFuel)
    (hr : Rep bits records state.base) (hc : Closed bits state.base)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hroom : records.length+8192*(Size.nodes h+(vertices h).length+1)<2^(width-2)) :
    let p := PaperExtractionWordRead.extract width bits fuel memberFuel
    ∃ out,Equiv out h ∧
      (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 records ∧
        (run seed p (old seed)).value.1=some out) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4294967296*(Size.nodes h+(vertices h).length+1)*PaperAffineHash.samples width := by
  obtain ⟨out,ha,he,hr',hwords,hcalls⟩ := extract_correct bits fuel memberFuel records state seen h c hm hroot hf hv hr hc hw hsize
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (PaperExtractionWordRead.extract width bits fuel memberFuel) old c records hdict hcursor (by omega)
  refine ⟨out,he,fun seed => ⟨?_,?_⟩,?_⟩
  · rw [← hr'];exact (ht.1 seed).1
  · exact (ht.1 seed).2.1.trans ha
  · have hb : (meaning (PaperExtractionWordRead.extract width bits fuel memberFuel) c records).words+
        262144*((meaning (PaperExtractionWordRead.extract width bits fuel memberFuel) c records).calls+1)≤
        4294967296*(Size.nodes h+(vertices h).length+1) := by omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperExtractionWordCorrect
