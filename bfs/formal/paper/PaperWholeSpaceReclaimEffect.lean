module
public import PaperWholeSpaceFieldSupport
public import PaperWholeSpaceReconstructFrame
public import PaperReclaimMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! LEX:lem:correction and S04.space. Reclamation can change only the
certificate's actual node/map columns and can only remove done keys.
The effect is on the records of the executed clients. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperLeafFringeMean PaperReclaimMeanBase PaperIndexedWordFrame PaperWholeSpaceFieldSupport

structure Effect (bits : Nat) (before beforeDone after afterDone : List Entry) : Prop where
  outside : Keeps (OffFields bits) before after
  done : afterDone.map Prod.fst ⊆ beforeDone.map Prod.fst

theorem effect_refl (bits : Nat) (records doneRecords : List Entry) :
    Effect bits records doneRecords records doneRecords :=
  ⟨keeps_refl _ _,fun _ h => h⟩

theorem effect_trans (bits : Nat) (a ad b bd c cd : List Entry)
    (first : Effect bits a ad b bd) (second : Effect bits b bd c cd) : Effect bits a ad c cd :=
  ⟨keeps_trans _ a b c first.outside second.outside,fun _ member => first.done (second.done member)⟩

theorem same_keys (a b : List Entry) (same : ∀ q,lookup b q=lookup a q) :
    b.map Prod.fst ⊆ a.map Prod.fst := by
  intro q present
  apply Classical.byContradiction
  intro absent
  exact (PaperRowLookup.none_iff b q).mp
    ((same q).trans ((PaperRowLookup.none_iff a q).mpr absent)) present

theorem transfer_effect {width : Nat} (seed : PaperAffineHash.Seed width) (store : Banks)
    (bits : Nat) (before beforeDone a ad b bd : List Entry)
    (first : PaperLinearDictionary.Model seed store.certificate a)
    (firstDone : PaperLinearDictionary.Model seed store.done ad)
    (second : PaperLinearDictionary.Model seed store.certificate b)
    (secondDone : PaperLinearDictionary.Model seed store.done bd)
    (effect : Effect bits before beforeDone a ad) : Effect bits before beforeDone b bd := by
  refine ⟨?_,?_⟩
  · intro q off
    exact (PaperWholeSpaceFringeReset.model_lookup seed store.certificate b a second first q).trans (effect.outside q off)
  · have support := same_keys ad bd
      (PaperWholeSpaceFringeReset.model_lookup seed store.done bd ad secondDone firstDone)
    exact fun _ found => effect.done (support found)

theorem erase_effect {width : Nat} (bits i : Nat) (data : Data Nat) (records doneRecords : List Entry)
    (cc dc : Cursor) (hw : 2*bits+3≤width) (size : 7<2^bits) (hi : i<2^bits)
    (hd : PaperCertificateWord.DataBound bits data) :
    Effect bits records doneRecords (meaning (eraseCertificate width bits i data) cc records).records
      (meaning (eraseDone width bits data) dc doneRecords).records := by
  let a := meaning (PaperCertificateWord.writeFrom width bits i none 7) cc records
  have hf := PaperCertificateWord.write_frame (width:=width) bits i none records cc hw (by omega) hi
    (by intro n he;cases he)
  have first := node_off_fields bits records a.records hf
  constructor
  · simp only [eraseCertificate,meaning_charge,meaning_bind]
    cases data with
    | done => exact first
    | branch => exact first
    | cell cell =>
      have last := write_map_off_fields (width:=width) bits cell none a.records a.cursor hw size
        hd.2.2.2.1 (by intro n he;cases he)
      exact keeps_trans _ records a.records _ first last
  · cases data with
    | cell => exact fun _ h => h
    | branch => exact fun _ h => h
    | done v time =>
      intro q present
      change q∈(dropRecords (PaperWordKeys.key width bits 3 0 v).val doneRecords).map Prod.fst at present
      obtain ⟨entry,found,rfl⟩ := List.mem_map.mp present
      exact List.mem_map.mpr ⟨entry,PaperHashHistory.drop_subset _ doneRecords found,rfl⟩

theorem erase_returns {width : Nat} (bits i : Nat) (data : Data Nat)
    (state : CertificateReclaim.Stores Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hi : i<2^bits) (hd : PaperCertificateWord.DataBound bits data)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (erase bits i data seed (old seed)).value) ∧
      Stable bits records doneRecords nr dr (CertificateReclaim.eraseRoot state i data) ∧
      Effect bits records doneRecords nr dr := by
  let p := eraseCertificate width bits i data
  let q := eraseDone width bits data
  let a := meaning p cc records
  let b := meaning q dc doneRecords
  have spec := erase_correct (width:=width) bits i data state records doneRecords cc dc hm hc hw size hi hd
  have ca : (meaning p cc records).calls≤8 := spec.certificate_calls
  have cb : (meaning q dc doneRecords).calls≤1 := spec.done_calls
  have la := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor) (by omega)
  have lb := PaperRequestMean.correct_mean (by omega : 2≤width) q (fun seed => (old seed).done)
    dc doneRecords (fun seed => (hold seed).done) (fun seed => (hold seed).done_cursor) (by omega)
  exact ⟨a.records,b.records,a.cursor,b.cursor,
    fun seed => ⟨(la.1 seed).1,(la.1 seed).2.2,(lb.1 seed).1,(lb.1 seed).2.2⟩,
    ⟨spec.represented,spec.heap_closed,spec.frame,spec.certificate_length,spec.done_length⟩,
    erase_effect (width:=width) bits i data records doneRecords cc dc hw size hi hd⟩

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
