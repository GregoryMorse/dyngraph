module
public import PaperVerifierNullable
public import PaperVerifierMapCheck

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRestWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierMapBasic

def check (width bits tag expectedOwner observedOwner bagOwner : Nat) (domain : List Nat) (rows : List (Nat × Option Nat)) : Program width Bool :=
  let encoded := PaperVerifierNullable.encode rows
  charge (encoded.words+64) (PaperVerifierMapCheck.check width bits tag expectedOwner observedOwner bagOwner domain encoded.value)

theorem check_correct {width : Nat} (bits tag expectedOwner observedOwner bagOwner : Nat)
    (domain : List Nat) (rows : List (Nat × Option Nat)) (records : List Entry) (c : Cursor) (expected : RawMapCheck.Index Nat (Option Nat))
    (he : Rep bits tag expectedOwner (fun q => q∈domain) records (PaperVerifierNullable.index expected))
    (hw : 2*bits+3≤width) (ht : tag<8) (her : expectedOwner<2^bits) (hor : observedOwner<2^bits) (hbr : bagOwner<2^bits)
    (heo : expectedOwner≠observedOwner) (heb : expectedOwner≠bagOwner) (hob : observedOwner≠bagOwner)
    (hd : ∀ q,q∈domain → q<2^bits)
    (hr : ∀ row,row∈rows → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits) (hlen : rows.length<2^bits) :
    let view := meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records
    view.answer=(PaperVerifierMaps.check domain expected rows).value ∧
      view.words≤2048*(rows.length+domain.length+1) ∧ view.calls≤8*(rows.length+domain.length+1) := by
  have hb := PaperVerifierNullable.rows_bound bits width rows (by omega) hr
  have hp := PaperVerifierMapCheck.check_correct bits tag expectedOwner observedOwner bagOwner domain (PaperVerifierNullable.rows rows) records c
    (PaperVerifierNullable.index expected) he hw ht her hor hbr heo heb hob hd hb (by rw [PaperVerifierNullable.rows_length];exact hlen)
  rw [PaperVerifierNullable.rows_length] at hp
  simp only [check,PaperVerifierNullable.encode_exact,meaning_charge]
  refine ⟨hp.1.trans (PaperVerifierNullable.check_transport domain expected rows),?_,hp.2.2⟩
  have h := hp.2.1
  change (meaning (PaperVerifierMapCheck.check width bits tag expectedOwner observedOwner bagOwner domain (PaperVerifierNullable.rows rows)) c records).words+
    (64*(rows.length+1)+64)≤2048*(rows.length+domain.length+1)
  omega

theorem check_mean {width : Nat} (bits tag expectedOwner observedOwner bagOwner : Nat)
    (domain : List Nat) (rows : List (Nat × Option Nat)) (records : List Entry) (c : Cursor) (expected : RawMapCheck.Index Nat (Option Nat))
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (he : Rep bits tag expectedOwner (fun q => q∈domain) records (PaperVerifierNullable.index expected))
    (hw : 2*bits+3≤width) (ht : tag<8) (her : expectedOwner<2^bits) (hor : observedOwner<2^bits) (hbr : bagOwner<2^bits)
    (heo : expectedOwner≠observedOwner) (heb : expectedOwner≠bagOwner) (hob : observedOwner≠bagOwner)
    (hd : ∀ q,q∈domain → q<2^bits)
    (hr : ∀ row,row∈rows → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits) (hlen : rows.length<2^bits)
    (hroom : records.length+8*(rows.length+domain.length+1)<2^(width-2)) :
    let p := check width bits tag expectedOwner observedOwner bagOwner domain rows
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperVerifierMaps.check domain expected rows).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4194304*(rows.length+domain.length+1)*PaperAffineHash.samples width := by
  have hp := check_correct bits tag expectedOwner observedOwner bagOwner domain rows records c expected he hw ht her hor hbr heo heb hob hd hr hlen
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits tag expectedOwner observedOwner bagOwner domain rows) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,(ht'.1 seed).2.1.trans hp.1⟩,?_⟩
  have hb : (meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records).words+
      262144*((meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records).calls+1)≤
      4194304*(rows.length+domain.length+1) := by
    have hwords := hp.2.1;have hcalls := hp.2.2;omega
  exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierRestWord
