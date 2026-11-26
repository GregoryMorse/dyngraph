module
public import PaperVerifierPopulateInit
public import PaperVerifierMapFrames
public import PaperVerifierRestWord
public import PaperVerifierIdentityWord
public import PaperVerifierCacheSource

@[expose] public section

/-! The complete cache validator, as one actual request program. Expected
maps are constructed; nulls, key multiplicities and residue are all checked. -/
namespace DynamicLexBFS.PaperVerifierCacheWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierPopulateModel

def volume (V order : List Nat) (h : CandidateTree.View Nat) (leaf : List (Nat × Nat))
    (rest : List (Nat × Option Nat)) (residue : List Nat) : Nat :=
  TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+leaf.length+rest.length+residue.length+1

def check (width bits tag : Nat) (V order : List Nat) (h : CandidateTree.View Nat) (leaf : List (Nat × Nat))
    (rest : List (Nat × Option Nat)) (residue : List Nat) : Program width Bool :=
  let remaining := PaperVerifierCandidate.residualFrom h []
  charge (remaining.words+64) (bind (PaperVerifierIdentityWord.check width bits tag 0 h) (fun idOK =>
    bind (PaperVerifierPopulateInit.build width bits tag 1 2 V order h) (fun _ =>
      bind (PaperVerifierMapCheck.check width bits tag 1 3 0 V leaf) (fun leafOK =>
        bind (PaperVerifierRestWord.check width bits tag 2 4 0 order rest) (fun restOK =>
          bind (PaperVerifierWordBag.check width bits tag 0 residue remaining.value) (fun residueOK =>
            .halt (idOK && leafOK && restOK && residueOK) 0))))))

theorem check_correct {width : Nat} (bits tag : Nat) (V order : List Nat) (h : CandidateTree.View Nat)
    (leaf : List (Nat × Nat)) (rest : List (Nat × Option Nat)) (residue : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hbits : 3≤bits) (ht : tag<8) (hf : Fits bits h)
    (hv : ∀ q,q∈V → q<2^bits) (ho : ∀ q,q∈order → q<2^bits)
    (hl : ∀ row,row∈leaf → row.1<2^bits ∧ row.2<2^width)
    (hr : ∀ row,row∈rest → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits)
    (hc : ∀ q,q∈residue → q<2^bits)
    (hsize : 2*TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+leaf.length+rest.length+residue.length+1<2^bits) :
    let view := meaning (check width bits tag V order h leaf rest residue) c records
    view.answer=(PaperVerifierCandidate.validate V order h leaf rest residue).value ∧
      view.words≤16384*volume V order h leaf rest residue ∧ view.calls≤64*volume V order h leaf rest residue := by
  have howners : 8≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) hbits
  have hpay := StoredSize.payload_bound (CandidateTree.forget h)
  let first := meaning (PaperVerifierIdentityWord.check width bits tag 0 h) c records
  let second := meaning (PaperVerifierPopulateInit.build width bits tag 1 2 V order h) first.cursor first.records
  let third := meaning (PaperVerifierMapCheck.check width bits tag 1 3 0 V leaf) second.cursor second.records
  let fourth := meaning (PaperVerifierRestWord.check width bits tag 2 4 0 order rest) third.cursor third.records
  let remaining := PaperVerifierCandidate.residualFrom h []
  let fifth := meaning (PaperVerifierWordBag.check width bits tag 0 residue remaining.value) fourth.cursor fourth.records
  let expected := (PaperVerifierCandidate.populate CandidatePopulate.empty h).value
  have hi := PaperVerifierIdentityWord.check_correct bits tag 0 h records c hw ht (by omega)
    (PaperVerifierCacheSource.ids_bound bits h hf) (by omega)
  have hp := PaperVerifierPopulateInit.build_correct bits tag 1 2 V order h first.records first.cursor hw ht (by omega) (by omega) (by decide) hv ho hf
  have hleaf := PaperVerifierMapCheck.check_correct bits tag 1 3 0 V leaf second.records second.cursor expected.leaf hp.1.1
    hw ht (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hv hl (by omega)
  have hrestFrame := PaperVerifierMapFrames.check_frame bits tag 1 3 0 2 V leaf (fun q => q∈order)
    (PaperVerifierNullable.index expected.rest) second.records second.cursor hp.1.2 hw ht (by omega) (by omega) (by omega)
    (by decide) (by decide) hv (fun row hrow => (hl row hrow).1) ho
  have hrest := PaperVerifierRestWord.check_correct bits tag 2 4 0 order rest third.records third.cursor expected.rest hrestFrame
    hw ht (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) ho hr (by omega)
  have hresValue : remaining.value=CandidateCollect.residual h := PaperVerifierCacheSource.residual_value h
  have hresBound : ∀ q,q∈remaining.value → q<2^bits := by rw [hresValue];exact PaperVerifierCacheSource.residual_bound bits h hf
  have hresLen : remaining.value.length≤2*TreeCompare.weight (CandidateTree.forget h) := by
    rw [hresValue];have hm := CandidateCollect.residual_length h;omega
  have hb := PaperVerifierWordBag.check_meaning bits tag 0 residue remaining.value fourth.records fourth.cursor hw ht (by omega) hc hresBound (by omega)
  have hremaining := (PaperVerifierCandidate.residual_refines h []).2
  unfold PaperVerifierMeter.units at hremaining
  have hrequests := PaperVerifierCacheSource.residual_requests h []
  rw [hrequests,Nat.add_zero] at hremaining
  simp only [check,meaning_charge,meaning_bind,meaning]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierCacheSource.validate_value]
    change (first.answer && third.answer && fourth.answer && fifth.answer)=_
    rw [hi.1,hleaf.1,hrest.1,hb.1]
  · change first.words+(second.words+(third.words+(fourth.words+(fifth.words+0))))+(remaining.words+64)≤16384*volume V order h leaf rest residue
    have h1 : first.words≤2048*(TreeCompare.weight (CandidateTree.forget h)+1) := hi.2.1
    have h2 : second.words≤1024*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1) := hp.2.1
    have h3 : third.words≤1024*(leaf.length+V.length+1) := hleaf.2.1
    have h4 : fourth.words≤2048*(rest.length+order.length+1) := hrest.2.1
    have h5 : fifth.words≤512*(residue.length+remaining.value.length+1) := hb.2.1
    have h6 : remaining.words≤256*TreeCompare.weight (CandidateTree.forget h) := hremaining
    unfold volume;omega
  · change first.calls+(second.calls+(third.calls+(fourth.calls+(fifth.calls+0))))≤64*volume V order h leaf rest residue
    have h1 : first.calls≤8*(TreeCompare.weight (CandidateTree.forget h)+1) := hi.2.2
    have h2 : second.calls≤4*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1) := hp.2.2
    have h3 : third.calls≤8*(leaf.length+V.length+1) := hleaf.2.2
    have h4 : fourth.calls≤8*(rest.length+order.length+1) := hrest.2.2
    have h5 : fifth.calls≤4*(residue.length+remaining.value.length+1) := hb.2.2
    unfold volume;omega

theorem check_mean {width : Nat} (bits tag : Nat) (V order : List Nat) (h : CandidateTree.View Nat)
    (leaf : List (Nat × Nat)) (rest : List (Nat × Option Nat)) (residue : List Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+3≤width) (hbits : 3≤bits) (ht : tag<8) (hf : Fits bits h)
    (hv : ∀ q,q∈V → q<2^bits) (ho : ∀ q,q∈order → q<2^bits)
    (hl : ∀ row,row∈leaf → row.1<2^bits ∧ row.2<2^width)
    (hr : ∀ row,row∈rest → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits) (hc : ∀ q,q∈residue → q<2^bits)
    (hsize : 2*TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+leaf.length+rest.length+residue.length+1<2^bits)
    (hroom : records.length+64*volume V order h leaf rest residue<2^(width-2)) :
    let p := check width bits tag V order h leaf rest residue
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperVerifierCandidate.validate V order h leaf rest residue).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        33554432*volume V order h leaf rest residue*PaperAffineHash.samples width := by
  have hp := check_correct bits tag V order h leaf rest residue records c hw hbits ht hf hv ho hl hr hc hsize
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits tag V order h leaf rest residue) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,(ht'.1 seed).2.1.trans hp.1⟩,?_⟩
  have hn : 1≤volume V order h leaf rest residue := by unfold volume;omega
  have hb : (meaning (check width bits tag V order h leaf rest residue) c records).words+
      262144*((meaning (check width bits tag V order h leaf rest residue) c records).calls+1)≤
      33554432*volume V order h leaf rest residue := by
    have hwords := hp.2.1;have hcalls := hp.2.2;omega
  exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierCacheWord
