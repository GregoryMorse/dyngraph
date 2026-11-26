module
public import PaperVerifierIdentityScan
public import PaperVerifierWordBuild
public import PaperVerifierWordReset
public import PaperVerifierCountFrames

@[expose] public section

namespace DynamicLexBFS.PaperVerifierIdentityWord
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierWriteScope

def checkList (width bits tag owner : Nat) (L : List Nat) : Program width Bool :=
  charge 64 (bind (PaperVerifierWordReset.reset width bits tag owner L) (fun _ =>
    bind (PaperVerifierWordBuild.build width bits tag owner L) (fun _ =>
      PaperVerifierIdentityScan.scan width bits tag owner L)))

theorem list_correct {width : Nat} (bits tag owner : Nat) (L : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hl : ∀ q,q∈L → q<2^bits) (hlen : L.length<2^bits) :
    let view := meaning (checkList width bits tag owner L) c records
    view.answer=(PaperVerifierCandidate.scan (PaperVerifierCompare.build L).value L).value ∧
      view.words≤512*(L.length+1) ∧ view.calls≤4*(L.length+1) := by
  let first := meaning (PaperVerifierWordReset.reset width bits tag owner L) c records
  let second := meaning (PaperVerifierWordBuild.build width bits tag owner L) first.cursor first.records
  let last := meaning (PaperVerifierIdentityScan.scan width bits tag owner L) second.cursor second.records
  have hr := PaperVerifierWordReset.reset_correct bits tag owner L records c hw ht ho hl
  have hz : Counts bits tag owner (fun q => q∈L) first.records (fun _ => 0) := by
    intro q hq
    rw [hr.2 q (hl q hq),ite_eq_left hq]
  have hb := PaperVerifierWordBuild.build_correct bits tag owner (fun q => q∈L) L first.records first.cursor hw ht ho hl (fun q hq => hq) hz hlen
  have hs := PaperVerifierIdentityScan.scan_correct bits tag owner (fun q => q∈L) L (PaperVerifierCompare.build L).value second.records second.cursor
    hb.2.1 hw ht ho hl (fun q hq => hq)
  simp only [checkList,meaning_charge,meaning_bind]
  refine ⟨hs.1,?_,?_⟩
  · change first.words+(second.words+last.words)+64≤512*(L.length+1)
    have h1 : first.words=64*(L.length+1) := hr.1.1
    have h2 : second.words=192*L.length+64 := hb.2.2.1
    have h3 : last.words≤128*L.length+64 := hs.2.2.1
    omega
  · change first.calls+(second.calls+last.calls)≤4*(L.length+1)
    have h1 : first.calls=L.length := hr.1.2
    have h2 : second.calls=2*L.length := hb.2.2.2
    have h3 : last.calls≤L.length := hs.2.2.2
    omega

theorem list_characterization {width : Nat} (bits tag owner : Nat) (L : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hl : ∀ q,q∈L → q<2^bits) (hlen : L.length<2^bits) :
    (meaning (checkList width bits tag owner L) c records).answer=true ↔ L.Nodup ∧ 0∉L := by
  rw [(list_correct bits tag owner L records c hw ht ho hl hlen).1,
    (PaperVerifierCandidate.scan_refines (PaperVerifierCompare.build L).value L).1,CandidateIds.scan_correct]
  simpa only [(PaperVerifierCompare.build_refines L).1,(TreeBagCompare.build_rep L).1] using CandidateIds.count_characterization L

def check {α : Type} (width bits tag owner : Nat) (h : CandidateTree.View α) : Program width Bool :=
  let collected := PaperVerifierCandidate.idsFrom h []
  charge (collected.words+64) (checkList width bits tag owner collected.value)

theorem check_correct {width : Nat} {α : Type} (bits tag owner : Nat) (h : CandidateTree.View α) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hi : ∀ q,q∈CandidateTree.ids h → q<2^bits) (hlen : Size.nodes (CandidateTree.forget h)<2^bits) :
    let view := meaning (check width bits tag owner h) c records
    view.answer=(PaperVerifierCandidate.identity h).value ∧
      view.words≤2048*(TreeCompare.weight (CandidateTree.forget h)+1) ∧
      view.calls≤8*(TreeCompare.weight (CandidateTree.forget h)+1) := by
  have hids := PaperVerifierIdentitySource.ids_result h
  have hlength : (PaperVerifierCandidate.idsFrom h []).value.length=Size.nodes (CandidateTree.forget h) := by rw [hids,CandidateTree.ids_length]
  have hl := list_correct bits tag owner (PaperVerifierCandidate.idsFrom h []).value records c hw ht ho
    (by rw [hids];exact hi) (by rw [hlength];exact hlen)
  have hbound := StoredSize.payload_bound (CandidateTree.forget h)
  have hcollect := (PaperVerifierCandidate.ids_refines h []).2
  unfold PaperVerifierMeter.units at hcollect
  simp only [check,meaning_charge]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierIdentitySource.identity_value]
    exact hl.1
  · have hw' := hl.2.1
    rw [hlength] at hw'
    change (meaning (checkList width bits tag owner (PaperVerifierCandidate.idsFrom h []).value) c records).words+
      ((PaperVerifierCandidate.idsFrom h []).words+64)≤2048*(TreeCompare.weight (CandidateTree.forget h)+1)
    omega
  · have hc' := hl.2.2
    rw [hlength] at hc'
    exact Nat.le_trans hc' (by omega)

theorem check_mean {width : Nat} {α : Type} (bits tag owner : Nat) (h : CandidateTree.View α) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hi : ∀ q,q∈CandidateTree.ids h → q<2^bits) (hlen : Size.nodes (CandidateTree.forget h)<2^bits)
    (hroom : records.length+8*(TreeCompare.weight (CandidateTree.forget h)+1)<2^(width-2)) :
    let p := check width bits tag owner h
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      ((run seed p (old seed)).value.1=true ↔ (CandidateTree.ids h).Nodup ∧ 0∉CandidateTree.ids h)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4194304*(TreeCompare.weight (CandidateTree.forget h)+1)*PaperAffineHash.samples width := by
  have hp := check_correct bits tag owner h records c hw ht ho hi hlen
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits tag owner h) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,?_⟩,?_⟩
  · rw [(ht'.1 seed).2.1,hp.1,(PaperVerifierCandidate.identity_refines h).1]
    exact CandidateIds.check_correct h
  · have hb : (meaning (check width bits tag owner h) c records).words+
        262144*((meaning (check width bits tag owner h) c records).calls+1)≤4194304*(TreeCompare.weight (CandidateTree.forget h)+1) := by
      have hwords := hp.2.1;have hcalls := hp.2.2;omega
    exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierIdentityWord
