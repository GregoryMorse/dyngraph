module
public import PaperWholeSpaceCollapseEffect
public import PaperCutCollectMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! The full cut collection preserves each key outside legal
certificate columns, even unused tag-7 columns. Its done keys are a
subset of the incoming done keys. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperReclaimMeanBase

theorem collect_returns {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (state : CollapseView.State Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state.stores) (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (keys : ∀ row ∈ groups,row.1<2^bits) (slots : state.nextSlot+groups.length<2^bits)
    (room : records.length+8*groups.length+16<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (PaperCutCollectMean.collect bits state.nextNode groups state.nextSlot seed (old seed)).value.banks) ∧
      PaperCutCollectMean.Post bits records doneRecords nr dr groups state ∧
      Effect bits records doneRecords nr dr := by
  induction groups generalizing state records doneRecords cc dc old with
  | nil =>
    exact ⟨records,doneRecords,cc,dc,hold,⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩,
      effect_refl bits records doneRecords⟩
  | cons pair tail ih =>
    obtain ⟨target,members⟩ := pair
    have targetBound := keys (target,members) List.mem_cons_self
    have slotBound : state.nextSlot<2^bits := by simp only [List.length_cons] at slots;omega
    have firstRoom : records.length+16<2^(width-2) := by omega
    obtain ⟨ar,ad,ac,adc,postA,stableA,effectA⟩ := collapse_returns (width:=width) bits state.nextNode target
      state.nextSlot state.stores records doneRecords cc dc old hold hm hc (by omega) size targetBound slotBound firstRoom doneRoom
    let first := (CollapseView.collapse state target).1
    let next := fun seed => (PaperCollapseMean.collapse bits state.nextNode target state.nextSlot seed (old seed)).value
    have tailSlots : first.nextSlot+tail.length<2^bits := by
      change state.nextSlot+1+tail.length<2^bits
      simp only [List.length_cons] at slots
      omega
    have tailRoom : ar.length+8*tail.length+16<2^(width-2) := by
      have growth := stableA.certificate_length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at room
      omega
    obtain ⟨br,bd,bc,bdc,postB,stableB,effectB⟩ := ih first ar ad ac adc next postA
      stableA.represented stableA.heap_closed (fun row member => keys row (List.mem_cons_of_mem _ member))
      tailSlots tailRoom (by have h:=stableA.done_length;omega)
    refine ⟨br,bd,bc,bdc,?_,?_,effect_trans bits records doneRecords ar ad br bd effectA effectB⟩
    · intro seed
      exact postB seed
    · refine ⟨stableB.represented,stableB.heap_closed,
        PaperIndexedWordFrame.keeps_trans _ records ar br stableA.frame stableB.frame,?_,
        Nat.le_trans stableB.done_length stableA.done_length⟩
      have firstBound := stableA.certificate_length
      have tailBound := stableB.certificate_length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem collect_effect {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (state : CollapseView.State Nat)
    (records doneRecords nr dr : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state.stores) (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (keys : ∀ row ∈ groups,row.1<2^bits) (slots : state.nextSlot+groups.length<2^bits)
    (room : records.length+8*groups.length+16<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2))
    (returned : ∀ seed,∃ nc nd,Models seed nr dr nc nd
      (PaperCutCollectMean.collect bits state.nextNode groups state.nextSlot seed (old seed)).value.banks) :
    Effect bits records doneRecords nr dr := by
  obtain ⟨a,ad,_,_,post,_,he⟩ := collect_returns (width:=width) bits groups state records doneRecords cc dc old
    hold hm hc hw size keys slots room doneRoom
  let seed := PaperAffineHash.sample width 0 0
  let bank := (PaperCutCollectMean.collect bits state.nextNode groups state.nextSlot seed (old seed)).value.banks
  obtain ⟨_,_,target⟩ := returned seed
  exact transfer_effect seed bank bits records doneRecords a ad nr dr (post seed).certificate (post seed).done
    target.certificate target.done he

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
