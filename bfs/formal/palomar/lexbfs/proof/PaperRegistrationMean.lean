module
public import PaperRegistrationEntry

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 / LEX:extra:registration, thm:complexity and its probability clause.
Actual owner/cell/done queries select cached-end append or root synthesis.
The same execution supplies its maintained state, scratch frame and mean.
There is no per-algorithm expected-cost, next-state or traversal contract. -/
namespace DynamicLexBFS.PaperRegistrationMean
open History Completion PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperGraphSupport PaperBankProgram

theorem ensure_correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool)
    (r v : Nat) (V order : List Nat) (state : PaperStoredRegistration.State Nat)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodeRoom : state.base.base.base.core.machine.base.certificate.next+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+1))
    (registeredRoom : state.base.base.base.core.registered+1<2^bits)
    (dictionaryRoom : Room width records 128) :
    let out := (PaperEndpointRegistration.ensure state v).1
    let p := PaperRegistrationEntry.program width bits
      state.base.base.base.core.machine.base.certificate.next state.base.base.base.core.machine.base.nextSlot
      state.tip state.base.base.base.core.registered v
    let spec := meaning p records cursors
    PaperStoredRegistration.Model E r (includeVertex V v) order out ∧
      PaperRegistrationEntry.Post bits records spec out ∧
      (∀ seed,Models seed (run seed p (old seed)).value.2 spec.records spec.cursors ∧
        (run seed p (old seed)).value.1=PaperRegistrationEntry.payload out) ∧
      (∀ bank,(spec.records bank).length≤(records bank).length+128) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤67108864*PaperAffineHash.samples width := by
  let out := (PaperEndpointRegistration.ensure state v).1
  let p := PaperRegistrationEntry.program width bits
    state.base.base.base.core.machine.base.certificate.next state.base.base.base.core.machine.base.nextSlot
    state.tip state.base.base.base.core.registered v
  let spec := meaning p records cursors
  have semantic := PaperRegistrationEntry.program_correct (width:=width) bits E r v V order state hm hr hn hs records cursors
    represented closed done doneClosed memo hw hsize hv nodeRoom slotRoom registeredRoom
  have room : Room width records spec.calls := by
    intro bank;have h:=dictionaryRoom bank;have calls : spec.calls≤128 := semantic.calls;omega
  have actual := PaperBankProgram.correct_mean (by omega : 2≤width) p old records cursors hold room
  have model := (PaperEndpointRegistration.ensure_correct E r V order state v hm hr hn hs).1
  refine ⟨model,semantic,?_,?_,?_⟩
  · intro seed
    exact ⟨(actual.1 seed).1,(actual.1 seed).2.trans semantic.answer⟩
  · intro bank
    exact Nat.le_trans (actual.2.1 bank) (Nat.add_le_add_left semantic.calls _)
  · have scalar : spec.words+262144*(spec.calls+1)≤67108864 := by
      have words : spec.words≤32768 := semantic.words
      have calls : spec.calls≤128 := semantic.calls
      omega
    exact Nat.le_trans actual.2.2 (Nat.mul_le_mul_right _ scalar)

end DynamicLexBFS.PaperRegistrationMean
