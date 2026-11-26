module
public import PaperRegistrationBatch

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 / LEX:extra:registration and LEX:thm:complexity. A whole actual
registration block on one retained seed, including repeated vertices. All
intermediate models, counters, legal domains and scratch frames are derived
from the OLD state and the finite input block. This is a necessary part of
initialized all-entry/history expectation, not its completion. -/
namespace DynamicLexBFS.PaperRegistrationBatchMean
open PaperBankProgram PaperGraphSupport PaperGrowingStored

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool)
    (r : Nat) (V order vertices : List Nat) (graph : PaperGraphIndex.State Nat)
    (state : PaperStoredRegistration.State Nat)
    (hg : PaperGraphIndex.Model E graph)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (labels : ∀ v,v∈vertices → PaperMemberWordModel.Vertex bits v)
    (nodeRoom : state.base.base.base.core.machine.base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+vertices.length+1))
    (registeredRoom : state.base.base.base.core.registered+vertices.length+1<2^bits)
    (dictionaryRoom : Room width records (128*vertices.length)) :
    let final := PaperRegistrationBatchSource.apply state vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state) vertices
    let spec := meaning p records cursors
    PaperStoredRegistration.Model E r (PaperRegistrationBatchSource.universe V vertices) order final ∧
      (∃ words requests,PaperHistoryAccounting.Trace r E V ⟨graph,state⟩ (vertices.map Action.register)
        ⟨graph,final⟩ words requests vertices.length) ∧
      PaperRegistrationDomain.outside final=PaperRegistrationDomain.outside state ∧
      PaperRegistrationBatch.Post bits records spec final vertices.length ∧
      (∀ seed,Models seed (run seed p (old seed)).value.2 spec.records spec.cursors ∧
        (run seed p (old seed)).value.1=PaperRegistrationEntry.payload final) ∧
      (∀ bank,(spec.records bank).length≤(records bank).length+128*vertices.length) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        67108864*(vertices.length+1)*PaperAffineHash.samples width := by
  let final := PaperRegistrationBatchSource.apply state vertices
  let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state) vertices
  let spec := meaning p records cursors
  have semantic := PaperRegistrationBatch.correct (width:=width) bits E r V order vertices state hm hr hn hs records cursors
    represented closed done doneClosed memo hw hsize labels nodeRoom slotRoom registeredRoom
  have room : Room width records spec.calls := by
    intro bank
    have h:=dictionaryRoom bank
    have calls : spec.calls≤128*vertices.length := semantic.calls
    omega
  have actual := PaperBankProgram.correct_mean (by omega : 2≤width) p old records cursors hold room
  have model := PaperRegistrationBatchSource.correct E r V order vertices state hm hr hn hs
  have traced := PaperRegistrationBatchSource.traced E r V order vertices graph state hg hm hr hn hs
  refine ⟨model,traced,PaperRegistrationBatchSource.native state vertices,semantic,?_,?_,?_⟩
  · intro seed
    exact ⟨(actual.1 seed).1,(actual.1 seed).2.trans semantic.answer⟩
  · intro bank
    exact Nat.le_trans (actual.2.1 bank) (Nat.add_le_add_left semantic.calls _)
  · have scalar : spec.words+262144*(spec.calls+1)≤67108864*(vertices.length+1) := by
      have words : spec.words≤32832*vertices.length+64 := semantic.words
      have calls : spec.calls≤128*vertices.length := semantic.calls
      omega
    exact Nat.le_trans actual.2.2 (Nat.mul_le_mul_right _ scalar)

theorem nonempty_linear {width : Nat} (vertices : List Nat) (cost : PaperAffineHash.Seed width → Nat)
    (nonempty : vertices≠[]) (bound : PaperAffineHash.mean cost≤67108864*(vertices.length+1)*PaperAffineHash.samples width) :
    PaperAffineHash.mean cost≤134217728*vertices.length*PaperAffineHash.samples width := by
  have positive : 0<vertices.length := by cases vertices with
    | nil => exact False.elim (nonempty rfl)
    | cons v rest => exact Nat.zero_lt_succ _
  have scale : 67108864*(vertices.length+1)≤134217728*vertices.length := by omega
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ scale)

end DynamicLexBFS.PaperRegistrationBatchMean
