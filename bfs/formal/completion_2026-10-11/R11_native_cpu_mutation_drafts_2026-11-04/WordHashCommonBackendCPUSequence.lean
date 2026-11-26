module
public import WordHashCommonBackendCPUCorePipeline

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUSequence

theorem compose {State View Reference : Type}
    (bank : State → View → Prop) (core : View → Reference → Prop) (cached : View → Prop)
    (first second : State → State) (firstCharge secondCharge : State → Nat)
    (firstReference secondReference : Reference → Reference) (firstBound secondBound : Reference → Nat)
    (first_correct : ∀ state view reference, bank state view → core view reference → cached view →
      ∃ following, bank (first state) following ∧ core following (firstReference reference) ∧ cached following ∧ firstCharge state≤firstBound reference)
    (second_correct : ∀ state view reference, bank state view → core view reference → cached view →
      ∃ following, bank (second state) following ∧ core following (secondReference reference) ∧ cached following ∧ secondCharge state≤secondBound reference)
    (state : State) (view : View) (reference : Reference)
    (represented : bank state view) (original : core view reference) (cache : cached view) :
    ∃ following, bank (second (first state)) following ∧ core following (secondReference (firstReference reference)) ∧ cached following ∧
      firstCharge state+secondCharge (first state)≤firstBound reference+secondBound (firstReference reference) := by
  obtain ⟨middle,firstBank,firstCore,firstCache,firstCost⟩:=first_correct state view reference represented original cache
  obtain ⟨following,secondBank,secondCore,secondCache,secondCost⟩:=second_correct (first state) middle _ firstBank firstCore firstCache
  exact ⟨following,secondBank,secondCore,secondCache,Nat.add_le_add firstCost secondCost⟩

end DynamicLexBFS.WordHashCommonBackendCPUSequence
