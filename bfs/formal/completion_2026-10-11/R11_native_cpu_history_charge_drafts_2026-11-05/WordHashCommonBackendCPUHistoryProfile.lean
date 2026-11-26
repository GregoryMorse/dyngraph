module
public import WordHashCommonBackendCPUCompleteHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUHistoryProfile
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonBackendCPUCompleteCall.run WordHashCommonBackendCPUCompleteCall.charge

def profile (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth) :
    Frame dataWidth → List (WordHashSeedProducerHistory.Input dataWidth) →
      (state : Live dataWidth) → Valid dataWidth state → (Live dataWidth × Frame dataWidth) × Nat
  | frame,[],state,_ => ((state,frame),0)
  | frame,(edit,raw)::rest,state,valid =>
    let called:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    let tail:=profile dataWidth base limit scratch hword called.2.1 rest called.1
      (WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword)
    (tail.1,WordHashCommonBackendCPUCompleteCall.charge dataWidth base limit frame scratch edit raw state valid hword+tail.2)

theorem erasure (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth)
    (frame : Frame dataWidth) (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (profile dataWidth base limit scratch hword frame inputs state valid).1=
      WordHashCommonBackendCPUCompleteHistory.run dataWidth base limit scratch hword frame inputs state valid := by
  induction inputs generalizing frame state with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    exact ih _ _ (WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword)

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth)
    (frame : Frame dataWidth) (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (profile dataWidth base limit scratch hword frame inputs state valid).1.1 := by
  rw [erasure]
  exact WordHashCommonBackendCPUCompleteHistory.valid_after dataWidth base limit scratch hword frame inputs state valid

end DynamicLexBFS.WordHashCommonBackendCPUHistoryProfile
