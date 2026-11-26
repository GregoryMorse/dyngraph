module
public import WordHashCommonBackendCPUHistoryBudget
public import WordHashCommonBackendCPUInitializedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializedProfile
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonBackendCPUInitializeFull.run WordHashCommonBackendCPUInitializeFull.charge
  WordHashCommonBackendCPUInitializeFull.bound WordHashCommonBackendCPUHistoryProfile.profile

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  let initialized:=WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid
  let tail:=WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword initialized.2 inputs initialized.1
    (WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid)
  (tail.1,WordHashCommonBackendCPUInitializeFull.charge dataWidth base limit frame scratch draw state valid+tail.2)

theorem erasure (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    (run dataWidth base limit frame scratch draw inputs state valid hword).1=
      WordHashCommonBackendCPUInitializedHistory.run dataWidth base limit frame scratch draw inputs state valid hword := by
  simp only [run,WordHashCommonBackendCPUHistoryProfile.erasure,WordHashCommonBackendCPUInitializedHistory.run,
    WordHashCommonBackendCPUInitializedHistory.initialized]

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit frame scratch draw inputs state valid hword).1.1 := by
  rw [erasure]
  exact WordHashCommonBackendCPUInitializedHistory.valid_after dataWidth base limit frame scratch draw inputs state valid hword

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let actual:=run dataWidth base limit frame scratch draw inputs state valid hword
    let initialized:=WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid
    let reference:=(WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1
    ∃ (output : Input dataWidth) (last : WordHashPhysicalControl.State dataWidth) (budgets : List Nat),
      Result dataWidth actual.1.1 output last ∧
      WordHashCommonBackendCPUHistoryBudget.Trace dataWidth base limit scratch initialized.2 reference inputs last actual.1.2 budgets ∧
      actual.2≤WordHashCommonBackendCPUInitializeFull.bound+budgets.sum := by
  have initial:=WordHashCommonBackendCPUInitializeFull.correct_cost dataWidth base limit frame scratch draw state valid view input physical bank control cache owned hword
  obtain ⟨nextView,b,c,k,o⟩:=initial.1
  obtain ⟨output,last,budgets,result,trace,cost⟩:=WordHashCommonBackendCPUHistoryBudget.correct_cost dataWidth base limit scratch hword
    (WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid).2 inputs
    (WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid).1
    (WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid) nextView
    (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
    (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1 b c k o
  exact ⟨output,last,budgets,result,trace,Nat.add_le_add initial.2.2 cost⟩

end DynamicLexBFS.WordHashCommonBackendCPUInitializedProfile
