module
public import WordHashCommonBackendCPUHistoryProfile

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUHistoryBudget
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
  WordHashCommonBackendCPUCompleteCall.run WordHashCommonBackendCPUCompleteCall.charge
  WordHashCommonBackendCPUCompleteCall.bound WordHashCommonBackendOwnedNativeStep.reference

def Trace (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) :
    Frame dataWidth → WordHashPhysicalControl.State dataWidth → List (WordHashSeedProducerHistory.Input dataWidth) →
      WordHashPhysicalControl.State dataWidth → Frame dataWidth → List Nat → Prop
  | frame,physical,[],last,lastFrame,budgets => last=physical ∧ lastFrame=frame ∧ budgets=[]
  | frame,physical,(edit,raw)::rest,last,lastFrame,budgets =>
    ∃ (next : WordHashPhysicalControl.State dataWidth) (tail : List Nat),
      next.core=(WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).core ∧
      budgets=WordHashCommonBackendCPUCompleteCall.bound dataWidth base limit frame scratch edit raw physical::tail ∧
      Trace dataWidth base limit scratch (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).frame
        next rest last lastFrame tail

theorem trace_length (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth)
    (frame : Frame dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (inputs : List (WordHashSeedProducerHistory.Input dataWidth))
    (last : WordHashPhysicalControl.State dataWidth) (lastFrame : Frame dataWidth) (budgets : List Nat)
    (trace : Trace dataWidth base limit scratch frame physical inputs last lastFrame budgets) : budgets.length=inputs.length := by
  induction inputs generalizing frame physical budgets with
  | nil => rw [trace.2.2];rfl
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    obtain ⟨next,tail,_,same,following⟩:=trace
    simpa only [same,List.length_cons] using congrArg Nat.succ (ih _ _ _ following)

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth)
    (frame : Frame dataWidth) (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let actual:=WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword frame inputs state valid
    ∃ (output : Input dataWidth) (last : WordHashPhysicalControl.State dataWidth) (budgets : List Nat),
      Result dataWidth actual.1.1 output last ∧ Trace dataWidth base limit scratch frame physical inputs last actual.1.2 budgets ∧
      actual.2≤budgets.sum := by
  induction inputs generalizing frame state view input physical with
  | nil => exact ⟨input,physical,[],⟨view,bank,control,cache,owned⟩,⟨rfl,rfl,rfl⟩,Nat.le_refl _⟩
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    let called:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    let nextValid:=WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword
    have step:=WordHashCommonBackendCPUCompleteCall.correct_cost dataWidth base limit frame scratch edit raw state valid hword
      view input physical bank control cache owned
    obtain ⟨next,represented,core⟩:=step.1.represented
    obtain ⟨nextView,b,c,k,o⟩:=represented
    obtain ⟨output,last,budgets,result,tail,cost⟩:=ih (frame:=called.2.1) (state:=called.1) (valid:=nextValid)
      (view:=nextView) (input:=WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (physical:=next) (bank:=b) (control:=c) (cache:=k) (owned:=o)
    have following : Trace dataWidth base limit scratch (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).frame
        next rest last (WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword called.2.1 rest called.1 nextValid).1.2 budgets := by
      rw [←step.2.1]
      exact tail
    exact ⟨output,last,WordHashCommonBackendCPUCompleteCall.bound dataWidth base limit frame scratch edit raw physical::budgets,
      result,⟨next,budgets,core,rfl,following⟩,Nat.add_le_add step.2.2 cost⟩

end DynamicLexBFS.WordHashCommonBackendCPUHistoryBudget
