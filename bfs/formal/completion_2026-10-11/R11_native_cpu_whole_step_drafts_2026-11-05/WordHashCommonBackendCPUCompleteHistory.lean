module
public import WordHashCommonBackendCPUCompleteContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCompleteHistory
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCompleteCall.run WordHashInteriorStepCost.executeRaw

def run (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth) :
    Frame dataWidth→List (WordHashSeedProducerHistory.Input dataWidth)→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth × Frame dataWidth
  | frame,[],state,_ => (state,frame)
  | frame,(edit,raw)::rest,state,valid =>
    let called:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    run dataWidth base limit scratch hword called.2.1 rest called.1
      (WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword)

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (hword : 7<2^dataWidth)
    (frame : Frame dataWidth) (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth base limit scratch hword frame inputs state valid).1 := by
  induction inputs generalizing frame state with
  | nil => exact valid
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    exact ih _ _ (WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit : Word dataWidth)
    (scratch : Packet dataWidth) (hword : 7<2^dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : WordHashPhysicalHistory.Layout base.val capacity limit)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit scratch hword frame inputs state valid
    let expected:=WordHashInteriorHistory.run limit frame heap scratch inputs
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ WordHashPhysicalStack.StackRep base.val stack.words lastControl.core.store.heap ∧
      lastControl.core.sp=physical.core.sp ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.heap a := by
  have hw : 0<dataWidth := by have bound:=layout.literals;cases dataWidth <;> simp_all
  have hb : 1+7*limit.val<2^dataWidth := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  induction inputs generalizing frame heap stack state view physical input with
  | nil =>
    exact ⟨input,physical,⟨view,bank,control,cache,owned⟩,represented.stack,rfl,rfl,
      fun a ha=>(represented.heap a ha).trans (memory a ha)⟩
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    let called:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    let nextValid:=WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    obtain ⟨nextControl,result,step,_,sp⟩:=WordHashCommonBackendCPUCompleteContinuation.correct_continuation dataWidth base capacity limit frame scratch edit raw state valid hword
      view input physical bank control cache owned heap stack represented memory (WordHashPhysicalHistory.geometry base.val capacity limit frame heap layout sound)
      (WordHashPhysicalInvariant.sound_limits limit frame heap sound) space
    obtain ⟨nextView,b,c,k,o⟩:=result
    let nextStack:=witnessStack stack.words expected.2.heap nextControl.core
    have frameEq : called.2.1=expected.2.frame := step.frame
    have nextSound : WordHashPhysicalInvariant.Sound limit called.2.1 expected.2.heap := by
      rw [frameEq]
      exact WordHashPhysicalInvariant.step_sound hw limit frame heap scratch edit raw stack sound layout.literals hb
    have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=expected.2.heap a := fun _ _=>rfl
    have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
    have tail:=ih (frame:=called.2.1) (heap:=expected.2.heap) (stack:=nextStack) (state:=called.1) (valid:=nextValid)
      (view:=nextView) (physical:=nextControl) (input:=WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (bank:=b) (control:=c) (cache:=k) (owned:=o) (represented:=step.stack) (memory:=nextMemory) (sound:=nextSound) (space:=nextSpace)
    obtain ⟨lastInput,lastControl,lastResult,lastPrefix,lastSP,lastFrame,lastHeap⟩:=tail
    have stepResult : expected.2=WordHashInteriorStep.execute limit frame heap scratch edit raw := WordHashInteriorStepCost.execute_result limit frame heap scratch edit raw stack layout.literals hb
    have model : WordHashInteriorHistory.run limit called.2.1 expected.2.heap scratch rest=WordHashInteriorHistory.run limit frame heap scratch ((edit,raw)::rest) := by
      change WordHashInteriorHistory.run limit called.2.1 expected.2.heap scratch rest=
        WordHashInteriorHistory.run limit (WordHashInteriorStep.execute limit frame heap scratch edit raw).frame
          (WordHashInteriorStep.execute limit frame heap scratch edit raw).heap scratch rest
      rw [frameEq,←stepResult]
    exact ⟨lastInput,lastControl,lastResult,lastPrefix,lastSP.trans sp,lastFrame.trans (congrArg WordHashErasedHistory.Result.frame model),
      fun a ha=>(lastHeap a ha).trans (congrArg (fun value : WordHashInteriorHistory.Result dataWidth=>value.heap a) model)⟩

theorem run_matches_physical (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit : Word dataWidth)
    (scratch : Packet dataWidth) (hword : 7<2^dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : WordHashPhysicalHistory.Layout base.val capacity limit)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit scratch hword frame inputs state valid
    let expected:=WordHashPhysicalHistory.run base.val limit frame scratch inputs physical.core
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.core.store.heap a := by
  obtain ⟨output,lastControl,result,_,_,frameEq,heapEq⟩:=run_refines dataWidth base capacity limit scratch hword frame heap inputs stack state valid view input physical bank control cache owned represented memory sound layout space
  have original:=WordHashPhysicalHistory.run_refines base.val capacity limit frame heap scratch inputs stack physical.core represented memory sound layout space
  have hb : 1+7*limit.val<2^dataWidth := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  have model:=WordHashInteriorHistoryCost.run_result limit frame heap scratch inputs stack layout.literals hb
  have originalFrame:=original.frame.trans (congrArg WordHashErasedHistory.Result.frame model)
  exact ⟨output,lastControl,result,frameEq.trans originalFrame.symm,fun a ha=>(heapEq a ha).trans ((original.heap a ha).trans
    (congrArg (fun value : WordHashInteriorHistory.Result dataWidth=>value.heap a) model)).symm⟩

end DynamicLexBFS.WordHashCommonBackendCPUCompleteHistory
