module
public import WordHashCommonBackendCPUInitializeContinuation
public import WordHashCommonBackendCPUCompleteHistory
public import WordHashCommonBackendOwnedInitializedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializedHistory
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitializeFull.run WordHashCommonBackendCPUCompleteHistory.run

def initialized (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUCompleteHistory.run dataWidth base limit scratch hword (initialized dataWidth base limit frame scratch draw state valid).2 inputs
    (initialized dataWidth base limit frame scratch draw state valid).1 (WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid)

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit frame scratch draw inputs state valid hword).1 :=
  WordHashCommonBackendCPUCompleteHistory.valid_after dataWidth base limit scratch hword (initialized dataWidth base limit frame scratch draw state valid).2 inputs
    (initialized dataWidth base limit frame scratch draw state valid).1 (WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame scratch draw inputs state valid hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ WordHashPhysicalStack.StackRep base.val stack.words lastControl.core.store.heap ∧
      lastControl.core.sp=physical.core.sp ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.heap a := by
  obtain ⟨nextControl,result,stackRep,initialFrame,_,initialSP,_,initialSound⟩:=
    WordHashCommonBackendCPUInitializeContinuation.correct_continuation dataWidth base capacity limit draw frame heap scratch stack state valid hword
      view input physical bank control cache owned represented memory layout limitSize space
  obtain ⟨nextView,b,c,k,o⟩:=result
  let nextStack:=witnessStack stack.words heap nextControl.core
  have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=heap a := fun _ _=>rfl
  have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
  have tail:=WordHashCommonBackendCPUCompleteHistory.run_refines dataWidth base capacity limit scratch hword
    (initialized dataWidth base limit frame scratch draw state valid).2 heap inputs nextStack (initialized dataWidth base limit frame scratch draw state valid).1
    (WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid) nextView
    (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical) nextControl b c k o stackRep nextMemory initialSound layout nextSpace
  obtain ⟨lastInput,lastControl,lastResult,lastPrefix,lastSP,lastFrame,lastHeap⟩:=tail
  have banks : 1+7*limit.val<2^dataWidth := by have fits:=layout.fits;have past:=layout.pastBanks;omega
  have frameValue : (initialized dataWidth base limit frame scratch draw state valid).2=WordHashErasedHistory.initializeWords draw frame := initialFrame
  have model : WordHashInteriorHistory.run limit (initialized dataWidth base limit frame scratch draw state valid).2 heap scratch inputs=
      WordHashInteriorHistory.start limit heap draw frame scratch inputs := by
    rw [frameValue]
    exact WordHashCommonBackendOwnedInitializedHistory.model_start limit draw frame heap scratch inputs stack layout.literals banks
  exact ⟨lastInput,lastControl,lastResult,lastPrefix,lastSP.trans initialSP,lastFrame.trans (congrArg WordHashErasedHistory.Result.frame model),
    fun a ha=>(lastHeap a ha).trans (congrArg (fun value : WordHashInteriorHistory.Result dataWidth=>value.heap a) model)⟩

theorem run_matches_physical (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame scratch draw inputs state valid hword
    let expected:=WordHashPhysicalHistory.start base.val limit draw frame scratch inputs physical.core
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.core.store.heap a := by
  obtain ⟨output,lastControl,result,_,_,frameEq,heapEq⟩:=run_refines dataWidth base capacity limit draw frame heap scratch inputs stack state valid hword view input physical bank control cache owned represented memory layout limitSize space
  have original:=WordHashPhysicalHistory.start_agrees base.val capacity limit draw frame heap scratch inputs stack physical.core represented memory layout limitSize space
  exact ⟨output,lastControl,result,frameEq.trans original.1.symm,fun a ha=>(heapEq a ha).trans (original.2 a ha).symm⟩

end DynamicLexBFS.WordHashCommonBackendCPUInitializedHistory
