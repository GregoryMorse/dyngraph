module
public import WordHashCommonBackendCPUCompleteCall
public import WordHashCommonBackendOwnedNativeContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCompleteContinuation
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCompleteCall.run
  WordHashCommonBackendOwnedNativeStep.reference WordHashPhysicalStep.execute WordHashInteriorStepCost.executeRaw

theorem correct_continuation (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (heap : Word dataWidth→Word dataWidth) (stack : StackState dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    ∃ nextControl : WordHashPhysicalControl.State dataWidth,
      Result dataWidth actual.1 (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical) nextControl ∧
      WordHashPhysicalCore.ResultRep base.val capacity (witnessStack stack.words expected.2.heap nextControl.core,expected.2)
        ⟨nextControl.core,actual.2.1,actual.2.2⟩ ∧
      WordHashCommonBackendCPUCompleteCall.charge dataWidth base limit frame scratch edit raw state valid hword≤
        WordHashCommonBackendCPUCompleteCall.bound dataWidth base limit frame scratch edit raw physical ∧
      nextControl.core.sp=physical.core.sp := by
  have correct:=WordHashCommonBackendCPUCompleteCall.correct_cost dataWidth base limit frame scratch edit raw state valid hword view input physical bank control cache owned
  obtain ⟨nextControl,result,same⟩:=correct.1.represented
  have oldReady : WordHashCommonBackendOwnedInput.Ready dataWidth view := ⟨cache,input,physical,control,owned⟩
  have visible:=WordHashCommonBackendOwnedNativeContinuation.reference_public dataWidth base capacity limit frame scratch edit raw view oldReady hword
    input physical control cache owned heap stack represented memory geometry limits space
  have saved:=WordHashCommonBackendOwnedNativePrefix.reference_prefix_sp dataWidth base capacity limit frame scratch edit raw physical hword
    heap stack represented memory geometry limits space
  have original:=WordHashPhysicalStep.execute_refines base.val capacity limit frame heap scratch edit raw stack physical.core
    represented memory geometry limits space
  have returnedSP : nextControl.core.sp=physical.core.sp := (congrArg (fun core : WordHashPhysicalStack.State dataWidth=>core.sp) same).trans saved.2
  have returnedPrefix : WordHashPhysicalStack.StackRep base.val stack.words nextControl.core.store.heap := by
    rw [same]
    exact saved.1
  have returnedHeap : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextControl.core.store.heap a=(WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack).2.heap a := by
    intro a ha
    rw [same]
    exact (visible.2.2.2 a ha).trans (original.heap a ha)
  have stackRep:=WordHashCommonBackendOwnedNativeContinuation.witness_rep base.val capacity stack.words
    (WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack).2.heap nextControl.core
    (by rw [returnedSP];exact represented.height) represented.fits returnedPrefix returnedHeap
  exact ⟨nextControl,result,⟨stackRep,correct.2.1.trans (visible.1.trans original.frame),
    correct.1.accepted.trans (visible.2.1.trans original.accepted),returnedHeap⟩,correct.2.2,returnedSP⟩

end DynamicLexBFS.WordHashCommonBackendCPUCompleteContinuation
