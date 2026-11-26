module
public import WordHashCommonBackendCPUInitializeFull
public import WordHashCommonBackendOwnedInitializeContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeContinuation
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
open WordHashCommonBackendOwnedNativeContinuation (witnessStack witness_rep)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitializeFull.run WordHashCommonBackendOwnedInitializeFull.reference
  WordHashPhysicalInitialize.initial

theorem correct_continuation (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid
    ∃ nextControl : WordHashPhysicalControl.State dataWidth,
      Result dataWidth actual.1 (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical) nextControl ∧
      WordHashPhysicalStack.Rep base.val capacity (witnessStack stack.words heap nextControl.core) nextControl.core ∧
      actual.2=WordHashErasedHistory.initializeWords draw frame ∧
      nextControl.core=WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core ∧
      nextControl.core.sp=physical.core.sp ∧
      WordHashCommonBackendCPUInitializeFull.charge dataWidth base limit frame scratch draw state valid≤WordHashCommonBackendCPUInitializeFull.bound ∧
      WordHashPhysicalInvariant.Sound limit actual.2 heap := by
  let nextControl:=(WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1
  have correct:=WordHashCommonBackendCPUInitializeFull.correct_cost dataWidth base limit frame scratch draw state valid view input physical bank control cache owned hword
  have coreEq : nextControl.core=WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core :=
    congrArg Prod.fst (WordHashCommonBackendOwnedInitializeFull.reference_actual dataWidth base limit frame scratch draw input physical)
  have frameEq : (WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid).2=WordHashErasedHistory.initializeWords draw frame :=
    correct.2.1.trans (WordHashCommonBackendOwnedInitializeContinuation.reference_frame dataWidth base capacity limit draw frame heap scratch stack input physical represented memory layout.fits (by omega))
  have returnedSP : nextControl.core.sp=physical.core.sp := (congrArg (fun core : WordHashPhysicalStack.State dataWidth=>core.sp) coreEq).trans
    (WordHashPhysicalInitialize.initial_returns_sp base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega))
  have returnedPrefix : WordHashPhysicalStack.StackRep base.val stack.words nextControl.core.store.heap := by
    rw [coreEq]
    exact WordHashCommonBackendOwnedInitializeContinuation.physical_prefix base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega)
  have initialView:=WordHashPhysicalInitialize.initial_view base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega)
  have returnedHeap : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextControl.core.store.heap a=heap a := by
    intro a ha
    rw [coreEq]
    exact initialView.2 a ha
  have stackRep:=witness_rep base.val capacity stack.words heap nextControl.core
    (by rw [returnedSP];exact represented.height) represented.fits returnedPrefix returnedHeap
  have hw : 0<dataWidth := Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (by omega : 1<2^dataWidth))
  have hspace : 14*limit.val+7<2^dataWidth := by have fits:=layout.fits;have past:=layout.pastBanks;omega
  have sound : WordHashPhysicalInvariant.Sound limit (WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid).2 heap := by
    rw [frameEq]
    exact WordHashPhysicalInvariant.initial_sound hw limit draw frame heap limitSize hspace
  exact ⟨nextControl,correct.1,stackRep,frameEq,coreEq,returnedSP,correct.2.2,sound⟩

end DynamicLexBFS.WordHashCommonBackendCPUInitializeContinuation
