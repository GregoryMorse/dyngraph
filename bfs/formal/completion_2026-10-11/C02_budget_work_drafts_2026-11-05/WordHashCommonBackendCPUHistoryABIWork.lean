module
public import WordHashCommonBackendCPUBudgetStep
public import WordHashCommonBackendCPUInitializedProfile
public import WordHashCommonBackendNativeHistoryMean

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUHistoryABIWork
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack)
open WordHashCommonBackendCPUBudgetStep (factor)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  factor WordHashCommonBackendCPUCompleteCall.run WordHashCommonBackendCPUCompleteCall.charge
  WordHashInteriorStepCost.executeRaw WordHashABIResidentStep.execute WordHashCommonBackendCPUInitializeFull.run

theorem run_charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit : Word dataWidth)
    (scratch : Packet dataWidth) (hword : 7<2^dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : WordHashPhysicalHistory.Layout base.val capacity limit)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword frame inputs state valid).2≤
      factor*(WordHashABIResidentHistory.run limit frame heap scratch inputs).work := by
  have hw : 0<dataWidth := by have bound:=layout.literals;cases dataWidth <;> simp_all
  have hb : 1+7*limit.val<2^dataWidth := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  induction inputs generalizing frame heap stack state view physical input with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    let called:=WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword
    let nextValid:=WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    let semantic:=WordHashABIResidentStep.execute limit frame heap scratch edit raw
    have geometry:=WordHashPhysicalHistory.geometry base.val capacity limit frame heap layout sound
    have limits:=WordHashPhysicalInvariant.sound_limits limit frame heap sound
    obtain ⟨next,result,step,first,_⟩:=WordHashCommonBackendCPUCompleteContinuation.correct_continuation dataWidth base capacity limit frame scratch edit raw state valid hword
      view input physical bank control cache owned heap stack represented memory geometry limits space
    obtain ⟨nextView,b,c,k,o⟩:=result
    let nextStack:=witnessStack stack.words expected.2.heap next.core
    have frameEq : called.2.1=expected.2.frame := step.frame
    have nextSound : WordHashPhysicalInvariant.Sound limit called.2.1 expected.2.heap := by
      rw [frameEq]
      exact WordHashPhysicalInvariant.step_sound hw limit frame heap scratch edit raw stack sound layout.literals hb
    have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=expected.2.heap a := fun _ _=>rfl
    have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
    have tail:=ih (frame:=called.2.1) (heap:=expected.2.heap) (stack:=nextStack) (state:=called.1) (valid:=nextValid)
      (view:=nextView) (input:=WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (physical:=next) (bank:=b) (control:=c) (cache:=k) (owned:=o) (represented:=step.stack)
      (memory:=nextMemory) (sound:=nextSound) (space:=nextSpace)
    have hd : expected.2=WordHashErasedResidentCore.projection semantic :=
      WordHashInteriorHistoryCost.step_reference limit frame heap scratch edit raw stack layout.literals hb
    have model : WordHashABIResidentHistory.run limit called.2.1 expected.2.heap scratch rest=
        WordHashABIResidentHistory.run limit semantic.frame semantic.heap scratch rest := by
      rw [frameEq,hd]
      rfl
    rw [model] at tail
    have head:=Nat.le_trans first (WordHashCommonBackendCPUBudgetStep.charge dataWidth base capacity limit frame scratch edit raw hword
      heap stack physical represented memory geometry limits space)
    change WordHashCommonBackendCPUCompleteCall.charge dataWidth base limit frame scratch edit raw state valid hword+
      (WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword called.2.1 rest called.1 nextValid).2≤
      factor*(semantic.work+(WordHashABIResidentHistory.run limit semantic.frame semantic.heap scratch rest).work)
    rw [Nat.mul_add]
    exact Nat.add_le_add head tail

theorem initialized_charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendCPUInitializedProfile.run dataWidth base limit frame scratch draw inputs state valid hword).2≤
      WordHashCommonBackendCPUInitializeFull.bound+factor*(WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work := by
  let initialized:=WordHashCommonBackendCPUInitializeFull.run dataWidth base limit frame scratch draw state valid
  let nextValid:=WordHashCommonBackendCPUInitializeFull.valid_after dataWidth base limit frame scratch draw state valid
  obtain ⟨next,result,stackRep,initialFrame,_,_,first,sound⟩:=WordHashCommonBackendCPUInitializeContinuation.correct_continuation dataWidth base capacity limit draw frame heap scratch stack state valid hword
    view input physical bank control cache owned represented memory layout limitSize space
  obtain ⟨nextView,b,c,k,o⟩:=result
  let nextStack:=witnessStack stack.words heap next.core
  have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=heap a := fun _ _=>rfl
  have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
  have tail:=run_charge dataWidth base capacity limit scratch hword initialized.2 heap inputs nextStack initialized.1 nextValid nextView
    (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
    next b c k o stackRep nextMemory sound layout nextSpace
  have model : WordHashABIResidentHistory.run limit initialized.2 heap scratch inputs=
      WordHashABIResidentHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs := by rw [initialFrame]
  rw [model] at tail
  have included:=Nat.mul_le_mul_left factor (WordHashCommonBackendNativeHistoryMean.start_run_work limit draw frame heap scratch inputs)
  change WordHashCommonBackendCPUInitializeFull.charge dataWidth base limit frame scratch draw state valid+
    (WordHashCommonBackendCPUHistoryProfile.profile dataWidth base limit scratch hword initialized.2 inputs initialized.1 nextValid).2≤_
  exact Nat.add_le_add first (Nat.le_trans tail included)

end DynamicLexBFS.WordHashCommonBackendCPUHistoryABIWork
