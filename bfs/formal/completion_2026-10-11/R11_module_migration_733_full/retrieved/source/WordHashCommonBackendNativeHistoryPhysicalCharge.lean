module
public import WordHashCommonBackendNativeStepPhysicalCharge
public import WordHashCommonBackendOwnedInitializedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendNativeHistoryPhysicalCharge
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedNativeCall.run WordHashInteriorStepCost.executeRaw
  WordHashCommonBackendOwnedInitializeFull.run
  WordHashABIResidentStep.execute

def factor : Nat := WordHashCommonBackendNativeStepPhysicalCharge.factor+350

theorem call_charge (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword).2+2≤
      factor*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  have called:=WordHashCommonBackendOwnedNativeCall.run_correct_cost width base limit frame scratch edit raw
    state ready hword input physical h cache owned
  have first : (WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword).2≤
      WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical+348 := called.1.charged
  have step:=WordHashCommonBackendNativeStepPhysicalCharge.charge base capacity limit frame scratch edit raw hword
    heap stack physical represented memory geometry limits space
  have positive:=WordHashInteriorStepCost.reference_minimum limit frame heap scratch edit raw
  have fixedPart : 350≤350*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 350 positive
  unfold factor
  rw [Nat.add_mul]
  omega

theorem run_charge (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (scratch : Packet width) (hword : 7<2^width) (frame : Frame width) (heap : Word width→Word width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (stack : StackState width)
    (state : State width) (ready : Ready width state) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword frame inputs state ready).2≤
      factor*(WordHashABIResidentHistory.run limit frame heap scratch inputs).work+1 := by
  have hw : 0<width := by have bound:=layout.literals;cases width <;> simp_all
  have hb : 1+7*limit.val<2^width := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  induction inputs generalizing frame heap stack state physical input with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    let called:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
    let calledReady:=WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    let semantic:=WordHashABIResidentStep.execute limit frame heap scratch edit raw
    have geometry:=WordHashPhysicalHistory.geometry base.val capacity limit frame heap layout sound
    have limits:=WordHashPhysicalInvariant.sound_limits limit frame heap sound
    obtain ⟨control,rep,cached,ownership,step,_,_⟩:=
      WordHashCommonBackendOwnedNativeContinuation.call_continuation width base capacity limit frame scratch edit raw state ready hword
        input physical h cache owned heap stack represented memory geometry limits space
    let nextStack:=witnessStack stack.words expected.2.heap control.core
    have frameEq : called.1.2.1=expected.2.frame := step.frame
    have nextSound : WordHashPhysicalInvariant.Sound limit called.1.2.1 expected.2.heap := by
      rw [frameEq]
      exact WordHashPhysicalInvariant.step_sound hw limit frame heap scratch edit raw stack sound layout.literals hb
    have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=expected.2.heap a := fun _ _=>rfl
    have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
    have tail:=ih (frame:=called.1.2.1) (heap:=expected.2.heap) (stack:=nextStack) (state:=called.1.1)
      (ready:=calledReady) (physical:=control)
      (input:=WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (h:=rep) (cache:=cached) (owned:=ownership) (represented:=step.stack) (memory:=nextMemory) (sound:=nextSound) (space:=nextSpace)
    have hd : expected.2=WordHashErasedResidentCore.projection semantic :=
      WordHashInteriorHistoryCost.step_reference limit frame heap scratch edit raw stack layout.literals hb
    have model : WordHashABIResidentHistory.run limit called.1.2.1 expected.2.heap scratch rest=
        WordHashABIResidentHistory.run limit semantic.frame semantic.heap scratch rest := by
      rw [frameEq,hd]
      rfl
    rw [model] at tail
    have head:=call_charge width base capacity limit frame scratch edit raw state ready hword input physical h cache owned
      heap stack represented memory geometry limits space
    have fields:=WordHashCommonBackendOwnedNativeHistory.cons_fields width base limit scratch hword frame edit raw rest state ready
    rw [fields.2]
    change called.2+(WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword called.1.2.1 rest called.1.1 calledReady).2+2≤
      factor*(semantic.work+(WordHashABIResidentHistory.run limit semantic.frame semantic.heap scratch rest).work)+1
    rw [Nat.mul_add]
    change called.2+2≤factor*semantic.work at head
    omega

theorem initialized_charge (width : Nat) (base : Word width) (capacity : Nat) (limit draw : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (stack : StackState width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendOwnedInitializedHistory.run width base limit frame scratch draw inputs state ready hword).2≤
      WordHashCommonBackendOwnedInitializeFull.bound+
      factor*(WordHashABIResidentHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs).work+2 := by
  let initialized:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
  let initialReady:=WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword
  obtain ⟨control,rep,cached,ownership,stackRep,initialFrame,_,_,_,initialSound⟩:=
    WordHashCommonBackendOwnedInitializeContinuation.initialize_continuation width base capacity limit draw frame heap scratch stack
      state ready hword input physical h cache owned represented memory layout limitSize space
  let nextStack:=witnessStack stack.words heap control.core
  have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=heap a := fun _ _=>rfl
  have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
  have tail:=run_charge width base capacity limit scratch hword initialized.1.2 heap inputs nextStack initialized.1.1 initialReady
    (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
    control rep cached ownership stackRep nextMemory initialSound layout nextSpace
  have model : WordHashABIResidentHistory.run limit initialized.1.2 heap scratch inputs=
      WordHashABIResidentHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs := by
    rw [initialFrame]
  rw [model] at tail
  have initializedSpec:=WordHashCommonBackendOwnedInitializeFull.run_correct_cost width base limit frame scratch draw state input physical h cache owned hword
  have first : initialized.2≤WordHashCommonBackendOwnedInitializeFull.bound := initializedSpec.2.2.2.2
  have fields:=WordHashCommonBackendOwnedInitializedHistory.run_fields width base limit frame scratch draw inputs state ready hword
  rw [fields.2]
  change initialized.2+(WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword initialized.1.2
    inputs initialized.1.1 initialReady).2+1≤WordHashCommonBackendOwnedInitializeFull.bound+
      factor*(WordHashABIResidentHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs).work+2
  omega
end DynamicLexBFS.WordHashCommonBackendNativeHistoryPhysicalCharge
