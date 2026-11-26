import WordHashCommonBackendOwnedNativeContinuation
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativeHistory
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack)

def run (width : Nat) (base limit : Word width) (scratch : Packet width) (hword : 7<2^width) :
    Frame width→List (WordHashSeedProducerHistory.Input width)→(state : State width)→Ready width state→(State width×Frame width)×Nat
  | frame,[],state,_ => ((state,frame),1)
  | frame,(edit,raw)::rest,state,ready =>
    let called:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
    let tail:=run width base limit scratch hword called.1.2.1 rest called.1.1
      (WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword)
    (tail.1,called.2+tail.2+2)

attribute [local irreducible] WordHashCommonBackendOwnedNativeCall.run

theorem cons_fields (width : Nat) (base limit : Word width) (scratch : Packet width) (hword : 7<2^width)
    (frame : Frame width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (rest : List (WordHashSeedProducerHistory.Input width)) (state : State width) (ready : Ready width state) :
    let called:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
    let tail:=run width base limit scratch hword called.1.2.1 rest called.1.1
      (WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword)
    (run width base limit scratch hword frame ((edit,raw)::rest) state ready).1=tail.1 ∧
      (run width base limit scratch hword frame ((edit,raw)::rest) state ready).2=called.2+tail.2+2 := by
  rw [run]
  exact ⟨rfl,rfl⟩

theorem run_ready (width : Nat) (base limit : Word width) (scratch : Packet width) (hword : 7<2^width)
    (frame : Frame width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (state : State width) (ready : Ready width state) :
    Ready width (run width base limit scratch hword frame inputs state ready).1.1 := by
  induction inputs generalizing frame state with
  | nil => exact ready
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have fields:=cons_fields width base limit scratch hword frame edit raw rest state ready
    dsimp only
    rw [fields.1]
    exact ih _ _ (WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword)

attribute [local irreducible] WordHashCommonBackendOwnedNativeCall.run
  WordHashInteriorStepCost.executeRaw

theorem run_refines (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    let actual:=run width base limit scratch hword frame inputs state ready
    let expected:=WordHashInteriorHistory.run limit frame heap scratch inputs
    ∃ (output : Input width) (control : WordHashPhysicalControl.State width),
      Rep actual.1.1.current.control control ∧ Cache width actual.1.1.current.control.bank.bank.backend ∧
      OwnedRep actual.1.1 output ∧ WordHashPhysicalStack.StackRep base.val stack.words control.core.store.heap ∧
      control.core.sp=physical.core.sp ∧ actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=expected.heap a := by
  have hw : 0<width := by have bound:=layout.literals;cases width <;> simp_all
  have hb : 1+7*limit.val<2^width := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  induction inputs generalizing frame heap stack state physical input with
  | nil =>
    exact ⟨input,physical,h,cache,owned,represented.stack,rfl,rfl,
      fun a ha=>(represented.heap a ha).trans (memory a ha)⟩
  | cons entry rest ih =>
    rcases entry with ⟨edit,raw⟩
    let called:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
    let calledReady:=WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    obtain ⟨control,rep,cached,ownership,step,_,sp⟩:=
      WordHashCommonBackendOwnedNativeContinuation.call_continuation width base capacity limit frame scratch edit raw state ready hword input physical h cache owned
        heap stack represented memory (WordHashPhysicalHistory.geometry base.val capacity limit frame heap layout sound)
        (WordHashPhysicalInvariant.sound_limits limit frame heap sound) space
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
    obtain ⟨lastInput,lastControl,lastRep,lastCache,lastOwned,lastPrefix,lastSP,lastFrame,lastHeap⟩:=tail
    have stepResult : expected.2=WordHashInteriorStep.execute limit frame heap scratch edit raw :=
      WordHashInteriorStepCost.execute_result limit frame heap scratch edit raw stack layout.literals hb
    have model : WordHashInteriorHistory.run limit called.1.2.1 expected.2.heap scratch rest=
        WordHashInteriorHistory.run limit frame heap scratch ((edit,raw)::rest) := by
      change WordHashInteriorHistory.run limit called.1.2.1 expected.2.heap scratch rest=
        WordHashInteriorHistory.run limit (WordHashInteriorStep.execute limit frame heap scratch edit raw).frame
          (WordHashInteriorStep.execute limit frame heap scratch edit raw).heap scratch rest
      rw [frameEq,←stepResult]
    have fields:=cons_fields width base limit scratch hword frame edit raw rest state ready
    dsimp only
    rw [fields.1]
    exact ⟨lastInput,lastControl,lastRep,lastCache,lastOwned,lastPrefix,lastSP.trans sp,
      lastFrame.trans (congrArg WordHashCallerHistory.Result.frame model),
      fun a ha=>(lastHeap a ha).trans (congrArg (fun value : WordHashInteriorHistory.Result width=>value.heap a) model)⟩

theorem run_matches_physical (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    let actual:=run width base limit scratch hword frame inputs state ready
    let expected:=WordHashPhysicalHistory.run base.val limit frame scratch inputs physical.core
    ∃ control : WordHashPhysicalControl.State width,Rep actual.1.1.current.control control ∧
      actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=expected.core.store.heap a := by
  obtain ⟨_,control,rep,_,_,_,_,frameEq,heapEq⟩:=run_refines width base capacity limit scratch hword frame heap inputs stack state ready input physical h cache owned
    represented memory sound layout space
  have original:=WordHashPhysicalHistory.run_refines base.val capacity limit frame heap scratch inputs stack physical.core represented memory sound layout space
  have hb : 1+7*limit.val<2^width := by have past:=layout.pastBanks;have fits:=layout.fits;omega
  have model:=WordHashInteriorHistoryCost.run_result limit frame heap scratch inputs stack layout.literals hb
  have originalFrame:=original.frame.trans (congrArg WordHashCallerHistory.Result.frame model)
  refine ⟨control,rep,frameEq.trans originalFrame.symm,?_⟩
  intro a ha
  exact (heapEq a ha).trans ((original.heap a ha).trans
    (congrArg (fun value : WordHashInteriorHistory.Result width=>value.heap a) model)).symm

end DynamicLexBFS.WordHashCommonBackendOwnedNativeHistory
