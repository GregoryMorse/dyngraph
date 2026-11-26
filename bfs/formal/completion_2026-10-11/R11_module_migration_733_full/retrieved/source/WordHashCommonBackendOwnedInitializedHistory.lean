module
public import WordHashCommonBackendOwnedInitializeContinuation
public import WordHashCommonBackendOwnedNativeHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializedHistory
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack)

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    (State width×Frame width)×Nat :=
  let initialized:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
  let tail:=WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword initialized.1.2 inputs initialized.1.1
    (WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword)
  (tail.1,initialized.2+tail.2+1)

attribute [local irreducible] WordHashCommonBackendOwnedInitializeFull.run WordHashCommonBackendOwnedNativeHistory.run

theorem run_fields (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    let initialized:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
    let tail:=WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword initialized.1.2 inputs initialized.1.1
      (WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword)
    (run width base limit frame scratch draw inputs state ready hword).1=tail.1 ∧
      (run width base limit frame scratch draw inputs state ready hword).2=initialized.2+tail.2+1 := by
  have project {S : Type} (prior : Nat) (tail : S×Nat) :
      ((tail.1,prior+tail.2+1) : S×Nat).1=tail.1 ∧ ((tail.1,prior+tail.2+1) : S×Nat).2=prior+tail.2+1 := ⟨rfl,rfl⟩
  let initialized:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
  let tail:=WordHashCommonBackendOwnedNativeHistory.run width base limit scratch hword initialized.1.2 inputs initialized.1.1
    (WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword)
  exact project initialized.2 tail

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit frame scratch draw inputs state ready hword).1.1 := by
  have fields:=run_fields width base limit frame scratch draw inputs state ready hword
  rw [fields.1]
  exact WordHashCommonBackendOwnedNativeHistory.run_ready width base limit scratch hword _ inputs _
    (WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword)

theorem model_start {width : Nat} (limit draw : Word width) (frame : Frame width) (heap : Word width→Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (stack : StackState width)
    (literals : 14<2^width) (banks : 1+7*limit.val<2^width) :
    WordHashInteriorHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs=
      WordHashInteriorHistory.start limit heap draw frame scratch inputs := by
  have initial:=WordHashInteriorHistoryCost.initial_view limit heap draw frame scratch stack
  have complete:=WordHashInteriorHistoryCost.start_result limit heap draw frame scratch inputs stack literals banks
  simp only [WordHashInteriorHistoryCost.startRaw] at complete
  rw [initial.1,initial.2] at complete
  exact (WordHashInteriorHistoryCost.run_result limit _ heap scratch inputs _ literals banks).symm.trans complete

theorem run_refines (width : Nat) (base : Word width) (capacity : Nat) (limit draw : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (stack : StackState width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run width base limit frame scratch draw inputs state ready hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    ∃ (output : Input width) (control : WordHashPhysicalControl.State width),
      Rep actual.1.1.current.control control ∧ Cache width actual.1.1.current.control.bank.bank.backend ∧
      OwnedRep actual.1.1 output ∧ WordHashPhysicalStack.StackRep base.val stack.words control.core.store.heap ∧
      control.core.sp=physical.core.sp ∧ actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=expected.heap a := by
  let initialized:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
  let initialReady:=WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword
  obtain ⟨control,rep,cached,ownership,stackRep,initialFrame,_,initialSP,_,initialSound⟩:=
    WordHashCommonBackendOwnedInitializeContinuation.initialize_continuation width base capacity limit draw frame heap scratch stack
      state ready hword input physical h cache owned represented memory layout limitSize space
  let nextStack:=witnessStack stack.words heap control.core
  have nextMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→nextStack.store.heap a=heap a := fun _ _=>rfl
  have nextSpace : nextStack.words.length+79+8+4*(limit.val+1)≤capacity := space
  have tail:=WordHashCommonBackendOwnedNativeHistory.run_refines width base capacity limit scratch hword initialized.1.2 heap inputs nextStack
    initialized.1.1 initialReady (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
    control rep cached ownership stackRep nextMemory initialSound layout nextSpace
  obtain ⟨lastInput,lastControl,lastRep,lastCache,lastOwned,lastPrefix,lastSP,lastFrame,lastHeap⟩:=tail
  have banks : 1+7*limit.val<2^width := by have fits:=layout.fits;have past:=layout.pastBanks;omega
  have model : WordHashInteriorHistory.run limit initialized.1.2 heap scratch inputs=
      WordHashInteriorHistory.start limit heap draw frame scratch inputs := by
    rw [initialFrame]
    exact model_start limit draw frame heap scratch inputs stack layout.literals banks
  have fields:=run_fields width base limit frame scratch draw inputs state ready hword
  dsimp only
  rw [fields.1]
  exact ⟨lastInput,lastControl,lastRep,lastCache,lastOwned,lastPrefix,lastSP.trans initialSP,
    lastFrame.trans (congrArg WordHashErasedHistory.Result.frame model),
    fun a ha=>(lastHeap a ha).trans (congrArg (fun value : WordHashInteriorHistory.Result width=>value.heap a) model)⟩

theorem run_matches_physical (width : Nat) (base : Word width) (capacity : Nat) (limit draw : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (stack : StackState width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run width base limit frame scratch draw inputs state ready hword
    let expected:=WordHashPhysicalHistory.start base.val limit draw frame scratch inputs physical.core
    ∃ control : WordHashPhysicalControl.State width,Rep actual.1.1.current.control control ∧
      actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=expected.core.store.heap a := by
  obtain ⟨_,control,rep,_,_,_,_,frameEq,heapEq⟩:=run_refines width base capacity limit draw frame heap scratch inputs stack
    state ready hword input physical h cache owned represented memory layout limitSize space
  have original:=WordHashPhysicalHistory.start_agrees base.val capacity limit draw frame heap scratch inputs stack physical.core
    represented memory layout limitSize space
  refine ⟨control,rep,frameEq.trans original.1.symm,?_⟩
  intro a ha
  exact (heapEq a ha).trans (original.2 a ha).symm
end DynamicLexBFS.WordHashCommonBackendOwnedInitializedHistory
