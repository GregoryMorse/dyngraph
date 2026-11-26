module
public import WordHashCommonBackendOwnedInitializeFull
public import WordHashCommonBackendOwnedNativeContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeContinuation
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedNativeContinuation (witnessStack witness_rep)

attribute [local irreducible] WordHashPhysicalInitialize.raw WordHashPhysicalInitialize.initial

theorem physical_frame {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (represented : WordHashPhysicalStack.Rep base capacity stack physical)
    (memory : ∀ a,WordHashPhysicalStack.outside base capacity a→stack.store.heap a=heap a)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalInitialize.raw base draw frame (WordHashPhysicalStepEntry.enter limit frame scratch draw physical)).frame=
      WordHashErasedHistory.initializeWords draw frame := by
  have entered:=WordHashPhysicalStepEntry.enter_refines base capacity limit frame heap scratch draw stack physical represented memory
  have initialized:=WordHashPhysicalInitialize.raw_refines base capacity draw frame _ _ entered fits space
  exact initialized.2.trans (WordHashInteriorInitialize.result draw frame _)

theorem physical_prefix {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (represented : WordHashPhysicalStack.Rep base capacity stack physical)
    (memory : ∀ a,WordHashPhysicalStack.outside base capacity a→stack.store.heap a=heap a)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    WordHashPhysicalStack.StackRep base stack.words
      (WordHashPhysicalInitialize.initial base limit draw frame scratch physical).store.heap := by
  have initialized:=WordHashPhysicalInitialize.initial_refines base capacity limit draw frame heap scratch stack physical represented memory fits space
  have words:=WordHashInteriorHistoryCost.initial_words limit heap draw frame scratch stack
  generalize computed : WordHashInteriorHistoryCost.initialRaw limit heap draw frame scratch stack=logical at initialized words
  have stored:=initialized.stack
  rw [words] at stored
  exact stored

attribute [local irreducible] WordHashCommonBackendOwnedInitializeFull.run WordHashCommonBackendOwnedInitializeFull.reference

theorem reference_frame (width : Nat) (base : Word width) (capacity : Nat) (limit draw : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (stack : StackState width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (fits : base.val+capacity<2^width) (space : stack.words.length+79≤capacity) :
    (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).2=
      WordHashErasedHistory.initializeWords draw frame := by
  have actual:=WordHashCommonBackendOwnedInitializeFull.reference_actual width base limit frame scratch draw input physical
  exact (congrArg Prod.snd actual).trans (physical_frame base.val capacity limit draw frame heap scratch stack physical.core represented memory fits space)

theorem initialize_continuation (width : Nat) (base : Word width) (capacity : Nat) (limit draw : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width) (stack : StackState width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
    ∃ control : WordHashPhysicalControl.State width,
      Rep actual.1.1.current.control control ∧ Cache width actual.1.1.current.control.bank.bank.backend ∧
      OwnedRep actual.1.1 (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical) ∧
      WordHashPhysicalStack.Rep base.val capacity (witnessStack stack.words heap control.core) control.core ∧
      actual.1.2=WordHashErasedHistory.initializeWords draw frame ∧
      control.core=WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core ∧
      control.core.sp=physical.core.sp ∧ actual.2≤WordHashCommonBackendOwnedInitializeFull.bound ∧
      WordHashPhysicalInvariant.Sound limit actual.1.2 heap := by
  let actual:=WordHashCommonBackendOwnedInitializeFull.run width base limit frame scratch draw state
  let expected:=WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical
  have result:=WordHashCommonBackendOwnedInitializeFull.run_correct_cost width base limit frame scratch draw state input physical h cache owned hword
  have nextReady:=WordHashCommonBackendOwnedInitializeFull.run_ready width base limit frame scratch draw state ready hword
  obtain ⟨_,control,rep,_,same⟩:=WordHashCommonBackendCoreUnique.ready_for_core width actual.1.1 expected.1.core nextReady result.1.1
  have nativeActual:=WordHashCommonBackendOwnedInitializeFull.reference_actual width base limit frame scratch draw input physical
  have coreEq : control.core=WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core :=
    same.trans (congrArg Prod.fst nativeActual)
  have frameEq : actual.1.2=WordHashErasedHistory.initializeWords draw frame :=
    result.2.2.2.1.trans (reference_frame width base capacity limit draw frame heap scratch stack input physical represented memory layout.fits (by omega))
  have returnedSP : control.core.sp=physical.core.sp :=
    (congrArg (fun core : WordHashPhysicalStack.State width=>core.sp) coreEq).trans
      (WordHashPhysicalInitialize.initial_returns_sp base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega))
  have returnedPrefix : WordHashPhysicalStack.StackRep base.val stack.words control.core.store.heap := by
    rw [coreEq]
    exact physical_prefix base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega)
  have initialView:=WordHashPhysicalInitialize.initial_view base.val capacity limit draw frame heap scratch stack physical.core represented memory layout.fits (by omega)
  have returnedHeap : ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=heap a := by
    intro a ha
    rw [coreEq]
    exact initialView.2 a ha
  have stackRep:=witness_rep base.val capacity stack.words heap control.core
    (by rw [returnedSP];exact represented.height) represented.fits returnedPrefix returnedHeap
  have hw : 0<width := by have bound:=hword;cases width <;> simp_all
  have hspace : 14*limit.val+7<2^width := by have fits:=layout.fits;have past:=layout.pastBanks;omega
  have sound : WordHashPhysicalInvariant.Sound limit actual.1.2 heap := by
    rw [frameEq]
    exact WordHashPhysicalInvariant.initial_sound hw limit draw frame heap limitSize hspace
  exact ⟨control,rep,result.2.1,result.2.2.1,stackRep,frameEq,coreEq,returnedSP,result.2.2.2.2,sound⟩
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeContinuation
