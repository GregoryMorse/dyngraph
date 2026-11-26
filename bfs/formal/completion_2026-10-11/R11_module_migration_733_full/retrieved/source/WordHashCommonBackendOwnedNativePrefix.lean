module
public import WordHashProtectedCallPrefix
public import WordHashCommonBackendOwnedNativeCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativePrefix
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

theorem front_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width→Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) :
    (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.words=stack.words := by
  unfold WordHashPhysicalLifecycle.frontRaw
  rw [WordHashPhysicalLifecycle.ready_words,WordHashPhysicalProducer.start_words]

theorem caller_prefix_sp {width : Nat} (base : Nat) (words : List (Word width))
    (code : WordHashCallerIR.Code) (physical : WordHashPhysicalStack.State width)
    («prefix» : WordHashPhysicalStack.StackRep base words physical.store.heap) :
    WordHashPhysicalStack.StackRep base words (WordHashPhysicalCaller.raw code physical).store.heap ∧
      (WordHashPhysicalCaller.raw code physical).sp=physical.sp := by
  refine ⟨?_,rfl⟩
  simpa only [WordHashPhysicalCaller.raw_reference,WordHashPhysicalCaller.run_heap] using «prefix»

theorem finish_prefix_sp {width : Nat} (base : Nat) (words : List (Word width))
    (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width)
    (physical : WordHashPhysicalStack.State width) («prefix» : WordHashPhysicalStack.StackRep base words physical.store.heap) :
    WordHashPhysicalStack.StackRep base words (WordHashPhysicalStep.finish limit scratch raw frame physical).store.heap ∧
      (WordHashPhysicalStep.finish limit scratch raw frame physical).sp=physical.sp := by
  refine ⟨?_,rfl⟩
  rw [WordHashPhysicalStep.finish_retains_ram]
  exact «prefix»

attribute [local irreducible] WordHashCommonBackendOwnedFrontend.reference
  WordHashCommonBackendOwnedProtectedCall.reference
  WordHashPhysicalLifecycle.frontRaw

theorem reference_prefix_sp (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width)
    (heap : Word width→Word width) (stack : StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let output:=WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical
    WordHashPhysicalStack.StackRep base.val stack.words output.core.store.heap ∧ output.core.sp=physical.core.sp := by
  let front:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  let logical:=WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack
  have actual:=WordHashCommonBackendOwnedFrontend.reference_actual width base limit frame scratch raw physical hword
  have core : front.1.core=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core := congrArg Prod.fst actual
  have next : front.2=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next := congrArg Prod.snd actual
  have refined:=WordHashPhysicalLifecycle.front_refines base.val capacity limit frame heap scratch raw stack physical.core
    represented memory geometry.fits (by omega)
  have frontRep : WordHashPhysicalStack.Rep base.val capacity logical.core front.1.core := by rw [core];exact refined.1
  have «prefix» : WordHashPhysicalStack.StackRep base.val stack.words front.1.core.store.heap := by
    have words : logical.core.words=stack.words := front_words limit frame heap scratch raw stack
    have stored:=frontRep.stack
    rw [words] at stored
    exact stored
  have sp : front.1.core.sp=physical.core.sp :=
    (congrArg (fun value : WordHashPhysicalStack.State width=>value.sp) core).trans
      (WordHashPhysicalLifecycle.front_returns_sp base.val capacity limit frame heap scratch raw stack physical.core
        represented memory geometry.fits (by omega))
  change WordHashPhysicalStack.StackRep base.val stack.words
      (WordHashCommonBackendOwnedDispatch.reference base limit scratch edit front.2 front.1).core.store.heap ∧
    (WordHashCommonBackendOwnedDispatch.reference base limit scratch edit front.2 front.1).core.sp=physical.core.sp
  cases choice : front.2 with
  | none =>
    have result:=caller_prefix_sp base.val stack.words WordHashCallerIR.restoreCode front.1.core «prefix»
    exact ⟨result.1,result.2.trans sp⟩
  | some frame' =>
    have admitted:=WordHashPhysicalAdmission.front_admits_core base.val capacity limit heap frame frame' scratch raw stack physical.core
      represented memory geometry limits space (next.symm.trans choice)
    let args:=WordHashCommonBackendOwnedEditArguments.arguments limit frame' scratch edit
    let kind:=WordHashCommonBackendOwnedEditArguments.kind edit
    have fields:=WordHashCommonBackendOwnedEditArguments.static_fields width limit frame' scratch edit
    have argGeo : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame := by
      rw [fields.1,fields.2.1];exact admitted.1
    have argBudget : WordHashPhysicalStepEntry.Budget capacity logical.core.words args.frame := by
      rw [fields.2.1]
      exact admitted.2.1
    have heapRep : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.core.store.heap a=heap a := by
      simp only [logical,WordHashPhysicalAdmission.front_heap]
      intro a _;trivial
    have called:=WordHashProtectedCallPrefix.reference_prefix base capacity kind args heap logical.core front.1 frontRep heapRep argGeo argBudget
    have calledSP:=WordHashProtectedCallReference.registers_and_sp base capacity kind args heap logical.core front.1 frontRep heapRep argGeo argBudget
    have originalPrefix : WordHashPhysicalStack.StackRep base.val stack.words
        (WordHashCommonBackendOwnedProtectedCall.reference base kind args front.1).core.store.heap := by
      have words : logical.core.words=stack.words := front_words limit frame heap scratch raw stack
      rw [words] at called
      exact called
    let input:=WordHashCommonBackendOwnedProtectedFinish.calledInput base kind args front.1
    have finished:=finish_prefix_sp base.val stack.words input.limit input.packet input.value input.frame
      (WordHashCommonBackendOwnedProtectedCall.reference base kind args front.1).core originalPrefix
    exact ⟨finished.1,finished.2.trans (calledSP.2.trans sp)⟩

theorem run_prefix_sp (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    let actual:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
    let cfg:=WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget
    WordHashPhysicalStack.StackRep base.val stack.words
      (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).heap ∧
      actual.1.1.current.control.bank.bank.backend.extra .sp=WordHashCommonRAM.data cfg physical.core.sp := by
  have result:=(WordHashCommonBackendOwnedNativeCall.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned).1
  have «prefix»:=reference_prefix_sp width base capacity limit frame scratch edit raw physical hword heap stack represented memory geometry limits space
  obtain ⟨_,_,encoded⟩:=result.represented
  have store:=WordHashCommonBackendRepresentation.store_project encoded.memory
  simp only [WordHashCommonBackendOwnedNativeCall.asStep] at store
  refine ⟨?_,(encoded.fields .sp).trans (congrArg (WordHashCommonRAM.data _) «prefix».2)⟩
  exact Eq.mpr (congrArg (fun value : WordHashFlatCaller.Store width=>
    WordHashPhysicalStack.StackRep base.val stack.words value.heap) store) «prefix».1

end DynamicLexBFS.WordHashCommonBackendOwnedNativePrefix
