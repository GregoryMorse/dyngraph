module
public import WordHashCommonBackendOwnedNativePrefix
public import WordHashPhysicalHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativeContinuation
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def witnessStack {width : Nat} (words : List (Word width)) (heap : Word width→Word width)
    (physical : WordHashPhysicalStack.State width) : StackState width :=
  {store:=⟨physical.store.registers,heap⟩,words:=words,saved:=physical.saved,cursor:=physical.cursor}

theorem witness_rep {width : Nat} (base capacity : Nat) (words : List (Word width)) (heap : Word width→Word width)
    (physical : WordHashPhysicalStack.State width) (height : physical.sp.val=base+words.length)
    (fits : words.length≤capacity) («prefix» : WordHashPhysicalStack.StackRep base words physical.store.heap)
    (memory : ∀ a,WordHashPhysicalStack.outside base capacity a→physical.store.heap a=heap a) :
    WordHashPhysicalStack.Rep base capacity (witnessStack words heap physical) physical :=
  ⟨rfl,rfl,rfl,height,fits,«prefix»,memory⟩

theorem reference_public (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    let reference:=WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical
    let expected:=WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core
    reference.frame=expected.frame ∧ reference.accepted=expected.accepted ∧
      reference.core.store.registers=expected.core.store.registers ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→reference.core.store.heap a=expected.core.store.heap a := by
  have spec:=WordHashCommonBackendOwnedNativeStep.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned
  have observed:=WordHashCommonBackendOwnedNativeStepObservation.run_observes_step width base capacity limit frame scratch edit raw state ready hword
    input physical h cache owned heap stack represented memory geometry limits space
  obtain ⟨_,_,encoded⟩:=spec.represented
  have store:=WordHashCommonBackendRepresentation.store_project encoded.memory
  refine ⟨spec.frame.symm.trans observed.1,spec.accepted.symm.trans observed.2.1,?_,?_⟩
  · exact (congrArg (fun value : WordHashFlatCaller.Store width=>value.registers) store).symm.trans observed.2.2.1
  · intro a ha
    exact (congrArg (fun value : WordHashFlatCaller.Store width=>value.heap a) store).symm.trans (observed.2.2.2.2 a ha)

attribute [local irreducible] WordHashCommonBackendOwnedNativeCall.run
  WordHashCommonBackendOwnedNativeStep.reference WordHashPhysicalStep.execute
  WordHashInteriorStepCost.executeRaw

theorem call_continuation (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
    ∃ control : WordHashPhysicalControl.State width,
      Rep actual.1.1.current.control control ∧ Cache width actual.1.1.current.control.bank.bank.backend ∧
      OwnedRep actual.1.1 (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical) ∧
      WordHashPhysicalCore.ResultRep base.val capacity
        (witnessStack stack.words expected.2.heap control.core,expected.2)
        ⟨control.core,actual.1.2.1,actual.1.2.2⟩ ∧
      actual.2≤WordHashCommonBackendOwnedNativeCall.bound base limit frame scratch edit raw physical ∧
      control.core.sp=physical.core.sp := by
  let actual:=WordHashCommonBackendOwnedNativeCall.run width base limit frame scratch edit raw state ready hword
  let reference:=WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical
  let expected:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack
  have result:=WordHashCommonBackendOwnedNativeCall.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned
  have nextReady:=WordHashCommonBackendOwnedNativeCall.run_ready width base limit frame scratch edit raw state ready hword
  obtain ⟨_,control,rep,_,same⟩:=WordHashCommonBackendCoreUnique.ready_for_core width actual.1.1 reference.core nextReady result.1.represented
  have visible:=reference_public width base capacity limit frame scratch edit raw state ready hword input physical h cache owned
    heap stack represented memory geometry limits space
  have «prefix»:=WordHashCommonBackendOwnedNativePrefix.reference_prefix_sp width base capacity limit frame scratch edit raw physical hword
    heap stack represented memory geometry limits space
  have original:=WordHashPhysicalStep.execute_refines base.val capacity limit frame heap scratch edit raw stack physical.core
    represented memory geometry limits space
  have returnedSP : control.core.sp=physical.core.sp := (congrArg (fun core : WordHashPhysicalStack.State width=>core.sp) same).trans «prefix».2
  have returnedPrefix : WordHashPhysicalStack.StackRep base.val stack.words control.core.store.heap := by
    rw [same];exact «prefix».1
  have returnedHeap : ∀ a,WordHashPhysicalStack.outside base.val capacity a→control.core.store.heap a=expected.2.heap a := by
    intro a ha
    rw [same]
    exact (visible.2.2.2 a ha).trans (original.heap a ha)
  have stackRep:=witness_rep base.val capacity stack.words expected.2.heap control.core
    (by rw [returnedSP];exact represented.height) represented.fits returnedPrefix returnedHeap
  refine ⟨control,rep,result.1.cached,result.1.owned,?_,result.1.charged,returnedSP⟩
  exact ⟨stackRep,result.2.trans (visible.1.trans original.frame),
    result.1.accepted.trans (visible.2.1.trans original.accepted),returnedHeap⟩

end DynamicLexBFS.WordHashCommonBackendOwnedNativeContinuation
