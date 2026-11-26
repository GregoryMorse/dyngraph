module
public import WordHashCommonBackendAcceptedPhysicalCharge
public import WordHashCommonBackendOwnedNativeStepObservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendNativeStepPhysicalCharge
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashInteriorUnlinkCost (StackState)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedFrontend.reference WordHashCommonBackendOwnedAccepted.charge
  WordHashCommonBackendOwnedRejected.bound WordHashCommonBackendOwnedFrontend.bound
  WordHashPhysicalLifecycle.frontRaw WordHashABIResidentCore.execute WordHashABIResidentStep.execute

def branchWork {width : Nat} (limit : Word width) (heap : Word width→Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) : Option (Frame width)→Nat
  | none => 0
  | some next => (WordHashABIResidentCore.execute limit next heap scratch edit).work

def overhead : Nat := WordHashCommonBackendOwnedFrontend.bound+1+WordHashCommonBackendOwnedRejected.bound
def factor : Nat := WordHashCommonBackendAcceptedPhysicalCharge.factor+overhead

theorem semantic_tail {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width→Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : StackState width) :
    branchWork limit heap scratch edit (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).next+1≤
      (WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  unfold WordHashPhysicalLifecycle.frontRaw WordHashPhysicalProducer.startRaw WordHashPhysicalLifecycle.readyRaw
    WordHashABIResidentStep.execute
  dsimp only
  simp only [WordHashFlatABI.view,WordHashInteriorStepCost.saved_frame,WordHashInteriorProducer.produce_result,
    WordHashErasedProducer.produce_erasure,WordHashInteriorPreparation.result,WordHashErasedPreparation.prepare_erasure,
    WordHashInteriorPreparation.store,WordHashInteriorProducer.produce_store,WordHashInteriorStepCost.normalized_frame,
    ←WordHashErasedResidentIR.run_erasure,WordHashInteriorLifecycle.birth_result,WordHashErasedResidentStep.birth_erasure,
    WordHashInteriorLifecycle.install_result,WordHashErasedResidentStep.install_erasure]
  split <;> simp_all only [branchWork] <;> omega

theorem charge {width : Nat} (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (hword : 7<2^width) (heap : Word width→Word width) (stack : StackState width)
    (physical : WordHashPhysicalControl.State width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical≤
      factor*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  let expected:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  let logical:=WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack
  have actual:=WordHashCommonBackendOwnedFrontend.reference_actual width base limit frame scratch raw physical hword
  have core : expected.1.core=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core :=
    congrArg Prod.fst actual
  have next : expected.2=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next :=
    congrArg Prod.snd actual
  have refined:=WordHashPhysicalLifecycle.front_refines base.val capacity limit frame heap scratch raw stack physical.core
    represented memory geometry.fits (by omega)
  have option : expected.2=logical.next := next.trans refined.2
  have tail:=semantic_tail limit frame heap scratch edit raw stack
  change branchWork limit heap scratch edit logical.next+1≤_ at tail
  rw [←option] at tail
  have positive:=WordHashInteriorStepCost.reference_minimum limit frame heap scratch edit raw
  have fixedPart : overhead≤overhead*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead positive
  change WordHashCommonBackendOwnedFrontend.bound+
    WordHashCommonBackendOwnedDispatch.bound base limit scratch edit expected.2 expected.1≤_
  cases choice : expected.2 with
  | none =>
    unfold WordHashCommonBackendOwnedDispatch.bound
    dsimp only
    unfold factor
    rw [Nat.add_mul]
    unfold overhead at fixedPart ⊢
    omega
  | some nextFrame =>
    have stackRep : WordHashPhysicalStack.Rep base.val capacity logical.core expected.1.core := by
      rw [core]
      exact refined.1
    have heapRep : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.core.store.heap a=heap a := by
      simp only [logical,WordHashPhysicalAdmission.front_heap]
      intro a _
      trivial
    have admitted:=WordHashPhysicalAdmission.front_admits_core base.val capacity limit heap frame nextFrame scratch raw stack
      physical.core represented memory geometry limits space (next.symm.trans choice)
    have coreBudget : WordHashPhysicalStepEntry.Budget capacity logical.core.words nextFrame := by
      simpa only [logical] using admitted.2.1
    have child:=WordHashCommonBackendAcceptedPhysicalCharge.charge base capacity limit nextFrame scratch edit hword
      heap logical.core expected.1 stackRep heapRep admitted.1 coreBudget
    simp only [choice,branchWork] at tail
    have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendAcceptedPhysicalCharge.factor tail)
    unfold WordHashCommonBackendOwnedDispatch.bound
    dsimp only
    unfold factor
    rw [Nat.add_mul]
    unfold overhead at fixedPart ⊢
    omega

theorem native_run_charge (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    (WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword).2≤
      factor*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  have actual:=WordHashCommonBackendOwnedNativeStep.run_correct_cost width base limit frame scratch edit raw state ready hword
    input physical h cache owned
  exact Nat.le_trans actual.charged (charge base capacity limit frame scratch edit raw hword heap stack physical
    represented memory geometry limits space)

theorem correct_observed_word_cost (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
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
    WordHashCommonBackendOwnedNativeStepObservation.Observes width base.val capacity
      (WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword)
      (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core) ∧
    (WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword).2≤
      factor*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work :=
  ⟨WordHashCommonBackendOwnedNativeStepObservation.run_observes_step width base capacity limit frame scratch edit raw
    state ready hword input physical h cache owned heap stack represented memory geometry limits space,
   native_run_charge width base capacity limit frame scratch edit raw state ready hword input physical h cache owned
    heap stack represented memory geometry limits space⟩
end DynamicLexBFS.WordHashCommonBackendNativeStepPhysicalCharge
