module
public import WordHashCommonBackendOwnedNativeStep
public import WordHashCommonBackendOwnedAcceptedObservation
public import WordHashPhysicalAdmission

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativeStepObservation
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge)
open WordHashCallerIngress (Input)

def Observes (width base capacity : Nat) (actual : (State width×Bool)×Nat)
    (input : Input width) (expected : WordHashPhysicalCore.Outcome width) : Prop :=
  let cfg:=WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget
  input.frame=expected.frame ∧ actual.1.2=expected.accepted ∧
    (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).registers=
      expected.core.store.registers ∧
    actual.1.1.current.control.bank.bank.backend.extra .sp=WordHashCommonRAM.data cfg expected.core.sp ∧
    ∀ a,WordHashPhysicalStack.outside base capacity a→
      (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).heap a=
        expected.core.store.heap a

theorem of_spec (width base capacity : Nat) (actual : (State width×Bool)×Nat)
    (input : Input width) (expected : WordHashPhysicalCore.Outcome width) (budget : Nat)
    (spec : Spec width actual expected input budget) : Observes width base capacity actual input expected := by
  obtain ⟨_,_,encoded⟩:=spec.represented
  have store:=WordHashCommonBackendRepresentation.store_project encoded.memory
  refine ⟨spec.frame,spec.accepted,?_,encoded.fields .sp,?_⟩
  · exact congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) store
  · intro a _
    exact congrArg (fun store : WordHashFlatCaller.Store width=>store.heap a) store

theorem add_charge (width base capacity prior : Nat) (actual : (State width×Bool)×Nat)
    (input : Input width) (expected : WordHashPhysicalCore.Outcome width)
    (observed : Observes width base capacity actual input expected) :
    Observes width base capacity (addCharge prior actual) input expected := observed

attribute [local irreducible] WordHashCommonBackendOwnedFrontend.run
  WordHashCommonBackendOwnedFrontend.reference WordHashCommonBackendOwnedAccepted.run
  WordHashCommonBackendOwnedRejected.run WordHashPhysicalStep.execute

theorem run_observes_step (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : WordHashInteriorUnlinkCost.StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    Observes width base.val capacity
      (WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword)
      (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core) := by
  let front:=WordHashCommonBackendOwnedFrontend.run width base limit frame scratch raw state
  let frontReady:=WordHashCommonBackendOwnedFrontend.run_ready width base limit frame scratch raw state ready hword
  let expected:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  let logical:=WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack
  have prepared:=WordHashCommonBackendOwnedFrontend.run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  have actual:=WordHashCommonBackendOwnedFrontend.reference_actual width base limit frame scratch raw physical hword
  have core : expected.1.core=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core :=
    congrArg Prod.fst actual
  have next : expected.2=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next :=
    congrArg Prod.snd actual
  have sameReady : (⟨expected.1.core,expected.2⟩ : WordHashPhysicalLifecycle.Ready width)=
      WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core :=
    congrArg (fun pair : WordHashPhysicalStack.State width×Option (Frame width)=>
      (⟨pair.1,pair.2⟩ : WordHashPhysicalLifecycle.Ready width)) actual
  have target : WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core=
      WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨expected.1.core,expected.2⟩ := by
    unfold WordHashPhysicalStep.execute
    rw [sameReady]
  rw [target]
  change Observes width base.val capacity
    (addCharge front.2 (WordHashCommonBackendOwnedDispatch.run width base limit scratch edit front.1.2 front.1.1 frontReady hword))
    (WordHashCommonBackendOwnedDispatch.outputInput base limit scratch edit expected.2 expected.1)
    (WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨expected.1.core,expected.2⟩)
  have option : front.1.2=expected.2 := prepared.2.2.2.1
  rw [option]
  cases choice : expected.2 with
  | none =>
    have spec:=WordHashCommonBackendOwnedRejected.run_correct_cost width front.1.1
      (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical) expected.1
      prepared.1 prepared.2.1 prepared.2.2.1
    have observed:=of_spec width base.val capacity _ _ _ _ spec
    rw [WordHashCommonBackendOwnedRejected.reference_dispatch width base.val limit scratch edit raw expected.1] at observed
    exact add_charge width base.val capacity front.2 _ _ _
      (add_charge width base.val capacity 1 _ _ _ observed)
  | some frame' =>
    have refined:=WordHashPhysicalLifecycle.front_refines base.val capacity limit frame heap scratch raw stack physical.core
      represented memory geometry.fits (by omega)
    have stackRep : WordHashPhysicalStack.Rep base.val capacity logical.core expected.1.core := by
      rw [core]
      exact refined.1
    have heapRep : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.core.store.heap a=heap a := by
      simp only [logical,WordHashPhysicalAdmission.front_heap]
      intro a _
      trivial
    have admitted:=WordHashPhysicalAdmission.front_admits_core base.val capacity limit heap frame frame' scratch raw stack
      physical.core represented memory geometry limits space (next.symm.trans choice)
    have coreBudget : WordHashPhysicalStepEntry.Budget capacity logical.core.words frame' := by
      simpa only [logical] using admitted.2.1
    have observed : Observes width base.val capacity
        (WordHashCommonBackendOwnedAccepted.run width base limit frame' scratch edit front.1.1 frontReady hword)
        (WordHashCommonBackendOwnedAccepted.outputInput base limit frame' scratch edit expected.1)
        (WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨expected.1.core,some frame'⟩) :=
      WordHashCommonBackendOwnedAcceptedObservation.run_observes_dispatch width base capacity limit frame' scratch edit raw
        front.1.1 frontReady hword (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical)
        expected.1 prepared.1 prepared.2.1 prepared.2.2.1 heap logical.core stackRep heapRep admitted.1 coreBudget
    exact add_charge width base.val capacity front.2 _ _ _
      (add_charge width base.val capacity 1 _ _ _ observed)

theorem run_correct_observed_cost (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : WordHashInteriorUnlinkCost.StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword
    let output:=WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical
    Spec width actual (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical) output
      (WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical) ∧
    Observes width base.val capacity actual output
      (WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core) :=
  ⟨WordHashCommonBackendOwnedNativeStep.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned,
   run_observes_step width base capacity limit frame scratch edit raw state ready hword input physical h cache owned
    heap stack represented memory geometry limits space⟩

end DynamicLexBFS.WordHashCommonBackendOwnedNativeStepObservation
