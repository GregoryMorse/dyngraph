import WordHashProtectedCallObservation
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProtectedCall
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] run

theorem run_returns_caller_state (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (kind : Edit)
    (args : Arguments dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) (heap : Word dataWidth→Word dataWidth) (stack : WordHashInteriorUnlinkCost.StackState dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    let actual:=run dataWidth base kind args state ready hword
    let cfg:=WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget
    (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).registers=
      physical.core.store.registers ∧
    actual.1.1.current.control.bank.bank.backend.extra .sp=WordHashCommonRAM.data cfg physical.core.sp := by
  have native:=run_correct_cost dataWidth base kind args state ready hword oldInput physical h cache owned
  have preserved:=WordHashProtectedCallReference.registers_and_sp base capacity kind args heap stack physical
    represented memory geometry space
  obtain ⟨_,_,rep⟩:=native.represented
  have store:=WordHashCommonBackendRepresentation.store_project rep.memory
  refine ⟨(congrArg (fun store : WordHashFlatCaller.Store dataWidth=>store.registers) store).trans preserved.1,?_⟩
  exact (rep.fields .sp).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)) preserved.2)

theorem run_observes_protected (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (kind : Edit)
    (args : Arguments dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) (heap : Word dataWidth→Word dataWidth) (stack : WordHashInteriorUnlinkCost.StackState dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    let actual:=run dataWidth base kind args state ready hword
    let expected:=WordHashPhysicalStepEntry.protectedCore base.val args.limit args.frame args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) physical.core
    (outputInput base kind args physical).frame=expected.frame ∧ actual.1.2=expected.accepted ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→
        (WordHashCommonFrontends.project (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
          actual.1.1.current.control.bank.bank.backend.machine.core.memory).heap a=expected.core.store.heap a := by
  have native:=run_correct_cost dataWidth base kind args state ready hword oldInput physical h cache owned
  have same:=WordHashProtectedCallObservation.agrees base capacity kind args heap stack physical represented memory geometry space
  have store : WordHashCommonFrontends.project (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
      (run dataWidth base kind args state ready hword).1.1.current.control.bank.bank.backend.machine.core.memory=
      (reference base kind args physical).core.store := by
    obtain ⟨_,_,rep⟩:=native.represented
    exact WordHashCommonBackendRepresentation.store_project rep.memory
  refine ⟨native.frame.trans same.1,native.accepted.trans same.2.1,?_⟩
  intro a ha
  rw [store]
  exact same.2.2 a ha

end DynamicLexBFS.WordHashCommonBackendOwnedProtectedCall
