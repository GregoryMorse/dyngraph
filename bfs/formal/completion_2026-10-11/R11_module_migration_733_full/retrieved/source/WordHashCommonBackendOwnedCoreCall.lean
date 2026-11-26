module
public import WordHashCommonBackendMarshalObservation
public import WordHashCommonBackendOwnedCoreResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCoreCall
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge)

theorem core_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend := by
  obtain ⟨cache,_,physical,h,_⟩:=ready
  exact ⟨cache,physical.core,h.1⟩

def run (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let staged:=WordHashCommonBackendOwnedMarshal.run dataWidth args state
  let called:=WordHashCommonBackendOwnedCore.run dataWidth base kind staged.1
    (core_ready dataWidth staged.1 (WordHashCommonBackendOwnedMarshal.run_ready dataWidth args state ready)) hword
  addCharge staged.2 called

def reference {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashCommonBackendOwnedCore.reference base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core

def outputInput {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedCore.outputInput base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core

def charge {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  648+WordHashCommonBackendOwnedCore.charge base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core

attribute [local irreducible] WordHashCommonBackendOwnedCore.run WordHashCommonBackendOwnedMarshal.run

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) :
    Spec dataWidth (run dataWidth base kind args state ready hword) (reference base kind args physical)
      (outputInput base kind args physical) (charge base kind args physical) := by
  have staged:=WordHashCommonBackendOwnedMarshal.run_correct_cost dataWidth args state oldInput physical h cache owned
  have called:=WordHashCommonBackendOwnedCore.run_correct_cost dataWidth base kind
    (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
    (core_ready dataWidth (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
      (WordHashCommonBackendOwnedMarshal.run_ready dataWidth args state ready)) hword
    (WordHashCommonBackendOwnedMarshal.reference args physical).core staged.1.1 staged.2.1
  exact WordHashCommonBackendOwnedCoreResult.add_charge_correct dataWidth
    (WordHashCommonBackendOwnedMarshal.run dataWidth args state).2 648 _ _ _ _ staged.2.2.2 called

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base kind args state ready hword).1.1 := by
  change Ready dataWidth (addCharge (WordHashCommonBackendOwnedMarshal.run dataWidth args state).2
    (WordHashCommonBackendOwnedCore.run dataWidth base kind (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
      (core_ready dataWidth (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
        (WordHashCommonBackendOwnedMarshal.run_ready dataWidth args state ready)) hword)).1.1
  rw [(WordHashCommonBackendOwnedCoreResult.add_charge_fields _ _).1]
  exact WordHashCommonBackendOwnedCore.run_ready dataWidth base kind (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
    (core_ready dataWidth (WordHashCommonBackendOwnedMarshal.run dataWidth args state).1
      (WordHashCommonBackendOwnedMarshal.run_ready dataWidth args state ready)) hword

theorem run_observes_original_core (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (kind : Edit)
    (args : Arguments dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) (heap : Word dataWidth→Word dataWidth) (stack : WordHashInteriorUnlinkCost.StackState dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words args.frame) :
    let actual:=run dataWidth base kind args state ready hword
    let expected:=WordHashPhysicalCore.execute base.val args.limit args.frame args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) physical.core
    (outputInput base kind args physical).frame=expected.frame ∧ actual.1.2=expected.accepted ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→
        (WordHashCommonFrontends.project (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
          actual.1.1.current.control.bank.bank.backend.machine.core.memory).heap a=expected.core.store.heap a := by
  have native:=run_correct_cost dataWidth base kind args state ready hword oldInput physical h cache owned
  have same:=WordHashCommonBackendMarshalObservation.core_agrees dataWidth base capacity kind args heap stack physical
    represented memory geometry space
  have store : WordHashCommonFrontends.project (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
      (run dataWidth base kind args state ready hword).1.1.current.control.bank.bank.backend.machine.core.memory=
      (reference base kind args physical).core.store := by
    obtain ⟨_,_,rep⟩:=native.represented
    exact WordHashCommonBackendRepresentation.store_project rep.memory
  refine ⟨native.frame.trans same.1,native.accepted.trans same.2.1,?_⟩
  intro a ha
  rw [store]
  exact same.2.2 a ha

end DynamicLexBFS.WordHashCommonBackendOwnedCoreCall
