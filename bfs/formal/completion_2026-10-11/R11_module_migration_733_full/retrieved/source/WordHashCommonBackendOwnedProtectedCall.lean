module
public import WordHashCommonBackendOwnedProtectedProgram

@[expose] public section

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
open WordHashCommonBackendOwnedCoreResult (Spec)

def savedPhysical {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth := WordHashCommonBackendOwnedStack.reference base saveCode physical

def calledPhysical {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashCommonBackendOwnedCoreCall.reference base kind args (savedPhysical base physical)

def reference {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  let called:=calledPhysical base kind args physical
  {called with core:=WordHashPhysicalStack.run base.val restoreCode called.core}

def outputInput {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedCoreCall.outputInput base kind args (savedPhysical base physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  56*saveCode.length+WordHashCommonBackendOwnedCoreCall.charge base kind args (savedPhysical base physical)+56*restoreCode.length

theorem reference_heap (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base kind args physical).core.store.heap=(calledPhysical base kind args physical).core.store.heap :=
  WordHashProtectedStackCode.restore_heap base.val WordHashCallerLayout.locations (calledPhysical base kind args physical).core

theorem charge_eq (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    charge base kind args physical=13272+WordHashCommonBackendOwnedCoreCall.charge base kind args (savedPhysical base physical) := by
  have saved : saveCode.length=79 :=
    (WordHashProtectedStackCode.save_length WordHashCallerLayout.locations).trans WordHashCallerLayout.location_count
  have restored : restoreCode.length=158 := by
    change (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations).length=158
    rw [WordHashProtectedStackCode.restore_length,WordHashCallerLayout.location_count]
  unfold charge
  rw [saved,restored]
  exact Nat.add_right_comm (56*79)
    (WordHashCommonBackendOwnedCoreCall.charge base kind args (savedPhysical base physical)) (56*158)

attribute [local irreducible] WordHashCommonBackendOwnedCoreCall.run WordHashCommonBackendOwnedStack.profile

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) :
    Spec dataWidth (run dataWidth base kind args state ready hword) (reference base kind args physical)
      (outputInput base kind args physical) (charge base kind args physical) := by
  have saved:=WordHashCommonBackendOwnedStack.profile_correct_cost dataWidth base saveCode
    (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state oldInput physical h cache owned
  have called:=WordHashCommonBackendOwnedCoreCall.run_correct_cost dataWidth base kind args
    (save dataWidth base state).1 (save_ready dataWidth base state ready) hword oldInput
    (savedPhysical base physical) saved.1 saved.2.1 saved.2.2.1
  have restored:=WordHashCommonBackendOwnedCoreStack.profile_correct_cost dataWidth base restoreCode
    (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations)
    (calling dataWidth base kind args state ready hword).1.1
    (outputInput base kind args physical) (calledPhysical base kind args physical).core
    called.represented called.cached called.owned
  have fields:=run_fields dataWidth base kind args state ready hword
  refine ⟨?_,?_,?_,called.frame,?_,?_,?_⟩
  · rw [fields.1];exact restored.1
  · rw [fields.1];exact restored.2.1
  · rw [fields.1];exact restored.2.2.1
  · exact called.heap.trans (reference_heap dataWidth base kind args physical).symm
  · rw [fields.2.1];exact called.accepted
  · rw [fields.2.2]
    exact Nat.add_le_add (Nat.add_le_add saved.2.2.2 called.charged) restored.2.2.2

end DynamicLexBFS.WordHashCommonBackendOwnedProtectedCall
