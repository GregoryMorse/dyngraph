module
public import WordHashCommonBackendOwnedCandidateCode
public import WordHashPhysicalInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeSeed
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def run (width : Nat) (draw : Word width) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedCandidateCode.run width (word width 2) draw WordHashInteriorInitialize.seedCode state

def reference {width : Nat} (draw : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedCandidateCode.reference (word width 2) draw WordHashInteriorInitialize.seedCode physical

theorem reference_actual (width : Nat) (draw : Word width) (physical : WordHashPhysicalControl.State width) :
    (reference draw physical).core=WordHashPhysicalInitialize.seed draw physical.core := rfl

theorem run_correct_cost (width : Nat) (draw : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width draw state).1.current.control (reference draw physical) ∧
      Cache width (run width draw state).1.current.control.bank.bank.backend ∧
      OwnedRep (run width draw state).1 input ∧ (run width draw state).2≤96 := by
  have result:=WordHashCommonBackendOwnedCandidateCode.run_correct_cost width (word width 2) draw
    WordHashInteriorInitialize.seedCode state input physical h cache owned hword
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2⟩

theorem run_ready (width : Nat) (draw : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) : Ready width (run width draw state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width draw state input physical h cache owned hword
  exact ⟨result.2.1,input,reference draw physical,result.1,result.2.2.1⟩
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeSeed
