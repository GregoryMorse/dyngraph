module
public import WordHashCommonBackendCPUReadFields
public import WordHashCommonBackendOwnedFrameRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFrameRead
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def source (field : WordHashFrameReadProgram.Field) : WordHashInteriorUnlinkCost.Source := .register (.frame .current field)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReadFields.run dataWidth source WordHashFrameReadProgram.put WordHashCallerIR.fields (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth) state valid

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReadFields.charge dataWidth source WordHashFrameReadProgram.put WordHashCallerIR.fields (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth) state valid

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state valid).1 input physical ∧
      (run dataWidth state valid).2=(WordHashFlatABI.view physical.core.store).frame ∧ charge dataWidth state valid≤600 := by
  have result:=WordHashCommonBackendCPUReadFields.correct_cost dataWidth source WordHashFrameReadProgram.put WordHashCallerIR.fields
    (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth) state valid view input physical bank control cache owned
  have same : WordHashCommonBackendCPUReadFields.output dataWidth source WordHashFrameReadProgram.put physical WordHashCallerIR.fields
      (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth)=(WordHashFlatABI.view physical.core.store).frame := rfl
  exact ⟨result.1,result.2.1.trans same,result.2.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUReadFields.valid_after dataWidth source WordHashFrameReadProgram.put WordHashCallerIR.fields (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth) state valid

end DynamicLexBFS.WordHashCommonBackendCPUFrameRead
