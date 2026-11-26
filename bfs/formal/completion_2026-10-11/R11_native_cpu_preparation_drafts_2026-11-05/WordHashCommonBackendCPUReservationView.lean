module
public import WordHashCommonBackendCPUReservationCode
public import WordHashCommonBackendOwnedReservationView

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReservationView
open WordHashLookupPacket (Word word)
open WordHashWordProgram (Meta Context)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def source : Meta→WordHashInteriorUnlinkCost.Source
  | .start => .register (.argument .capacity)
  | .capacity => .register (.parameter .salt)
  | .initialized => .register (.argument .initialized)
  | .live => .register (.argument .live)

def put {dataWidth : Nat} (ctx : Context dataWidth) (field : Meta) (value : Word dataWidth) : Context dataWidth :=
  match field with
  | .start => {ctx with start:=value}
  | .capacity => {ctx with capacity:=value}
  | .initialized => {ctx with initialized:=value}
  | .live => {ctx with live:=value}

def fields : List Meta := [.start,.capacity,.initialized,.live]
def initial (dataWidth : Nat) : Context dataWidth := ⟨word dataWidth 0,word dataWidth 0,word dataWidth 0,word dataWidth 0⟩
def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUReadFields.run dataWidth source put fields (initial dataWidth) state valid
def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUReadFields.charge dataWidth source put fields (initial dataWidth) state valid

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state valid).1 input physical ∧ (run dataWidth state valid).2=WordHashPhysicalPreparation.reservationView physical.core ∧ charge dataWidth state valid≤160 := by
  have result:=WordHashCommonBackendCPUReadFields.correct_cost dataWidth source put fields (initial dataWidth) state valid view input physical bank control cache owned
  have same : WordHashCommonBackendCPUReadFields.output dataWidth source put physical fields (initial dataWidth)=WordHashPhysicalPreparation.reservationView physical.core := rfl
  exact ⟨result.1,result.2.1.trans same,result.2.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUReadFields.valid_after dataWidth source put fields (initial dataWidth) state valid

end DynamicLexBFS.WordHashCommonBackendCPUReservationView
