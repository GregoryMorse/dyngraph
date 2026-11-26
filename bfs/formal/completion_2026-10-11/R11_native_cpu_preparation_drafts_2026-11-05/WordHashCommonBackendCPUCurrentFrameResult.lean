module
public import WordHashCommonBackendCPUCurrentFrame
public import WordHashCommonBackendOwnedCurrentFrameResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCurrentFrameResult
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedCurrentFrameInput (Action)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCurrentFrame.run WordHashCommonBackendCPUFrameRead.run

def run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUFrameRead.run dataWidth (WordHashCommonBackendCPUCurrentFrame.run dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth action state valid)

def charge (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCurrentFrame.charge dataWidth action state valid+
    WordHashCommonBackendCPUFrameRead.charge dataWidth (WordHashCommonBackendCPUCurrentFrame.run dataWidth action state valid)
      (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth action state valid)

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth action state valid).1 input (WordHashCommonBackendOwnedCurrentFrameResult.reference action physical).1 ∧
      (run dataWidth action state valid).2=(WordHashCommonBackendOwnedCurrentFrameResult.reference action physical).2 ∧ charge dataWidth action state valid≤WordHashCommonROMNativeCall.allowance+2560 := by
  have changed:=WordHashCommonBackendCPUCurrentFrame.correct_cost dataWidth action state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=changed.1
  have read:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth (WordHashCommonBackendCPUCurrentFrame.run dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth action state valid) middle input (WordHashCommonBackendOwnedCurrentFrame.reference action physical) b c k o
  have scalar (a b allowance : Nat) (ha : a≤allowance+1960) (hb : b≤600) : a+b≤allowance+2560 := by as_aux_lemma => omega
  exact ⟨read.1,read.2.1,scalar _ _ _ changed.2 read.2.2⟩

theorem valid_after (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth action state valid).1 :=
  WordHashCommonBackendCPUFrameRead.valid_after dataWidth (WordHashCommonBackendCPUCurrentFrame.run dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth action state valid)

end DynamicLexBFS.WordHashCommonBackendCPUCurrentFrameResult
