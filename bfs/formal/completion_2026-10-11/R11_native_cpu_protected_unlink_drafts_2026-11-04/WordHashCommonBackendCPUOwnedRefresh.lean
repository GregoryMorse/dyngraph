module
public import WordHashCommonBackendCPURefreshFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedRefresh
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCallerIngress (Input)

theorem incoming (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (WordHashCommonBackendCPUInputRefresh.run dataWidth destination state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUInputRefresh.correct_cost dataWidth destination state
    ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact ⟨_,actual.2.1⟩

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPURefreshFront.run dataWidth destination (WordHashCommonBackendCPUInputRefresh.run dataWidth destination state valid)
    (incoming dataWidth destination state valid)

def profile (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth destination state valid,WordHashCommonBackendCPUInputRefresh.charge dataWidth destination state+
    WordHashCommonBackendCPURefreshFront.charge dataWidth destination (WordHashCommonBackendCPUInputRefresh.run dataWidth destination state valid)
      (incoming dataWidth destination state valid))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination state valid) input (WordHashCommonBackendOwnedRefresh.reference destination input physical) ∧
      (profile dataWidth destination state valid).2≤2*WordHashCommonROMNativeCall.allowance+3635 := by
  have prepared:=WordHashCommonBackendCPUInputRefresh.correct_cost dataWidth destination state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  obtain ⟨following,fb,fc,fk,s,frontBound⟩:=WordHashCommonBackendCPURefreshFront.correct_cost dataWidth destination
    (WordHashCommonBackendCPUInputRefresh.run dataWidth destination state valid) (incoming dataWidth destination state valid)
    (WordHashCommonBackendOwnedInput.refreshInput destination input physical) prepared.2.1 middle physical.core b c.1 k
  change WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
    (WordHashCommonBackendOwnedRefresh.reference destination input physical).core at fc
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ middle following input physical
    (WordHashCommonBackendOwnedRefresh.reference destination input physical).core c o fb fc fk s
  refine ⟨result,?_⟩
  change _+_≤_
  have summed (a b allowance : Nat) (first : a≤1392) (second : b≤2*allowance+2243) : a+b≤2*allowance+3635 := by
    as_aux_lemma => omega
  exact summed _ _ _ prepared.2.2 frontBound

theorem valid_after (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth destination state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedRefresh
