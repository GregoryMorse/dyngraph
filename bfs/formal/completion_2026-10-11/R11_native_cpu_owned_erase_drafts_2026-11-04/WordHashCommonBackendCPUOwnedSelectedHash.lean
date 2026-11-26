module
public import WordHashCommonBackendCPUOwnedErase
public import WordHashCommonBackendOwnedSelectedHash

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedSelectedHash
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .value (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination key state valid)

def profile (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth destination key state valid,WordHashCommonBackendCPUOwnedUnlinkPrepared.prepareCharge dataWidth destination key state+
    WordHashCommonBackendCPUBankEntry.hashedCharge dataWidth destination .value (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid)
      (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination key state valid))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination key state valid) input (WordHashCommonBackendOwnedSelectedHash.reference destination key input physical) ∧
      (profile dataWidth destination key state valid).2≤2*WordHashCommonROMNativeCall.allowance+4069 := by
  have prepared:=WordHashCommonBackendCPUOwnedMaterialized.unlink_correct_cost dataWidth destination key state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  let staged:=WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid
  let seen:=prepared.2.1
  let callInput:=WordHashMaterializedSetup.source input.limit (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical)
    physical.core.store.heap input.packet (WordHashControlFrames.live (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical) destination)
    (WordHashCommonBackendOwnedInput.meaning key input physical) (WordHashLookupPacket.word dataWidth 0)
  have actual:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .value staged callInput seen middle physical.core b c.1 k
  rw [←WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .value staged (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination key state valid) callInput seen,
    ←WordHashCommonBackendCPUBankEntry.hashed_charge_eq dataWidth destination .value staged (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination key state valid) callInput seen] at actual
  let following:=WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .value staged callInput seen middle
  have stable:=WordHashCommonBackendCPUBankFrameLeaves.hashed_stable dataWidth destination .value staged callInput seen middle
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ middle following input physical _ c o actual.1 actual.2.1 actual.2.2.1 stable
  refine ⟨result,?_⟩
  have frontBound:=actual.2.2.2.2.2
  unfold WordHashCommonBackendCPUBankFront.hashedBound WordHashCommonBackendCPUBankFront.frontBound at frontBound
  change _+_≤_
  have summed (a b allowance : Nat) (first : a≤1392) (second : b≤2133+(allowance+55)+(allowance+55)+434) :
      a+b≤2*allowance+4069 := by
    as_aux_lemma => omega
  exact summed _ _ _ prepared.2.2 frontBound

theorem valid_after (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination key state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedSelectedHash
