module
public import WordHashCommonBackendCPUOwnedPutPrepared
public import WordHashCommonBackendOwnedRawPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedRawPut
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUIntrinsicBankPut.run dataWidth base destination
    (WordHashCommonBackendCPUOwnedPutPrepared.run dataWidth destination key payload state valid) hword
    (WordHashCommonBackendCPUOwnedPutPrepared.incoming dataWidth destination key payload state valid)

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination key payload state valid hword,WordHashCommonBackendCPUOwnedPutPrepared.charge dataWidth destination key payload state valid+
    WordHashCommonBackendCPUIntrinsicBankPut.charge dataWidth base destination
      (WordHashCommonBackendCPUOwnedPutPrepared.run dataWidth destination key payload state valid) hword
      (WordHashCommonBackendCPUOwnedPutPrepared.incoming dataWidth destination key payload state valid))

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  1448+WordHashCommonBackendCPUBankPut.bound base input.limit (selectedFrame destination input physical) destination input.packet
    (meaning key input physical) (meaning payload input physical) physical.core

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base destination key payload state valid hword) input
      (WordHashCommonBackendOwnedRawPut.reference base destination key payload input physical) ∧
      (profile dataWidth base destination key payload state valid hword).2≤bound dataWidth base destination key payload input physical := by
  have prepared:=WordHashCommonBackendCPUOwnedPutPrepared.correct_cost dataWidth destination key payload state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  have observed:=prepared.2.1
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at observed
  obtain ⟨following,fb,fc,fk,fs,cost⟩:=WordHashCommonBackendCPUIntrinsicBankPut.correct_cost dataWidth base input.limit
    (selectedFrame destination input physical) destination input.packet (meaning key input physical) (meaning payload input physical)
    (WordHashCommonBackendCPUOwnedPutPrepared.run dataWidth destination key payload state valid) hword
    (WordHashCommonBackendCPUOwnedPutPrepared.incoming dataWidth destination key payload state valid) middle physical.core b c.1 k observed prepared.2.2.1
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth base destination key payload state valid hword) middle following input physical _ c o fb fc fk fs
  exact ⟨result,Nat.add_le_add prepared.2.2.2 cost⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key payload state valid hword) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key payload state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedRawPut
