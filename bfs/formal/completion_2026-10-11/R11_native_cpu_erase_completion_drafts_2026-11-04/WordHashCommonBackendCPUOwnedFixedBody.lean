module
public import WordHashCommonBackendCPUFixedBank

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFixedBody
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedFixed (Operation fuel argument next bodyInput bodyCore bodyReference)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def prepare (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedMaterialized.run dataWidth destination (fuel destination operation) (argument operation) (next operation)
    (.stored (.argument .live)) state valid

def prepareCharge (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedMaterialized.charge dataWidth destination (fuel destination operation) (argument operation) (next operation)
    (.stored (.argument .live)) state

theorem incoming (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (prepare dataWidth destination operation state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedMaterialized.correct_cost dataWidth destination (fuel destination operation) (argument operation) (next operation)
    (.stored (.argument .live)) state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact ⟨_,actual.2.1⟩

def bankRun (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUFixedBank.run dataWidth destination operation (prepare dataWidth destination operation state valid)
    (incoming dataWidth destination operation state valid)

def bankCharge (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  prepareCharge dataWidth destination operation state+
    WordHashCommonBackendCPUFixedBank.charge dataWidth destination operation (prepare dataWidth destination operation state valid)
      (incoming dataWidth destination operation state valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem bank_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (bankRun dataWidth destination operation state valid) input {physical with core:=bodyCore base destination operation input physical} ∧
      bankCharge dataWidth destination operation state valid≤1392+WordHashCommonBackendCPUFixedBank.bound operation := by
  have prepared:=WordHashCommonBackendCPUOwnedMaterialized.correct_cost dataWidth destination (fuel destination operation) (argument operation) (next operation)
    (.stored (.argument .live)) state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  obtain ⟨following,fb,fc,fk,s,bounded⟩:=WordHashCommonBackendCPUFixedBank.correct_cost dataWidth base destination operation
    (prepare dataWidth destination operation state valid) (incoming dataWidth destination operation state valid)
    input physical prepared.2.1 middle b c.1 k
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ middle following input physical _ c o fb fc fk s,
    Nat.add_le_add prepared.2.2 bounded⟩

theorem bank_valid (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (bankRun dataWidth destination operation state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=bank_correct_cost dataWidth (WordHashLookupPacket.word dataWidth 0) destination operation state
    ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

def run (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCounterResult.run dataWidth destination (bankRun dataWidth destination operation state valid)
    (bank_valid dataWidth destination operation state valid)

def profile (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth destination operation state valid,bankCharge dataWidth destination operation state valid+
    (WordHashCommonBackendCPUCounterResult.profile dataWidth destination (bankRun dataWidth destination operation state valid)).2)

def bound (operation : Operation) : Nat := 1392+WordHashCommonBackendCPUFixedBank.bound operation+96

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination operation state valid) input (bodyReference base destination operation input physical) ∧
      (profile dataWidth destination operation state valid).2≤bound operation := by
  have changed:=bank_correct_cost dataWidth base destination operation state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=changed.1
  have recorded:=WordHashCommonBackendCPUCounterResult.correct_cost dataWidth destination (bankRun dataWidth destination operation state valid)
    (bank_valid dataWidth destination operation state valid) middle input _ b c k o
  exact ⟨recorded.1,Nat.add_le_add changed.2 recorded.2⟩

theorem valid_after (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination operation state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth (WordHashLookupPacket.word dataWidth 0) destination operation state
    ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFixedBody
