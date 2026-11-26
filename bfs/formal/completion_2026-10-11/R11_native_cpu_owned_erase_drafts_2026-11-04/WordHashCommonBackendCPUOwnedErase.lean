module
public import WordHashCommonBackendCPUOwnedHashed
public import WordHashCommonBackendOwnedErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedErase
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedInside.run dataWidth base destination (WordHashCommonBackendCPUOwnedHashed.run dataWidth destination key state valid)
    (WordHashCommonBackendCPUOwnedHashed.valid_after dataWidth destination key state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination key state valid hword,(WordHashCommonBackendCPUOwnedHashed.profile dataWidth destination key state valid).2+
    (WordHashCommonBackendCPUOwnedInside.profile dataWidth base destination (WordHashCommonBackendCPUOwnedHashed.run dataWidth destination key state valid)
      (WordHashCommonBackendCPUOwnedHashed.valid_after dataWidth destination key state valid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  2*WordHashCommonROMNativeCall.allowance+4069+WordHashCommonBackendCPUOwnedInside.bound dataWidth base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination key state valid hword) (WordHashCommonBackendOwnedErase.outputInput base destination key input physical)
      (WordHashCommonBackendOwnedErase.reference base destination key input physical) ∧
      (profile dataWidth base destination key state valid hword).2≤bound dataWidth base destination key input physical := by
  have hashed:=WordHashCommonBackendCPUOwnedHashed.correct_cost dataWidth destination key state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=hashed.1
  have finished:=WordHashCommonBackendCPUOwnedInside.correct_cost dataWidth base destination
    (WordHashCommonBackendCPUOwnedHashed.run dataWidth destination key state valid) (WordHashCommonBackendCPUOwnedHashed.valid_after dataWidth destination key state valid) hword
    middle input (WordHashCommonBackendOwnedHashed.reference destination key input physical) b c k o
  exact ⟨finished.1,Nat.add_le_add hashed.2 finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

theorem stored_core_correct (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base destination key state valid hword).val.core.memory
      (WordHashPhysicalErase.erase base.val input.limit input.frame destination input.packet (WordHashCommonBackendOwnedInput.meaning key input physical) physical.core) ∧
      (profile dataWidth base destination key state valid hword).2≤bound dataWidth base destination key input physical := by
  have actual:=correct_cost dataWidth base destination key state valid hword logical input physical bank control cache owned
  obtain ⟨following,b,c,_,_⟩:=actual.1
  have result:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [WordHashCommonBackendOwnedErase.reference_core] at result
  exact ⟨result,actual.2⟩

theorem stored_counters_correct (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    let outcome:=WordHashPhysicalErase.eraseOutcome base.val input.limit input.frame destination input.packet (WordHashCommonBackendOwnedInput.meaning key input physical) physical.core
    (run dataWidth base destination key state valid hword).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth
        (WordHashCommonBackendCPUInputLowering.counterRegister (WordHashCommonBackendCounterResult.headCounter destination)))=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) outcome.heads ∧
    (run dataWidth base destination key state valid hword).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth
        (WordHashCommonBackendCPUInputLowering.counterRegister (WordHashCommonBackendCounterResult.liveCounter destination)))=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) outcome.lives := by
  have actual:=correct_cost dataWidth base destination key state valid hword logical input physical bank control cache owned
  obtain ⟨following,b,c,_,_⟩:=actual.1
  have semantic:=WordHashCommonBackendOwnedErase.reference_counters dataWidth base destination key input physical
  have head:=b.bank (WordHashCommonBackendCPUInputLowering.counterRegister (WordHashCommonBackendCounterResult.headCounter destination))
  have live:=b.bank (WordHashCommonBackendCPUInputLowering.counterRegister (WordHashCommonBackendCounterResult.liveCounter destination))
  change _=following.current.control.counters (WordHashCommonBackendCounterResult.headCounter destination) at head
  change _=following.current.control.counters (WordHashCommonBackendCounterResult.liveCounter destination) at live
  rw [c.2 _] at head
  rw [c.2 _] at live
  exact ⟨head.trans (congrArg (fun value : Word dataWidth=>WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value) semantic.1),
    live.trans (congrArg (fun value : Word dataWidth=>WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value) semantic.2)⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedErase
