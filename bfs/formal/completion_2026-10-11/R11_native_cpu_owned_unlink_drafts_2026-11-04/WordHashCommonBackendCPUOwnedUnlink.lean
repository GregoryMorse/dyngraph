module
public import WordHashCommonBackendCPUOwnedUnlinkPrepared

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedUnlink
open WordHashLookupPacket (Word word)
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
  WordHashCommonBackendCPUCounterResult.run dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.run dataWidth base destination key state valid hword)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.valid_after dataWidth base destination key state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination key state valid hword,
    WordHashCommonBackendCPUOwnedUnlinkPrepared.charge dataWidth base destination key state valid hword+
    (WordHashCommonBackendCPUCounterResult.profile dataWidth destination
      (WordHashCommonBackendCPUOwnedUnlinkPrepared.run dataWidth base destination key state valid hword)).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedUnlinkPrepared.visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination key state valid hword) input (WordHashCommonBackendOwnedUnlink.reference base destination key input physical) ∧
      WordHashCommonBackendCPUDepthFields.Typed dataWidth (run dataWidth base destination key state valid hword).val (word dataWidth 0) ∧
      (profile dataWidth base destination key state valid hword).2≤5*WordHashCommonROMNativeCall.allowance+9400+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashCommonBackendCPUOwnedUnlinkPrepared.visits dataWidth base destination key input physical := by
  have first:=WordHashCommonBackendCPUOwnedUnlinkPrepared.correct_cost dataWidth base destination key state valid hword
    logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have recorded:=WordHashCommonBackendCPUCounterResult.correct_cost dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.run dataWidth base destination key state valid hword)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.valid_after dataWidth base destination key state valid hword)
    middle input _ b c k o
  have typed:=WordHashCommonBackendCPUCounterResult.typed dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.run dataWidth base destination key state valid hword)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.valid_after dataWidth base destination key state valid hword) (word dataWidth 0) first.2.1
  refine ⟨recorded.1,typed,?_⟩
  change _+_≤_
  have summed (a b allowance tail : Nat) (first : a≤5*allowance+9304+tail) (second : b≤96) :
      a+b≤5*allowance+9400+tail := by
    as_aux_lemma => omega
  exact summed _ _ _ _ first.2.2 recorded.2

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ hword
    logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedUnlink
