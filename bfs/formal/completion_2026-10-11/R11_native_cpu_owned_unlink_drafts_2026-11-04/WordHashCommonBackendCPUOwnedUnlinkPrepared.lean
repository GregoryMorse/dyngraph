module
public import WordHashCommonBackendCPUCounterResult
public import WordHashCommonBackendOwnedUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedUnlinkPrepared
open WordHashLookupPacket (Word word)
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

def prepare (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedMaterialized.run dataWidth destination (.counter (WordHashCommonBackendCounterResult.liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state valid

def prepareCharge (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedMaterialized.charge dataWidth destination (.counter (WordHashCommonBackendCounterResult.liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state

theorem incoming (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (prepare dataWidth destination key state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedMaterialized.unlink_correct_cost dataWidth destination key state
    ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact ⟨_,actual.2.1⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUIntrinsicBankUnlink.run dataWidth base destination (prepare dataWidth destination key state valid) hword
    (incoming dataWidth destination key state valid)

def charge (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  prepareCharge dataWidth destination key state+
    (WordHashCommonBackendCPUIntrinsicBankUnlink.profile dataWidth base destination (prepare dataWidth destination key state valid) hword
      (incoming dataWidth destination key state valid)).2

def visits (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashUnlinkMachine.visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base
    (WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
      (WordHashControlFrames.live (selectedFrame destination input physical) destination) (meaning key input physical) (word dataWidth 0) .value physical.core))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination key state valid hword) input
      {physical with core:=WordHashPhysicalBank.unlink base.val input.limit (selectedFrame destination input physical) destination input.packet (meaning key input physical) physical.core} ∧
      WordHashCommonBackendCPUDepthFields.Typed dataWidth (run dataWidth base destination key state valid hword).val (word dataWidth 0) ∧
      charge dataWidth base destination key state valid hword≤5*WordHashCommonROMNativeCall.allowance+9304+
        (3*WordHashCommonROMNativeCall.allowance+9682)*visits dataWidth base destination key input physical := by
  have prepared:=WordHashCommonBackendCPUOwnedMaterialized.unlink_correct_cost dataWidth destination key state valid logical input physical bank control cache owned
  obtain ⟨middle,pb,pc,pk,po⟩:=prepared.1
  let staged:=prepare dataWidth destination key state valid
  let observed:=prepared.2.1
  let actualInput:=WordHashMaterializedSetup.source input.limit (selectedFrame destination input physical) physical.core.store.heap
    input.packet (WordHashControlFrames.live (selectedFrame destination input physical) destination) (meaning key input physical) (word dataWidth 0)
  have removed:=WordHashCommonBackendCPUBankUnlinkFrame.owned_correct_cost dataWidth base input.limit
    (selectedFrame destination input physical) destination input.packet (meaning key input physical) staged hword middle input physical pb pc pk po observed
  have sameRun:=WordHashCommonBackendCPUIntrinsicBankUnlink.run_eq dataWidth base destination staged hword
    (incoming dataWidth destination key state valid) actualInput observed
  have sameCharge:=congrArg Prod.snd (WordHashCommonBackendCPUIntrinsicBankUnlink.profile_eq dataWidth base destination staged hword
    (incoming dataWidth destination key state valid) actualInput observed)
  dsimp only at removed
  rw [←sameRun,←sameCharge] at removed
  refine ⟨removed.1,removed.2.1,?_⟩
  change prepareCharge dataWidth destination key state+_≤_
  have removedBound : (WordHashCommonBackendCPUIntrinsicBankUnlink.profile dataWidth base destination staged hword
      (incoming dataWidth destination key state valid)).2≤5*WordHashCommonROMNativeCall.allowance+7912+
      (3*WordHashCommonROMNativeCall.allowance+9682)*visits dataWidth base destination key input physical := by
    unfold visits
    exact removed.2.2
  have summed (a b allowance tail : Nat) (first : a≤1392) (second : b≤5*allowance+7912+tail) :
      a+b≤5*allowance+9304+tail := by
    as_aux_lemma => omega
  exact summed _ _ _ _ prepared.2.2 removedBound

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ hword
    logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedUnlinkPrepared
