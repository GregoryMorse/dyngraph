module
public import WordHashCommonBackendCPUOwnedCapturedDual
public import WordHashCommonBackendOwnedLoadSetup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedLoadSetup
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUBankEntry.frontRun dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination (.current (.literal 0)) state valid)

def profile (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth destination state valid,WordHashCommonBackendCPUOwnedUnlinkPrepared.prepareCharge dataWidth destination (.current (.literal 0)) state+
    WordHashCommonBackendCPUBankEntry.frontCharge dataWidth destination
      (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid)
      (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination (.current (.literal 0)) state valid))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth destination state valid) input (WordHashCommonBackendOwnedLoadSetup.reference destination input physical) ∧
      (profile dataWidth destination state valid).2≤2*WordHashCommonROMNativeCall.allowance+3635 := by
  have prepared:=WordHashCommonBackendCPUOwnedMaterialized.unlink_correct_cost dataWidth destination (.current (.literal 0)) state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  let actualInput:=WordHashMaterializedSetup.source input.limit (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical)
    physical.core.store.heap input.packet (WordHashControlFrames.live (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical) destination)
    (WordHashLookupPacket.word dataWidth 0) (WordHashLookupPacket.word dataWidth 0)
  have observed:=prepared.2.1
  have front:=WordHashCommonBackendCPUBankFront.correct_cost dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid)
    actualInput observed middle physical.core b c.1 k
  have sameRun:=WordHashCommonBackendCPUBankEntry.front_eq dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination (.current (.literal 0)) state valid) actualInput observed
  have sameCharge:=WordHashCommonBackendCPUBankEntry.front_charge_eq dataWidth destination
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid)
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.incoming dataWidth destination (.current (.literal 0)) state valid) actualInput observed
  rw [←sameRun] at front
  have core:=front.2.1
  have sameReference : (fun target : WordHashPhysicalControl.State dataWidth=>WordHashCommonBackendBankFront.expected destination false
      (WordHashMaterializedSetup.source input.limit (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input target)
        target.core.store.heap input.packet (WordHashControlFrames.live (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input target) destination)
        (WordHashLookupPacket.word dataWidth 0) (WordHashLookupPacket.word dataWidth 0)) target.core)=
      (fun target=>(WordHashCommonBackendOwnedLoadSetup.reference destination input target).core) := by
    as_aux_lemma => cases destination <;> rfl
  rw [congrFun sameReference physical] at core
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth destination state valid) middle _ input physical _ c o front.1 core front.2.2.1
    (WordHashCommonBackendCPUBankFrameLeaves.front_stable dataWidth destination
      (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination (.current (.literal 0)) state valid) actualInput observed middle)
  have loaded:=front.2.2.2.2.2
  rw [←sameCharge] at loaded
  unfold WordHashCommonBackendCPUBankFront.frontBound at loaded
  have scalar (first second allowance : Nat) (hf : first≤1392) (hs : second≤2133+(allowance+55)+(allowance+55)) : first+second≤2*allowance+3635 := by
    as_aux_lemma => omega
  exact ⟨result,scalar _ _ _ prepared.2.2 loaded⟩

theorem valid_after (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth destination state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth destination state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedLoadSetup
