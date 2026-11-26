module
public import WordHashCommonBackendCPUOwnedTransferWords
public import WordHashCommonBackendOwnedTransferLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferLoad
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedTransferWords.run dataWidth
    (WordHashCommonBackendCPUOwnedLoadSetup.run dataWidth false (WordHashCommonBackendCPUOwnedRefresh.run dataWidth false state valid)
      (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth false state valid))

def profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  let refreshed:=WordHashCommonBackendCPUOwnedRefresh.run dataWidth false state valid
  let refreshedValid:=WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth false state valid
  let prepared:=WordHashCommonBackendCPUOwnedLoadSetup.run dataWidth false refreshed refreshedValid
  (run dataWidth state valid,(WordHashCommonBackendCPUOwnedRefresh.profile dataWidth false state valid).2+
    (WordHashCommonBackendCPUOwnedLoadSetup.profile dataWidth false refreshed refreshedValid).2+
    (WordHashCommonBackendCPUOwnedTransferWords.profile dataWidth prepared).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state valid) input (WordHashCommonBackendOwnedTransferLoad.reference base input physical) ∧
      (profile dataWidth state valid).2≤6*WordHashCommonROMNativeCall.allowance+7380 := by
  have refreshed:=WordHashCommonBackendCPUOwnedRefresh.correct_cost dataWidth false state valid view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=refreshed.1
  have prepared:=WordHashCommonBackendCPUOwnedLoadSetup.correct_cost dataWidth false
    (WordHashCommonBackendCPUOwnedRefresh.run dataWidth false state valid) (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth false state valid)
    first input (WordHashCommonBackendOwnedRefresh.reference false input physical) b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=prepared.1
  have loaded:=WordHashCommonBackendCPUOwnedTransferWords.correct_cost dataWidth base
    (WordHashCommonBackendCPUOwnedLoadSetup.run dataWidth false (WordHashCommonBackendCPUOwnedRefresh.run dataWidth false state valid)
      (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth false state valid))
    second input (WordHashCommonBackendOwnedLoadSetup.reference false input (WordHashCommonBackendOwnedRefresh.reference false input physical)) sb sc sk so
  have scalar (a b c allowance : Nat) (ha : a≤2*allowance+3635) (hb : b≤2*allowance+3635) (hc : c≤2*allowance+110) :
      a+b+c≤6*allowance+7380 := by as_aux_lemma => omega
  exact ⟨loaded.1,scalar _ _ _ _ refreshed.2 prepared.2 loaded.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth (WordHashLookupPacket.word dataWidth 0) state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferLoad
