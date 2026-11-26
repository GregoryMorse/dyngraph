module
public import WordHashCommonBackendUnlinkCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCaller
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

theorem caller_store (dataWidth : Nat) (entry : WordHashCommonFamily.Caller)
    (store : WordHashFlatCaller.Store dataWidth) :
    (WordHashCommonSource.reference (WordHashCommonFamily.source (.caller entry)) store).1=
      WordHashCompiledDispatch.caller (WordHashCommonFamily.callerCode entry) store :=
  WordHashSourcePreparation.caller_erasure (WordHashCommonFamily.callerCode entry) store

theorem caller_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (.callback (.caller entry)) state).1
      (WordHashPhysicalCaller.raw (WordHashCommonFamily.callerCode entry) physical) ∧
    Cache dataWidth (execute (.callback (.caller entry)) state).1 ∧
    (execute (.callback (.caller entry)) state).2≤WordHashCommonROMNativeCall.allowance := by
  have hs:=WordHashCommonBackendCore.callback_refines dataWidth (.caller entry) state physical h cache
  rw [caller_store] at hs
  exact hs

theorem ABI_store (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (code : WordHashMachineABI.Code)
    (same : WordHashCommonFamily.source entry=WordHashCommonSource.Source.ABI code)
    (store : WordHashFlatCaller.Store dataWidth) :
    (WordHashCommonSource.reference (WordHashCommonFamily.source entry) store).1=WordHashCompiledDispatch.ABI code store := by
  rw [same]
  exact WordHashSourcePreparation.ABI_erasure code store

theorem ABI_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (code : WordHashMachineABI.Code)
    (same : WordHashCommonFamily.source entry=WordHashCommonSource.Source.ABI code)
    (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (.callback entry) state).1 (WordHashPhysicalABI.raw code physical) ∧
    Cache dataWidth (execute (.callback entry) state).1 ∧
    (execute (.callback entry) state).2≤WordHashCommonROMNativeCall.allowance := by
  have hs:=WordHashCommonBackendCore.callback_refines dataWidth entry state physical h cache
  rw [ABI_store dataWidth entry code same] at hs
  exact hs

theorem returned_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (.callback (.caller .bankReturn)) state).1 (WordHashPhysicalBank.returned physical) ∧
    Cache dataWidth (execute (.callback (.caller .bankReturn)) state).1 ∧
    (execute (.callback (.caller .bankReturn)) state).2≤WordHashCommonROMNativeCall.allowance :=
  caller_refines dataWidth .bankReturn state physical h cache

end DynamicLexBFS.WordHashCommonBackendCaller
