module
public import WordHashCommonBackendCPUInitialNormalize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialEntry
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitialBoot.run WordHashCommonBackendCPUInitialBoot.profile
  WordHashCommonBackendCPUInitialNormalize.run WordHashCommonBackendCPUInitialNormalize.profile

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUInitialNormalize.run dataWidth (WordHashCommonBackendCPUInitialBoot.run dataWidth state)
    (WordHashCommonBackendCPUInitialBoot.valid_after dataWidth state)

def profile (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  (run dataWidth state,(WordHashCommonBackendCPUInitialBoot.profile dataWidth state).2+
    (WordHashCommonBackendCPUInitialNormalize.profile dataWidth (WordHashCommonBackendCPUInitialBoot.run dataWidth state)
      (WordHashCommonBackendCPUInitialBoot.valid_after dataWidth state)).2)

def bound : Nat := WordHashCommonROMNativeCall.allowance+4856

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical)
    (cache : Cache dataWidth (backend dataWidth view)) :
    Result dataWidth (run dataWidth state) (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core)
        (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core) ∧ (profile dataWidth state).2≤bound := by
  have boot:=WordHashCommonBackendCPUInitialBoot.correct_cost dataWidth state view physical bank core cache
  obtain ⟨middle,b,c,k,o⟩:=boot.1
  have normalized:=WordHashCommonBackendCPUInitialNormalize.correct_cost dataWidth (WordHashCommonBackendCPUInitialBoot.run dataWidth state)
    (WordHashCommonBackendCPUInitialBoot.valid_after dataWidth state) middle physical b c k o
  have scalar (first second allowance : Nat) (hf : first≤1864) (hs : second≤allowance+2992) : first+second≤allowance+4856 := by
    as_aux_lemma => omega
  exact ⟨normalized.1,scalar _ _ _ boot.2.2 normalized.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) : Valid dataWidth (run dataWidth state) :=
  WordHashCommonBackendCPUInitialNormalize.valid_after dataWidth (WordHashCommonBackendCPUInitialBoot.run dataWidth state)
    (WordHashCommonBackendCPUInitialBoot.valid_after dataWidth state)

end DynamicLexBFS.WordHashCommonBackendCPUInitialEntry
