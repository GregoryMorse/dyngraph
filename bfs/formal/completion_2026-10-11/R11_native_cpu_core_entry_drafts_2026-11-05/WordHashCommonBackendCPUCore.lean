module
public import WordHashCommonBackendCPUCoreAfterEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCore
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitialEntry.run WordHashCommonBackendCPUInitialEntry.profile
  WordHashCommonBackendCPUInitialEntry.bound WordHashCommonBackendCPUOwnedCoreBody.run WordHashCommonBackendCPUOwnedCoreBody.profile
  WordHashCommonBackendCPUOwnedCoreBody.bound

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUOwnedCoreBody.run dataWidth base edit (WordHashCommonBackendCPUInitialEntry.run dataWidth state)
    (WordHashCommonBackendCPUInitialEntry.valid_after dataWidth state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base edit state hword,(WordHashCommonBackendCPUInitialEntry.profile dataWidth state).2+
    (WordHashCommonBackendCPUOwnedCoreBody.profile dataWidth base edit (WordHashCommonBackendCPUInitialEntry.run dataWidth state)
      (WordHashCommonBackendCPUInitialEntry.valid_after dataWidth state) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  WordHashCommonBackendCPUInitialEntry.bound+
    WordHashCommonBackendCPUOwnedCoreBody.bound dataWidth base edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (view : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view)) :
    Spec dataWidth (run dataWidth base edit state hword) (WordHashCommonBackendOwnedCore.reference base edit physical)
      (WordHashCommonBackendOwnedCore.outputInput base edit physical) ∧
      (profile dataWidth base edit state hword).2≤bound dataWidth base edit physical := by
  have entered:=WordHashCommonBackendCPUInitialEntry.correct_cost dataWidth state view physical bank core cache
  obtain ⟨middle,b,c,k,o⟩:=entered.1
  have body:=WordHashCommonBackendCPUCoreAfterEntry.correct_cost dataWidth base edit (WordHashCommonBackendCPUInitialEntry.run dataWidth state)
    (WordHashCommonBackendCPUInitialEntry.valid_after dataWidth state) hword middle physical b c k o
  exact ⟨body.1,Nat.add_le_add entered.2 body.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base edit state hword).1 :=
  WordHashCommonBackendCPUOwnedCoreBody.valid_after dataWidth base edit (WordHashCommonBackendCPUInitialEntry.run dataWidth state)
    (WordHashCommonBackendCPUInitialEntry.valid_after dataWidth state) hword

end DynamicLexBFS.WordHashCommonBackendCPUCore
