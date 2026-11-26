module
public import WordHashCommonBackendCPUPayload
public import WordHashCommonBackendBankPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankPutReturn
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn) (WordHashCommonBackendCPUPutCore.run dataWidth base state hword)

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  WordHashCommonBackendCPUPutCore.charge dataWidth base state hword+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .bankReturn)))
      (WordHashCommonBackendCPUPutCore.run dataWidth base state hword).val).2

def bound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  WordHashCommonBackendCPUPutCore.bound base reference+(WordHashCommonROMNativeCall.allowance+55)

def installedRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  run dataWidth base (WordHashCommonBackendCPUPayload.run dataWidth state) hword

def installedCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  WordHashCommonBackendCPUPayload.charge dataWidth state+charge dataWidth base (WordHashCommonBackendCPUPayload.run dataWidth state) hword

def installedBound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth) : Nat :=
  31+bound base (WordHashPhysicalCaller.write (.argument .live) value reference)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
        (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val reference)) ∧
      Cache dataWidth (backend dataWidth following) ∧ charge dataWidth base state hword≤bound base reference := by
  unfold run charge
  generalize changed_eq : WordHashCommonBackendCPUPutCore.run dataWidth base state hword = changed
  obtain ⟨view,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUPutCore.correct_cost dataWidth base state hword logical reference represented original cache
  rw [changed_eq] at bank
  have returned:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .bankReturn) changed view _ bank core cached
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at returned
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .bankReturn) changed.val view,
    returned.1,returned.2.1,returned.2.2.1,Nat.add_le_add bounded returned.2.2.2⟩

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state hword).val.core.memory
      (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val reference)) := by
  obtain ⟨following,bank,core,_,_⟩:=correct_cost dataWidth base state hword logical reference represented original cache
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core

theorem installed_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    ∃ following, Rep dataWidth (installedRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
        (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val (WordHashPhysicalCaller.write (.argument .live) value reference))) ∧
      Cache dataWidth (backend dataWidth following) ∧ installedCharge dataWidth base state hword≤installedBound base reference value := by
  unfold installedRun installedCharge
  generalize loaded_eq : WordHashCommonBackendCPUPayload.run dataWidth state = loaded
  obtain ⟨view,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUPayload.correct_cost dataWidth state logical reference value represented original cache payload
  rw [loaded_eq] at bank
  obtain ⟨following,finalBank,finalCore,finalCache,finalBound⟩:=correct_cost dataWidth base loaded hword view
    (WordHashPhysicalCaller.write (.argument .live) value reference) bank core cached
  exact ⟨following,finalBank,finalCore,finalCache,Nat.add_le_add bounded finalBound⟩

theorem installed_stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (installedRun dataWidth base state hword).val.core.memory
      (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val (WordHashPhysicalCaller.write (.argument .live) value reference))) := by
  obtain ⟨following,bank,core,_,_⟩:=installed_correct_cost dataWidth base state hword logical reference value represented original cache payload
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core

end DynamicLexBFS.WordHashCommonBackendCPUBankPutReturn
