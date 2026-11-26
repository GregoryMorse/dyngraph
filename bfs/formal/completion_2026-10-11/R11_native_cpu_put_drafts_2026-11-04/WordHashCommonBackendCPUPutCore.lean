module
public import WordHashCommonBackendCPUPutCases
public import WordHashCommonBackendBankPutCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPutCore
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def start (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUQuery.run dataWidth base (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .save) state) hword

def startCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .save))) state.val).2+
    WordHashCommonBackendCPUQuery.charge dataWidth base (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .save) state) hword

def startBound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  (WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+295+
    WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile
      (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode reference)).store).2)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUPutCases.run dataWidth base (start dataWidth base state hword) hword

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  startCharge dataWidth base state hword+WordHashCommonBackendCPUPutCases.charge dataWidth base (start dataWidth base state hword) hword

def bound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  startBound base reference+WordHashCommonBackendCPUPutCases.afterBound base (WordHashCommonBackendBankPutCore.searched base reference)

theorem start_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (start dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendBankPutCore.searched base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ startCharge dataWidth base state hword≤startBound base reference := by
  unfold start startCharge
  generalize saved_eq : WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .save) state = saved
  have before:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .save) state logical reference represented original cache
  rw [saved_eq,WordHashCommonBackendCPUCoreCallback.caller_result] at before
  obtain ⟨following,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUQuery.correct_cost dataWidth base saved hword
    (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .save) state.val logical)
    (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode reference) before.1 before.2.1 before.2.2.1
  exact ⟨following,bank,core,cached,Nat.add_le_add before.2.2.2 bounded⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.put base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ charge dataWidth base state hword≤bound base reference := by
  unfold run charge
  generalize prepared_eq : start dataWidth base state hword = prepared
  have before:=start_correct_cost dataWidth base state hword logical reference represented original cache
  rw [prepared_eq] at before
  obtain ⟨view,bank,core,cached,bounded⟩:=before
  obtain ⟨following,finalBank,finalCore,finalCache,finalBound⟩:=WordHashCommonBackendCPUPutCases.correct_cost
    dataWidth base prepared hword view (WordHashCommonBackendBankPutCore.searched base reference) bank core cached
  rw [WordHashCommonBackendBankPutCore.physical_composition] at finalCore
  exact ⟨following,finalBank,finalCore,finalCache,Nat.add_le_add bounded finalBound⟩

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state hword).val.core.memory (WordHashPhysicalKernels.put base.val reference) := by
  obtain ⟨following,bank,core,_,_⟩:=correct_cost dataWidth base state hword logical reference represented original cache
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core

end DynamicLexBFS.WordHashCommonBackendCPUPutCore
