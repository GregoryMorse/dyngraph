module
public import WordHashCommonBackendCPUPutCasesFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPutCoreFrame
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem start_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPutCore.start dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendBankPutCore.searched base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUPutCore.startCharge dataWidth base state hword≤WordHashCommonBackendCPUPutCore.startBound base reference := by
  obtain ⟨middle,b,c,k,s,first⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .save) state logical reference bank core cache
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at c
  obtain ⟨following,fb,fc,fk,fs,second⟩:=WordHashCommonBackendCPUQueryFrame.query_correct_cost dataWidth base
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .save) state) hword middle _ b c k
  exact ⟨following,fb,fc,fk,fs.trans s,Nat.add_le_add first second⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPutCore.run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.put base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUPutCore.charge dataWidth base state hword≤WordHashCommonBackendCPUPutCore.bound base reference := by
  obtain ⟨middle,b,c,k,s,first⟩:=start_correct_cost dataWidth base state hword logical reference bank core cache
  obtain ⟨following,fb,fc,fk,fs,second⟩:=WordHashCommonBackendCPUPutCasesFrame.correct_cost dataWidth base
    (WordHashCommonBackendCPUPutCore.start dataWidth base state hword) hword middle (WordHashCommonBackendBankPutCore.searched base reference) b c k
  rw [WordHashCommonBackendBankPutCore.physical_composition] at fc
  exact ⟨following,fb,fc,fk,fs.trans s,Nat.add_le_add first second⟩

end DynamicLexBFS.WordHashCommonBackendCPUPutCoreFrame
