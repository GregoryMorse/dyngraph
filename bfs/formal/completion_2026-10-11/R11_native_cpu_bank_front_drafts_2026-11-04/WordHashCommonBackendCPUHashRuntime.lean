module
public import WordHashCommonBackendCPUIngress
public import WordHashCommonBackendCPUHashCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUHashRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def after (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  lift dataWidth logical (WordHashCommonBackendHash.profile dataWidth reg (backend dataWidth logical)).1

theorem profile_ready (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUHashCaller.program dataWidth reg) physical).1.core.memory (after dataWidth reg logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth reg logical)) (WordHashPhysicalABI.hash reg reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth reg logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUHashCaller.program dataWidth reg) physical).2≤434 := by
  have actual:=WordHashCommonBackendCPUHashCaller.correct_cost dataWidth reg physical logical bank reference core cache
  have specification:=WordHashCommonBackendHash.run_correct_cost dataWidth reg (backend dataWidth logical) reference core cache
  refine ⟨actual.1,?_,?_,actual.2⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.2.1

theorem ready_state (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUHashCaller.program dataWidth reg) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth reg state.val logical reference bank core cache
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨after dataWidth reg logical,WordHashPhysicalABI.hash reg reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUHashCaller.program dataWidth reg) state.val,ready_state dataWidth reg state⟩
def charge (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUHashCaller.program dataWidth reg) state.val).2

theorem erasure (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUHashCaller.program dataWidth reg) state.val).1=(run dataWidth reg state).val :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth reg state).val.core.memory (after dataWidth reg logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth reg logical)) (WordHashPhysicalABI.hash reg reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth reg logical)) ∧ charge dataWidth reg state≤434 := by
  have actual:=profile_ready dataWidth reg state.val logical reference bank core cache
  rw [erasure] at actual
  exact actual

theorem observations (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    (WordHashCommonBackendCPUIngress.ingress dataWidth (after dataWidth reg logical)).incoming=(WordHashCommonBackendCPUIngress.ingress dataWidth logical).incoming ∧
    (backend dataWidth (after dataWidth reg logical)).extra .address=(backend dataWidth logical).extra .address := by
  constructor
  · rfl
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact WordHashCommonBackendPayloadFrame.hash_address dataWidth reg (backend dataWidth logical)

theorem callback_observations (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    (WordHashCommonBackendCPUIngress.ingress dataWidth (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth entry physical logical)).incoming=
      (WordHashCommonBackendCPUIngress.ingress dataWidth logical).incoming ∧
    (backend dataWidth (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth entry physical logical)).extra .address=
      (backend dataWidth logical).extra .address := ⟨rfl,rfl⟩

theorem ABI_result (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (code : WordHashMachineABI.Code)
    (same : WordHashCommonFamily.source entry=WordHashCommonSource.Source.ABI code) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUCoreCallback.expected entry reference=WordHashPhysicalABI.raw code reference := by
  rw [WordHashCommonBackendCPUCoreCallback.expected,WordHashCommonBackendCaller.ABI_store dataWidth entry code same]
  rfl

end DynamicLexBFS.WordHashCommonBackendCPUHashRuntime
