module
public import WordHashCommonBackendCPUFuel

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparation
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

def after (dataWidth : Nat) (query : Bool)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  let called:=WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth
    (.kernel (if query then .querySetup else .unlinkSetup)) physical logical
  lift dataWidth called (WordHashCommonBackendMachine.execute (WordHashCommonBackendFuel.program dataWidth query) (backend dataWidth called)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem profile_ready (dataWidth : Nat) (base : Word dataWidth) (query : Bool)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (hword : 7<2^dataWidth) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendPreparation.program dataWidth query)) physical).1.core.memory (after dataWidth query physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth query physical logical))
      (WordHashCommonBackendPreparation.expected base query reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth query physical logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendPreparation.program dataWidth query)) physical).2≤WordHashCommonROMNativeCall.allowance+(if query then 295 else 183) := by
  have called:=WordHashCommonBackendCPULookupStep.kernel_ready dataWidth base (if query then .querySetup else .unlinkSetup)
    physical logical represented reference original cache
  have fueled:=WordHashCommonBackendCPUFuel.ready dataWidth query
    (WordHashCommonBackendCPUCallback.run dataWidth (.kernel (if query then .querySetup else .unlinkSetup)) physical).1
    (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel (if query then .querySetup else .unlinkSetup)) physical logical)
    _ called.1 called.2.1 called.2.2.1 hword
  have sequence (first second : WordHashCommonBackendMachine.Program dataWidth)
      (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.sequence first second)) state=
        let one:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile first) state
        let two:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile second) one.1
        (two.1,one.2+two.2) := rfl
  refine ⟨?_,?_,fueled.2.2.1,?_⟩
  · rw [WordHashCommonBackendPreparation.program,sequence]
    exact fueled.1
  · cases query <;> simpa only [after,WordHashCommonBackendPreparation.expected,WordHashCommonBackendFuel.expression,
      Bool.false_eq_true,ite_false,ite_true,WordHashPhysicalKernels.prepareQuery,WordHashPhysicalKernels.prepareUnlink] using fueled.2.1
  · rw [WordHashCommonBackendPreparation.program,sequence]
    have scalar (a b limit : Nat) (q : Bool) (ha : a≤limit+55) (hb : b≤if q then 240 else 128) :
        a+b≤limit+(if q then 295 else 183) := by
      cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega
    exact scalar _ _ _ query called.2.2.2 fueled.2.2.2

theorem ready_state (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendPreparation.program dataWidth query)) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth base query state.val logical reference bank core cache hword
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨after dataWidth query state.val logical,WordHashCommonBackendPreparation.expected base query reference,
    actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendPreparation.program dataWidth query)) state.val,ready_state dataWidth base query state hword⟩

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendPreparation.program dataWidth query)) state.val).1=(run dataWidth base query state hword).val :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth base query state hword).val.core.memory (after dataWidth query state.val logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth query state.val logical))
      (WordHashCommonBackendPreparation.expected base query reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth query state.val logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendPreparation.program dataWidth query)) state.val).2≤WordHashCommonROMNativeCall.allowance+(if query then 295 else 183) := by
  have actual:=profile_ready dataWidth base query state.val logical reference represented original cache hword
  rw [erasure dataWidth base query state hword] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUPreparation
