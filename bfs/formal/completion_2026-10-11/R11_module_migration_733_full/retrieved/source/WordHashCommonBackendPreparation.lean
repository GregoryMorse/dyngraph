module
public import WordHashCommonBackendFuel

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPreparation
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep Ready)
open WordHashCommonBackendLookupControl (Live)

def program (dataWidth : Nat) (query : Bool) : Program dataWidth :=
  .sequence (.callback (.kernel (if query then .querySetup else .unlinkSetup)))
    (WordHashCommonBackendFuel.program dataWidth query)

def expected {dataWidth : Nat} (base : Word dataWidth) (query : Bool)
    (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  if query then WordHashPhysicalKernels.prepareQuery base.val physical else WordHashPhysicalKernels.prepareUnlink base.val physical

theorem program_refines (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hword : 7<2^dataWidth) :
    CoreRep dataWidth (execute (program dataWidth query) state).1 (expected base query physical) ∧
    Cache dataWidth (execute (program dataWidth query) state).1 ∧
    (execute (program dataWidth query) state).2≤WordHashCommonROMNativeCall.allowance+(if query then 30 else 16) := by
  have hk:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base (if query then .querySetup else .unlinkSetup) state physical h cache
  have hf:=WordHashCommonBackendFuel.core_refines dataWidth query _ _ hk.1 hk.2.1 hword
  have hc:=WordHashCommonBackendFuel.program_count dataWidth query
    (execute (.callback (.kernel (if query then .querySetup else .unlinkSetup))) state).1
  refine ⟨?_,?_,?_⟩
  · rw [program,WordHashCommonBackendMachine.sequence_state]
    cases query <;> simpa only [expected,WordHashCommonBackendFuel.expression,Bool.false_eq_true,ite_false,ite_true,
      WordHashPhysicalKernels.prepareQuery,WordHashPhysicalKernels.prepareUnlink] using hf.1
  · rw [program,WordHashCommonBackendMachine.sequence_state];exact hf.2
  · rw [program,WordHashCommonBackendMachine.sequence_count]
    exact Nat.add_le_add hk.2.2 hc

def prepare (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let next:=execute (program dataWidth query) state.val
  let valid : Ready dataWidth next.1 := by
    obtain ⟨cache,physical,h⟩:=state.property
    have hn:=program_refines dataWidth base query state.val physical h cache hword
    exact ⟨hn.2.1,expected base query physical,hn.1⟩
  (⟨next.1,valid⟩,next.2)

theorem prepare_refines (dataWidth : Nat) (base : Word dataWidth) (query : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (prepare dataWidth base query state hword).1.val (expected base query physical) ∧
    (prepare dataWidth base query state hword).2≤WordHashCommonROMNativeCall.allowance+(if query then 30 else 16) := by
  have hp:=program_refines dataWidth base query state.val physical h state.property.1 hword
  exact ⟨hp.1,hp.2.2⟩

end DynamicLexBFS.WordHashCommonBackendPreparation
