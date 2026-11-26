module
public import WordHashCommonBackendCPUInputProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInputRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUOwnedFrames (Result)

def Valid (dataWidth : Nat) (state : Live dataWidth) : Prop :=
  ∃ logical,Rep dataWidth state.val.core.memory logical ∧ WordHashCommonBackendOwnedInput.Ready dataWidth logical

def profile (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let result:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUInputProgram.code dataWidth plan sources)) state.val.core
  ({state.val with core:=result.1},result.2.length)

def raw (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUInputProgram.code dataWidth plan sources)) state.val.core}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

theorem valid_of_result (dataWidth : Nat) (state : Live dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (result : Result dataWidth state input physical) : Valid dataWidth state :=
  WordHashCommonBackendCPUOwnedFrames.ready dataWidth state input physical result

theorem profile_correct_cost (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    let following:=(WordHashCommonBackendOwnedInput.profile dataWidth plan sources logical).1
    Rep dataWidth (profile dataWidth plan sources state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control physical ∧ Cache dataWidth (backend dataWidth following) ∧
      OwnedRep following input ∧ (profile dataWidth plan sources state).2≤48*sources.length := by
  have effects:=WordHashCommonBackendCPUInputProgram.effect_cost dataWidth plan sources logical
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (WordHashCommonBackendCPUInputProgram.code dataWidth plan sources)
    state.val.core logical bank (WordHashCommonBackendCPUInputProgram.safe dataWidth plan sources logical input physical control cache owned)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendOwnedInput.profile_refines dataWidth plan sources logical input physical control cache owned
  refine ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,?_⟩
  have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2.2.2))
  have scalar (count size : Nat) (h : count≤8*(6*size)) : count≤48*size := by
    as_aux_lemma => omega
  exact scalar _ _ bounded

theorem erasure (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) :
    (profile dataWidth plan sources state).1=raw dataWidth plan sources state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth plan sources state) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth plan sources state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedInput.profile dataWidth plan sources logical).1,physical.core,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  ⟨raw dataWidth plan sources state,ready dataWidth plan sources state valid⟩

theorem correct_cost (dataWidth : Nat) (plan : Source→Operand) (sources : List Source) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth plan sources state valid) input physical ∧ (profile dataWidth plan sources state).2≤48*sources.length := by
  have actual:=profile_correct_cost dataWidth plan sources state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨(WordHashCommonBackendOwnedInput.profile dataWidth plan sources logical).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUInputRuntime
