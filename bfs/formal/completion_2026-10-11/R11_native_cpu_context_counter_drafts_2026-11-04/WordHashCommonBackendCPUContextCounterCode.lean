module
public import WordHashCommonBackendCPUInputRefresh
public import WordHashCommonBackendContextCounters

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUContextCounterCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

def lift (dataWidth : Nat) (state : State dataWidth) (following : WordHashCommonBackendControlState.State dataWidth) : State dataWidth :=
  {state with current:={state.current with control:=following}}

def instruction (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : WordHashCommonBackendControlState.Counter) : Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register source))
    (.instruction (.move (WordHashCommonBackendCPUInputLowering.counterRegister target) (register (.extra .value))))

def code (dataWidth : Nat) (destination : Bool) : Program dataWidth :=
  .sequence (instruction dataWidth (.context .initialized) (headCounter destination))
    (instruction dataWidth (.context .live) (liveCounter destination))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem instruction_effect_cost (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : WordHashCommonBackendControlState.Counter)
    (state : State dataWidth) :
    (logical (instruction dataWidth source target) state).1=
      lift dataWidth state (WordHashCommonBackendCounterOps.instruction dataWidth source target state.current.control).1 ∧
    (logical (instruction dataWidth source target) state).2≤
      (WordHashCommonBackendCounterOps.instruction dataWidth source target state.current.control).2 := by
  have sourced:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register source)) state
  constructor
  · change (WordHashCommonBackendCPUInstructions.logical (.move (WordHashCommonBackendCPUInputLowering.counterRegister target)
      (register (.extra .value))) (logical (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register source)) state).1)=_
    rw [sourced.1]
    rfl
  · change (logical (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register source)) state).2+1≤
      (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth (.register source)) (backend dataWidth state)).2+1
    exact Nat.add_le_add sourced.2 (Nat.le_refl 1)

theorem instruction_safe (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : WordHashCommonBackendControlState.Counter)
    (state : State dataWidth) (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) :
    Safe (instruction dataWidth source target) state :=
  ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth (.register source) state cache,True.intro⟩

theorem effects_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (logical (code dataWidth destination) state).1=(WordHashCommonBackendContextCounters.run dataWidth destination state).1 ∧
    (logical (code dataWidth destination) state).2≤(WordHashCommonBackendContextCounters.run dataWidth destination state).2 := by
  have first:=instruction_effect_cost dataWidth (.context .initialized) (headCounter destination) state
  have tail:=instruction_effect_cost dataWidth (.context .live) (liveCounter destination)
    (lift dataWidth state (WordHashCommonBackendCounterOps.instruction dataWidth (.context .initialized) (headCounter destination) state.current.control).1)
  constructor
  · change (logical (instruction dataWidth (.context .live) (liveCounter destination))
      (logical (instruction dataWidth (.context .initialized) (headCounter destination)) state).1).1=_
    rw [first.1,tail.1]
    rfl
  · change (logical (instruction dataWidth (.context .initialized) (headCounter destination)) state).2+
      (logical (instruction dataWidth (.context .live) (liveCounter destination))
        (logical (instruction dataWidth (.context .initialized) (headCounter destination)) state).1).2≤_
    rw [first.1]
    exact Nat.add_le_add first.2 tail.2

theorem safe (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (control : WordHashCommonBackendControlState.Rep state.current.control physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) :
    Safe (code dataWidth destination) state := by
  have first:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.context .initialized) (headCounter destination)
    state.current.control physical control cache
  refine ⟨instruction_safe dataWidth (.context .initialized) (headCounter destination) state cache,?_⟩
  rw [(instruction_effect_cost dataWidth (.context .initialized) (headCounter destination) state).1]
  exact instruction_safe dataWidth (.context .live) (liveCounter destination) _ first.2.1

end DynamicLexBFS.WordHashCommonBackendCPUContextCounterCode
