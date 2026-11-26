module
public import WordHashCommonBackendCPUCallbackSequence

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFields
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPULenses (get put)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUInstructions (Rep)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def backend (dataWidth : Nat) (state : State dataWidth) : WordHashCommonBackendMachine.State dataWidth :=
  state.current.control.bank.bank.backend

def lift (dataWidth : Nat) (state : State dataWidth) (next : WordHashCommonBackendMachine.State dataWidth) : State dataWidth :=
  {state with current:={state.current with control:={state.current.control with
    bank:={state.current.control.bank with bank:={state.current.control.bank.bank with backend:=next}}}}}

def register (source : WordHashCommonBackendMachine.CPURegister) : WordHashCommonBackendOwnedCaller.CPURegister :=
  .existing (.existing (.existing (.existing (.existing source))))

theorem get_backend (dataWidth : Nat) (state : State dataWidth) (source : WordHashCommonBackendMachine.CPURegister) :
    get state (register source)=WordHashCommonBackendCPULenses.backendGet (backend dataWidth state) source := by
  cases source with
  | existing source => cases source <;> rfl
  | extra source => rfl

theorem put_backend (dataWidth : Nat) (state : State dataWidth) (destination : WordHashCommonBackendMachine.CPURegister)
    (value : WordHashLookupPacket.Word (WordHashCommonLayout.width (layout dataWidth budget))) :
    put state (register destination) value=
      lift dataWidth state (WordHashCommonBackendCPULenses.backendPut (backend dataWidth state) destination value) := by
  cases destination with
  | existing destination => cases destination <;> rfl
  | extra destination => rfl

theorem lift_backend (dataWidth : Nat) (state : State dataWidth) : lift dataWidth state (backend dataWidth state)=state := rfl

theorem read_effect (dataWidth : Nat) (state : State dataWidth) (source : WordHashCommonBackendMachine.Field)
    (destination : WordHashCommonPrimitive.Register) :
    lift dataWidth state (WordHashCommonBackendMachine.execute (.read source destination) (backend dataWidth state)).1=
      put state (ordinary destination) (get state (register (.extra source))) := rfl

theorem capture_effect (dataWidth : Nat) (state : State dataWidth) (destination : WordHashCommonBackendMachine.Field)
    (source : WordHashCommonPrimitive.Register) :
    lift dataWidth state (WordHashCommonBackendMachine.execute (.capture destination source) (backend dataWidth state)).1=
      put state (register (.extra destination)) (get state (ordinary source)) := rfl

def read (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (destination : WordHashCommonPrimitive.Register) :=
  WordHashCommonBackendCPUInstructions.program (dataWidth:=dataWidth) (.move (ordinary destination) (register (.extra source)))

def capture (dataWidth : Nat) (destination : WordHashCommonBackendMachine.Field) (source : WordHashCommonPrimitive.Register) :=
  WordHashCommonBackendCPUInstructions.program (dataWidth:=dataWidth) (.move (register (.extra destination)) (ordinary source))

theorem read_correct_cost (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (destination : WordHashCommonPrimitive.Register)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical.memory state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (read dataWidth source destination) physical).1.memory
      (lift dataWidth state (WordHashCommonBackendMachine.execute (.read source destination) (backend dataWidth state)).1) ∧
    (WordHashCommonPrimitive.execute (read dataWidth source destination) physical).2.length=4 := by
  have result:=WordHashCommonBackendCPUInstructions.execute_rep dataWidth
    (.move (ordinary destination) (register (.extra source))) physical state represented True.intro
  rw [read_effect]
  exact ⟨result,WordHashCommonBackendCPUInstructions.execute_charge dataWidth _ physical⟩

theorem capture_correct_cost (dataWidth : Nat) (destination : WordHashCommonBackendMachine.Field) (source : WordHashCommonPrimitive.Register)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical.memory state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (capture dataWidth destination source) physical).1.memory
      (lift dataWidth state (WordHashCommonBackendMachine.execute (.capture destination source) (backend dataWidth state)).1) ∧
    (WordHashCommonPrimitive.execute (capture dataWidth destination source) physical).2.length=4 := by
  have result:=WordHashCommonBackendCPUInstructions.execute_rep dataWidth
    (.move (register (.extra destination)) (ordinary source)) physical state represented True.intro
  rw [capture_effect]
  exact ⟨result,WordHashCommonBackendCPUInstructions.execute_charge dataWidth _ physical⟩

end DynamicLexBFS.WordHashCommonBackendCPUFields
