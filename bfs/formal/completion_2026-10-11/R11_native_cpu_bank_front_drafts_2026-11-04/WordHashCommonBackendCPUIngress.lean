module
public import WordHashCommonBackendCPUBankPutReturn
public import WordHashCommonBackendOwnedIngress

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUIngress
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCallerIngress (Source Input Instruction)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def incomingRegister (source : Source) : WordHashCommonBackendOwnedCaller.CPURegister :=
  .existing (.existing (.existing (.existing (.incoming source))))

def ingress (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) := logical.current.control.bank.bank
def liftIngress (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (next : WordHashCommonBackendIngress.State dataWidth) :=
  (WordHashCommonBackendOwnedCaller.withIngress dataWidth logical (next,0)).1
def loadView (dataWidth : Nat) (source : Source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  WordHashCommonBackendCPUInstructions.logical (.move (register (.extra .value)) (incomingRegister source)) logical
def afterInstruction (dataWidth : Nat) (step : Instruction) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  liftIngress dataWidth logical (WordHashCommonBackendIngress.instruction dataWidth step (ingress dataWidth logical)).1
def after (dataWidth : Nat) (steps : List Instruction) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  liftIngress dataWidth logical (WordHashCommonBackendIngress.profile dataWidth steps (ingress dataWidth logical)).1

def InputRep (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (input : Input dataWidth) : Prop :=
  ∀ source,physical.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (incomingRegister source))=
    WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)

def instruction (dataWidth : Nat) (step : Instruction) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (.core (WordHashCommonBackendCPUInstructions.program (.move (register (.extra .value)) (incomingRegister step.2))))
    (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth step.1))

def program (dataWidth : Nat) : List Instruction → WordHashCommonBackendCPUTarget.Program dataWidth
  | [] => .core .skip
  | first::rest => .sequence (instruction dataWidth first) (program dataWidth rest)

theorem incoming_get (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (source : Source) :
    WordHashCommonBackendCPULenses.get logical (incomingRegister source)=(ingress dataWidth logical).incoming source := rfl

theorem input_from_memory (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (input : Input dataWidth)
    (bank : Rep dataWidth physical.core.memory logical) (incoming : InputRep dataWidth physical input) :
    WordHashCommonBackendIngress.InputRep (ingress dataWidth logical) input := by
  intro source
  have value:=incoming source
  rw [bank.bank,incoming_get] at value
  exact value

theorem input_to_memory (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (input : Input dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (incoming : WordHashCommonBackendIngress.InputRep (ingress dataWidth logical) input) : InputRep dataWidth physical input := by
  intro source
  rw [bank.bank,incoming_get]
  exact incoming source

theorem load_effect (dataWidth : Nat) (source : Source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    loadView dataWidth source logical=liftIngress dataWidth logical (WordHashCommonBackendIngress.load dataWidth source (ingress dataWidth logical)).1 := rfl

theorem instruction_effect (dataWidth : Nat) (step : Instruction) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUFields.lift dataWidth (loadView dataWidth step.2 logical)
      (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth step.1)
        (backend dataWidth (loadView dataWidth step.2 logical))).1=afterInstruction dataWidth step logical := rfl

theorem after_cons (dataWidth : Nat) (first : Instruction) (rest : List Instruction) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    after dataWidth (first::rest) logical=after dataWidth rest (afterInstruction dataWidth first logical) := rfl

theorem after_observations (dataWidth : Nat) (steps : List Instruction) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    (ingress dataWidth (after dataWidth steps logical)).incoming=(ingress dataWidth logical).incoming ∧
    (backend dataWidth (after dataWidth steps logical)).extra .address=(backend dataWidth logical).extra .address := by
  induction steps generalizing logical with
  | nil => exact ⟨rfl,rfl⟩
  | cons first rest ih =>
    rw [after_cons]
    have later:=ih (afterInstruction dataWidth first logical)
    exact ⟨later.1,later.2.trans (WordHashCommonBackendPayloadFrame.ingress_instruction_address dataWidth first (ingress dataWidth logical))⟩

theorem observations_to_memory (dataWidth : Nat)
    (before following : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (oldView nextView : WordHashCommonBackendOwnedCaller.State dataWidth) (input : Input dataWidth)
    (oldBank : Rep dataWidth before.core.memory oldView) (nextBank : Rep dataWidth following.core.memory nextView)
    (incoming : InputRep dataWidth before input)
    (sameInput : (ingress dataWidth nextView).incoming=(ingress dataWidth oldView).incoming)
    (samePayload : (backend dataWidth nextView).extra .address=(backend dataWidth oldView).extra .address) :
    InputRep dataWidth following input ∧
    following.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address)))=
      before.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address))) := by
  constructor
  · apply input_to_memory dataWidth following nextView input nextBank
    intro source
    change (ingress dataWidth nextView).incoming source=_
    rw [sameInput]
    exact input_from_memory dataWidth before oldView input oldBank incoming source
  · rw [nextBank.bank,oldBank.bank,WordHashCommonBackendCPUFields.get_backend,WordHashCommonBackendCPUFields.get_backend]
    exact samePayload

theorem instruction_correct_cost (dataWidth : Nat) (step : Instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (input : Input dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendIngress.InputRep (ingress dataWidth logical) input) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (instruction dataWidth step) physical).1.core.memory (afterInstruction dataWidth step logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (afterInstruction dataWidth step logical))
      {reference with store:=WordHashFlatCaller.write reference.store step.1 (WordHashCallerIngress.read input step.2)} ∧
    Cache dataWidth (backend dataWidth (afterInstruction dataWidth step logical)) ∧
    WordHashCommonBackendIngress.InputRep (ingress dataWidth (afterInstruction dataWidth step logical)) input ∧
    (WordHashCommonBackendCPUTarget.execute (instruction dataWidth step) physical).2≤27 := by
  have moved:=WordHashCommonBackendCPUInstructions.execute_rep dataWidth
    (.move (register (.extra .value)) (incomingRegister step.2)) physical.core logical bank True.intro
  have loadedCache : Cache dataWidth (backend dataWidth (loadView dataWidth step.2 logical)) := by
    change Cache dataWidth (WordHashCommonBackendMachine.put (backend dataWidth logical) .value ((ingress dataWidth logical).incoming step.2))
    exact WordHashCommonBackendSnapshot.private_cache _ _ cache .value _ rfl
  have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth step.1
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUInstructions.program
      (.move (register (.extra .value)) (incomingRegister step.2)))) physical).1
    (loadView dataWidth step.2 logical) moved loadedCache
  rw [instruction_effect] at written
  have specification:=WordHashCommonBackendIngress.instruction_refines dataWidth step (ingress dataWidth logical) input reference core cache incoming
  refine ⟨written.1,specification.1,specification.2.1,specification.2.2,?_⟩
  change 4+(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth step.1))
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUInstructions.program
      (.move (register (.extra .value)) (incomingRegister step.2)))) physical).1).2≤27
  rw [written.2]
  exact Nat.le_refl 27

theorem profile_correct_cost (dataWidth : Nat) (steps : List Instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (input : Input dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendIngress.InputRep (ingress dataWidth logical) input) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth steps) physical).1.core.memory (after dataWidth steps logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth steps logical)) (WordHashPhysicalCaller.ingress input steps reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth steps logical)) ∧
    WordHashCommonBackendIngress.InputRep (ingress dataWidth (after dataWidth steps logical)) input ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth steps) physical).2≤27*steps.length := by
  induction steps generalizing physical logical reference with
  | nil => exact ⟨bank,core,cache,incoming,Nat.le_refl 0⟩
  | cons first rest ih =>
    have head:=instruction_correct_cost dataWidth first physical logical reference input bank core cache incoming
    have tail:=ih (WordHashCommonBackendCPUTarget.execute (instruction dataWidth first) physical).1
      (afterInstruction dataWidth first logical) _ head.1 head.2.1 head.2.2.1 head.2.2.2.1
    rw [after_cons]
    refine ⟨tail.1,tail.2.1,tail.2.2.1,tail.2.2.2.1,?_⟩
    change (WordHashCommonBackendCPUTarget.execute (instruction dataWidth first) physical).2+
      (WordHashCommonBackendCPUTarget.execute (program dataWidth rest)
        (WordHashCommonBackendCPUTarget.execute (instruction dataWidth first) physical).1).2≤27*(rest.length+1)
    have headBound:=head.2.2.2.2
    have tailBound:=tail.2.2.2.2
    omega

theorem ready_state (dataWidth : Nat) (steps : List Instruction) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : InputRep dataWidth state.val input) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (WordHashCommonBackendCPUTargetRuntime.run (program dataWidth steps) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth steps state.val logical reference input bank core cache
    (input_from_memory dataWidth state.val logical input bank incoming)
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨after dataWidth steps logical,WordHashPhysicalCaller.ingress input steps reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (steps : List Instruction) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : InputRep dataWidth state.val input) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (program dataWidth steps) state.val,ready_state dataWidth steps state input incoming⟩

def charge (dataWidth : Nat) (steps : List Instruction) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (program dataWidth steps) state.val).2

theorem erasure (dataWidth : Nat) (steps : List Instruction) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : InputRep dataWidth state.val input) :
    (WordHashCommonBackendCPUTarget.execute (program dataWidth steps) state.val).1=(run dataWidth steps state input incoming).val :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (steps : List Instruction) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : InputRep dataWidth state.val input) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth steps state input incoming).val.core.memory (after dataWidth steps logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth steps logical)) (WordHashPhysicalCaller.ingress input steps reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth steps logical)) ∧ InputRep dataWidth (run dataWidth steps state input incoming).val input ∧
    (run dataWidth steps state input incoming).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address)))=
      state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address))) ∧
    charge dataWidth steps state≤27*steps.length := by
  have actual:=profile_correct_cost dataWidth steps state.val logical reference input bank core cache
    (input_from_memory dataWidth state.val logical input bank incoming)
  rw [erasure dataWidth steps state input incoming] at actual
  have observed:=after_observations dataWidth steps logical
  have transferred:=observations_to_memory dataWidth state.val (run dataWidth steps state input incoming).val logical
    (after dataWidth steps logical) input bank actual.1 incoming observed.1 observed.2
  exact ⟨actual.1,actual.2.1,actual.2.2.1,transferred.1,transferred.2,actual.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUIngress
