module
public import WordHashCommonBackendCPUHashRuntime
public import WordHashCommonBackendBankFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankFront
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Live dataWidth :=
  let entered:=WordHashCommonBackendCPUIngress.run dataWidth WordHashCallerIngress.program state input incoming
  let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) entered
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.setup destination) loaded

def after (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  let entered:=WordHashCommonBackendCPUIngress.run dataWidth WordHashCallerIngress.program state input incoming
  let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) entered
  WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.setup destination) loaded.val
    (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .argument) entered.val
      (WordHashCommonBackendCPUIngress.after dataWidth WordHashCallerIngress.program logical))

def charge (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Nat :=
  let entered:=WordHashCommonBackendCPUIngress.run dataWidth WordHashCallerIngress.program state input incoming
  let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) entered
  WordHashCommonBackendCPUIngress.charge dataWidth WordHashCallerIngress.program state+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .argument))) entered.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.setup destination))) loaded.val).2

def frontBound : Nat := 2133+(WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55)

def hashedRun (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Live dataWidth :=
  WordHashCommonBackendCPUHashRuntime.run dataWidth reg (run dataWidth destination state input incoming)

def hashedAfter (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  WordHashCommonBackendCPUHashRuntime.after dataWidth reg (after dataWidth destination state input incoming logical)

def hashedCharge (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Nat :=
  charge dataWidth destination state input incoming+
    WordHashCommonBackendCPUHashRuntime.charge dataWidth reg (run dataWidth destination state input incoming)

def hashedBound : Nat := frontBound+434

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth destination state input incoming).val.core.memory (after dataWidth destination state input incoming logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth destination state input incoming logical))
      (WordHashCommonBackendBankFront.expected destination false input reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth destination state input incoming logical)) ∧
    WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth destination state input incoming).val input ∧
    (run dataWidth destination state input incoming).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address)))=
      state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address))) ∧
    charge dataWidth destination state input incoming≤frontBound := by
  unfold run charge after
  dsimp only
  generalize entered_eq : WordHashCommonBackendCPUIngress.run dataWidth WordHashCallerIngress.program state input incoming = entered
  generalize loaded_eq : WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) entered = loaded
  have first:=WordHashCommonBackendCPUIngress.correct_cost dataWidth WordHashCallerIngress.program state input incoming logical reference bank core cache
  rw [entered_eq] at first
  let firstView:=WordHashCommonBackendCPUIngress.after dataWidth WordHashCallerIngress.program logical
  let secondView:=WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .argument) entered.val firstView
  let finalView:=WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.setup destination) loaded.val secondView
  have second:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .argument) entered firstView _ first.1 first.2.1 first.2.2.1
  rw [loaded_eq,WordHashCommonBackendCPUCoreCallback.caller_result] at second
  have last:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.setup destination) loaded secondView _ second.1 second.2.1 second.2.2.1
  rw [WordHashCommonBackendCPUHashRuntime.ABI_result dataWidth (.setup destination) (WordHashABICallSetup.program destination) rfl] at last
  have firstObservations:=WordHashCommonBackendCPUIngress.after_observations dataWidth WordHashCallerIngress.program logical
  have secondObservations:=WordHashCommonBackendCPUHashRuntime.callback_observations dataWidth (.caller .argument) entered.val firstView
  have lastObservations:=WordHashCommonBackendCPUHashRuntime.callback_observations dataWidth (.setup destination) loaded.val secondView
  have observations:=WordHashCommonBackendCPUIngress.observations_to_memory dataWidth state.val
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.setup destination) loaded).val logical finalView input bank last.1 incoming
    (lastObservations.1.trans (secondObservations.1.trans firstObservations.1))
    (lastObservations.2.trans (secondObservations.2.trans firstObservations.2))
  have firstBound : WordHashCommonBackendCPUIngress.charge dataWidth WordHashCallerIngress.program state≤2133 := by
    simpa only [WordHashCallerIngress.program_length] using first.2.2.2.2.2
  exact ⟨last.1,last.2.1,last.2.2.1,observations.1,observations.2,
    Nat.add_le_add (Nat.add_le_add firstBound second.2.2.2) last.2.2.2⟩

theorem hashed_correct_cost (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : Live dataWidth) (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (hashedRun dataWidth destination reg state input incoming).val.core.memory (hashedAfter dataWidth destination reg state input incoming logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (hashedAfter dataWidth destination reg state input incoming logical))
      (WordHashPhysicalABI.hash reg (WordHashCommonBackendBankFront.expected destination false input reference)) ∧
    Cache dataWidth (backend dataWidth (hashedAfter dataWidth destination reg state input incoming logical)) ∧
    WordHashCommonBackendCPUIngress.InputRep dataWidth (hashedRun dataWidth destination reg state input incoming).val input ∧
    (hashedRun dataWidth destination reg state input incoming).val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address)))=
      state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address))) ∧
    hashedCharge dataWidth destination reg state input incoming≤hashedBound := by
  unfold hashedRun hashedCharge
  generalize prepared_eq : run dataWidth destination state input incoming = prepared
  have first:=correct_cost dataWidth destination state input incoming logical reference bank core cache
  rw [prepared_eq] at first
  let view:=after dataWidth destination state input incoming logical
  have last:=WordHashCommonBackendCPUHashRuntime.correct_cost dataWidth reg prepared view _ first.1 first.2.1 first.2.2.1
  have lastObservations:=WordHashCommonBackendCPUHashRuntime.observations dataWidth reg view
  have observations:=WordHashCommonBackendCPUIngress.observations_to_memory dataWidth prepared.val
    (WordHashCommonBackendCPUHashRuntime.run dataWidth reg prepared).val view (WordHashCommonBackendCPUHashRuntime.after dataWidth reg view)
    input first.1 last.1 first.2.2.2.1 lastObservations.1 lastObservations.2
  exact ⟨last.1,last.2.1,last.2.2.1,observations.1,observations.2.trans first.2.2.2.2.1,
    Nat.add_le_add first.2.2.2.2.2 last.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUBankFront
