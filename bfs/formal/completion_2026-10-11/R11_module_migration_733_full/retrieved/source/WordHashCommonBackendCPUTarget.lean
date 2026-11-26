module
public import WordHashCommonBackendCPUWordShift

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUTarget
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendOwnedCaller (CPURegister)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

inductive Program (dataWidth : Nat) where
  | core (code : WordHashCommonPrimitive.Program (layout dataWidth budget))
  | call (entry : WordHashCommonFamily.Entry)
  | shift (direction : WordHashCommonBackendCPUWordShift.Direction) (destination left amount : CPURegister)
  | sequence (first second : Program dataWidth)
  | branch (comparison : WordHashCommonPrimitive.Comparison) (left right : WordHashCommonPrimitive.Register) (yes no : Program dataWidth)

def execute {dataWidth : Nat} : Program dataWidth → State (layout dataWidth budget) → State (layout dataWidth budget) × Nat
  | .core code,state =>
      let result:=WordHashCommonPrimitive.execute code state.core
      ({state with core:=result.1},result.2.length)
  | .call entry,state => WordHashCommonBackendCPUCallback.run dataWidth entry state
  | .shift direction destination left amount,state =>
      let result:=WordHashCommonBackendCPUWordShift.execute dataWidth direction destination left amount state.core
      ({state with core:=result.1},result.2)
  | .sequence first second,state =>
      let before:=execute first state
      let after:=execute second before.1
      (after.1,before.2+after.2)
  | .branch comparison left right yes no,state =>
      let selected:=if WordHashCommonPrimitive.compare comparison (state.core.registers left) (state.core.registers right)
        then execute yes state else execute no state
      (selected.1,1+selected.2)

def compile {dataWidth : Nat} : WordHashCommonBackendMachine.Program dataWidth → Program dataWidth
  | .core code => .core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUMetadata.translate code))
  | .read source destination => .core (WordHashCommonBackendCPUFields.read dataWidth source destination)
  | .capture destination source => .core (WordHashCommonBackendCPUFields.capture dataWidth destination source)
  | .sequence first second => .sequence (compile first) (compile second)
  | .branch comparison left right yes no =>
      .sequence (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
        (WordHashCommonBackendCPUPrimitive.ordinary left) (WordHashCommonBackendCPUPrimitive.ordinary right)))
        (.branch comparison .y .z (compile yes) (compile no))
  | .callback entry => .call entry

theorem read_correct_cost (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (destination : WordHashCommonPrimitive.Register)
    (physical : State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (execute (compile (.read source destination)) physical).1.core.memory
      (WordHashCommonBackendCPUFields.lift dataWidth logical (WordHashCommonBackendMachine.execute (.read source destination)
        (WordHashCommonBackendCPUFields.backend dataWidth logical)).1) ∧
    (execute (compile (.read source destination)) physical).2=4 :=
  WordHashCommonBackendCPUFields.read_correct_cost dataWidth source destination physical.core logical represented

theorem capture_correct_cost (dataWidth : Nat) (destination : WordHashCommonBackendMachine.Field) (source : WordHashCommonPrimitive.Register)
    (physical : State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (execute (compile (.capture destination source)) physical).1.core.memory
      (WordHashCommonBackendCPUFields.lift dataWidth logical (WordHashCommonBackendMachine.execute (.capture destination source)
        (WordHashCommonBackendCPUFields.backend dataWidth logical)).1) ∧
    (execute (compile (.capture destination source)) physical).2=4 :=
  WordHashCommonBackendCPUFields.capture_correct_cost dataWidth destination source physical.core logical represented

theorem core_correct_cost (dataWidth : Nat) (code : WordHashCommonMetadataMachine.Program (layout dataWidth budget))
    (physical : State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical)
    (safe : WordHashCommonBackendCPUProgram.Safe (WordHashCommonBackendCPUMetadata.translate code) logical) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (execute (compile (.core code)) physical).1.core.memory
      (WordHashCommonBackendCPUFields.lift dataWidth logical (WordHashCommonBackendMachine.execute (.core code)
        (WordHashCommonBackendCPUFields.backend dataWidth logical)).1) ∧
    (execute (compile (.core code)) physical).2≤8*(WordHashCommonBackendMachine.execute (.core code)
      (WordHashCommonBackendCPUFields.backend dataWidth logical)).2 :=
  WordHashCommonBackendCPUMetadata.correct_cost dataWidth code physical.core logical represented safe

theorem branch_prefix (dataWidth : Nat) (comparison : WordHashCommonPrimitive.Comparison)
    (left right : WordHashCommonPrimitive.Register) (physical : State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical) :
    let staged:=execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary left) (WordHashCommonBackendCPUPrimitive.ordinary right))) physical
    staged.1.core.memory=physical.core.memory ∧ staged.2=4 ∧
      WordHashCommonPrimitive.compare comparison (staged.1.core.registers .y) (staged.1.core.registers .z)=
        WordHashCommonPrimitive.compare comparison
          ((WordHashCommonBackendCPUFields.backend dataWidth logical).machine.core.registers left)
          ((WordHashCommonBackendCPUFields.backend dataWidth logical).machine.core.registers right) := by
  exact ⟨WordHashCommonBackendCPUProgram.comparison_memory dataWidth _ _ physical.core,
    WordHashCommonBackendCPUProgram.comparison_count dataWidth _ _ physical.core,
    WordHashCommonBackendCPUProgram.comparison_select dataWidth comparison _ _ physical.core logical represented⟩

theorem callback_correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (physical : State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : WordHashCommonBackendCPUCallbackContinuation.Ready dataWidth physical logical typed) :
    WordHashCommonBackendCPUCallbackContinuation.Ready dataWidth (execute (compile (.callback entry)) physical).1
      (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth entry physical logical)
      (WordHashCommonBackendCPUCallbackContinuation.typedAfter dataWidth entry typed) ∧
    (execute (compile (.callback entry)) physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.advance_ready dataWidth entry physical logical typed ready,
    (WordHashCommonBackendCPUCallback.correct_reference_cost dataWidth entry physical logical ready.1 typed ready.2.1 ready.2.2).2⟩

end DynamicLexBFS.WordHashCommonBackendCPUTarget
