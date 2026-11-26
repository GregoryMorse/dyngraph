module
public import WordHashCommonBackendCPUStoredReference

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUShiftSuffix
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary metadataRegister)
open WordHashCommonBackendCPUTarget (Program execute compile)
open WordHashCommonBackendCPUInstructions (Rep)

def Operands (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (left amount : Word dataWidth) : Prop :=
  (backend dataWidth logical).machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) left ∧
  (backend dataWidth logical).machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) amount

def rightProgram (dataWidth : Nat) : Program dataWidth :=
  .sequence (.shift .right (ordinary .x) (ordinary .x) (ordinary .y)) (compile (.capture .value .x))

def leftProgram (dataWidth : Nat) : Program dataWidth :=
  .sequence (.shift .left (ordinary .x) (ordinary .x) (ordinary .y)) (compile (WordHashCommonBackendLeftShift.tail dataWidth))

def tailCPU (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .z) (metadataRegister .mask)))
    (.sequence (.instruction (.binary .bitAnd (ordinary .x) (ordinary .x) (ordinary .z)))
      (.instruction (.move (register (.extra .value)) (ordinary .x))))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

theorem right_count (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (execute (rightProgram dataWidth) physical).2=11 := rfl

theorem left_count (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (execute (leftProgram dataWidth) physical).2=22 := rfl

theorem tail_logical (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.logical (tailCPU dataWidth) logical=
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendLeftShift.tail dataWidth)
        (backend dataWidth logical)).1,3) := rfl

theorem tail_target (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    execute (compile (WordHashCommonBackendLeftShift.tail dataWidth)) physical=
      let result:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (tailCPU dataWidth)) physical.core
      ({physical with core:=result.1},result.2.length) := by
  have triple (first second third : WordHashCommonPrimitive.Program (layout dataWidth budget))
      (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      execute (.sequence (.core first) (.sequence (.core second) (.core third))) state=
        let result:=WordHashCommonPrimitive.execute (.sequence first (.sequence second third)) state.core
        ({state with core:=result.1},result.2.length) := by
    simp only [execute,WordHashCommonPrimitive.execute,List.length_append]
  exact triple
    (WordHashCommonBackendCPUInstructions.program (dataWidth:=dataWidth) (.move (ordinary .z) (metadataRegister .mask)))
    (WordHashCommonBackendCPUInstructions.program (dataWidth:=dataWidth) (.binary .bitAnd (ordinary .x) (ordinary .x) (ordinary .z)))
    (WordHashCommonBackendCPUInstructions.program (dataWidth:=dataWidth) (.move (register (.extra .value)) (ordinary .x))) physical

theorem tail_correct (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (execute (compile (WordHashCommonBackendLeftShift.tail dataWidth)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendLeftShift.tail dataWidth)
        (backend dataWidth logical)).1) := by
  have safe : WordHashCommonBackendCPUProgram.Safe (tailCPU dataWidth) logical := ⟨True.intro,True.intro,True.intro⟩
  have result:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (tailCPU dataWidth) physical.core logical represented safe
  rw [tail_logical] at result
  rw [tail_target]
  exact result.1

theorem right_correct (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (execute (rightProgram dataWidth) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendShift.suffix dataWidth (backend dataWidth logical)).1) ∧
    (execute (rightProgram dataWidth) physical).2=11 := by
  let first:=execute (.shift .right (ordinary .x) (ordinary .x) (ordinary .y)) physical
  let next:=lift dataWidth logical (WordHashCommonBackendShift.step dataWidth .x .x .y (backend dataWidth logical)).1
  have before : Rep dataWidth first.1.core.memory next :=
    (WordHashCommonBackendCPUWordShift.actual_steps_correct_cost dataWidth .right .x .x .y physical.core logical represented).1
  have after:=WordHashCommonBackendCPUTarget.capture_correct_cost dataWidth .value .x first.1 next before
  constructor
  · exact after.1
  · exact right_count dataWidth physical

theorem left_correct (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (execute (leftProgram dataWidth) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendLeftShift.suffix dataWidth (backend dataWidth logical)).1) ∧
    (execute (leftProgram dataWidth) physical).2=22 := by
  let first:=execute (.shift .left (ordinary .x) (ordinary .x) (ordinary .y)) physical
  let next:=lift dataWidth logical (WordHashCommonBackendLeftShift.step dataWidth .x .x .y (backend dataWidth logical)).1
  have before : Rep dataWidth first.1.core.memory next :=
    (WordHashCommonBackendCPUWordShift.actual_steps_correct_cost dataWidth .left .x .x .y physical.core logical represented).1
  have after:=tail_correct dataWidth first.1 next before
  constructor
  · exact after
  · exact left_count dataWidth physical

theorem right_reference (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical))
    (left amount : Word dataWidth) (operands : Operands dataWidth logical left amount) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (execute (rightProgram dataWidth) physical).1.core.memory
      (WordHashCommonBackendWrites.referencePut reference .value (word dataWidth (left.val/(2^amount.val)))) ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendShift.suffix dataWidth (backend dataWidth logical)).1 ∧
    (execute (rightProgram dataWidth) physical).2=11 := by
  have actual:=right_correct dataWidth physical logical represented
  have source:=WordHashCommonBackendShift.suffix_refines dataWidth (backend dataWidth logical) reference left amount original cache operands.1 operands.2
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendShift.suffix dataWidth (backend dataWidth logical)).1) actual.1 _ source.1,
    source.2,actual.2⟩

theorem left_reference (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical))
    (left amount : Word dataWidth) (operands : Operands dataWidth logical left amount) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (execute (leftProgram dataWidth) physical).1.core.memory
      (WordHashCommonBackendWrites.referencePut reference .value (word dataWidth (left.val*2^amount.val))) ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendLeftShift.suffix dataWidth (backend dataWidth logical)).1 ∧
    (execute (leftProgram dataWidth) physical).2=22 := by
  have actual:=left_correct dataWidth physical logical represented
  have source:=WordHashCommonBackendLeftShift.suffix_refines dataWidth (backend dataWidth logical) reference left amount original cache operands.1 operands.2
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendLeftShift.suffix dataWidth (backend dataWidth logical)).1) actual.1 _ source.1,
    source.2,actual.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUShiftSuffix
