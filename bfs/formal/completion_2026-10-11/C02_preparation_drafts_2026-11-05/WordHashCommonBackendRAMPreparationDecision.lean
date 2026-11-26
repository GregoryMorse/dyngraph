module
public import WordHashCommonBackendRAMPreparationTest
public import WordHashCommonBackendCPUPreparationDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationDecision
open WordHashLookupPacket (word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (State Registers)
open WordHashCommonBackendOwnedPreparationDecision (Code)
open WordHashCommonBackendOwnedPreparationCode (instruction)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMDecisionProgram (Agreement)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUWordRead.run
  WordHashCommonBackendCPUPreparationTest.run

-- C02-B/B2: target and reservation code never use the three literal operands.
def compile (dataWidth : Nat) : Code→Program dataWidth→Program dataWidth→Program dataWidth
  | .none,_,no => no
  | .some source,yes,_ => WordHashCommonBackendRAMProducerStages.read dataWidth source .tag yes
  | .step op next,yes,no =>
    .cpu (WordHashCommonBackendCPUArithmeticCode.program dataWidth
      (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op)) (compile dataWidth next yes no)
  | .branch condition first second,yes,no =>
    WordHashCommonBackendRAMPreparationTest.code dataWidth condition (compile dataWidth first yes no) (compile dataWidth second yes no)

-- Proof reference only; the emitted program does not evaluate this function.
def reference (dataWidth : Nat) : (instructions : Code)→(state : Live dataWidth)→
    Valid dataWidth state→Registers dataWidth→State dataWidth×Bool
  | .none,state,_,registers => (⟨state.val,registers⟩,false)
  | .some source,state,valid,registers =>
    (WordHashCommonBackendRAMWordCapture.reference dataWidth source .tag state valid registers,true)
  | .step op next,state,valid,registers => reference dataWidth next
    (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth
      (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid)
    (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth
      (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid) registers
  | .branch condition first second,state,valid,registers =>
    let tested:=WordHashCommonBackendCPUPreparationTest.run dataWidth condition state
    let ready:=WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid
    if tested.2 then reference dataWidth first tested.1 ready registers
    else reference dataWidth second tested.1 ready registers

theorem reference_agrees (dataWidth : Nat) (instructions : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (reference dataWidth instructions state valid registers)
      (WordHashCommonBackendCPUPreparationDecision.run dataWidth (word dataWidth 0) (word dataWidth 0)
        (word dataWidth 0) instructions state valid) := by
  induction instructions generalizing state registers with
  | none => exact ⟨rfl,rfl⟩
  | some source =>
    refine ⟨rfl,rfl,?_⟩
    simp only [reference,WordHashCommonBackendRAMWordCapture.reference,WordHashFrameReadProgram.get_put]
  | step op next ih => exact ih _ _ registers
  | branch condition first second ihf ihs =>
    have first:=ihf (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
      (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers
    have second:=ihs (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
      (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers
    cases flag : (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).2 <;>
      simp only [reference,WordHashCommonBackendCPUPreparationDecision.run,flag,Bool.false_eq_true,ite_false,ite_true]
    · exact second
    · exact first

theorem reference_capacity (dataWidth : Nat) (instructions : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (reference dataWidth instructions state valid registers).1.output.frame.newCapacity=registers.frame.newCapacity := by
  have retained (output : Registers dataWidth) (value : WordHashLookupPacket.Word dataWidth) :
      (WordHashFrameReadProgram.put output.frame .tag
        (WordHashCommonWord.embed (WordHashCommonBackendRAMOutputMachine.data_width dataWidth) value)).newCapacity=
        output.frame.newCapacity := by
    as_aux_lemma => rfl
  induction instructions generalizing state registers with
  | none => rfl
  | some source =>
    exact retained registers (WordHashCommonBackendCPUWordRead.run dataWidth source state valid).2
  | step op next ih =>
    exact ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth
      (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth
        (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid) registers
  | branch condition first second ihf ihs =>
    simp only [reference]
    split
    · exact ihf (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
        (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers
    · exact ihs (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
        (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers

theorem profile_refines (dataWidth : Nat) (instructions : Code) (yes no : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (compile dataWidth instructions yes no) ⟨state.val,registers⟩=
      let expected:=reference dataWidth instructions state valid registers
      let tail:=if expected.2 then profile yes expected.1 else profile no expected.1
      (tail.1,WordHashCommonBackendCPUPreparationDecision.charge dataWidth (word dataWidth 0)
        (word dataWidth 0) (word dataWidth 0) instructions state valid+
        (if expected.2 then 4 else 0)+tail.2) := by
  induction instructions generalizing state registers with
  | none =>
    simp only [compile,reference,WordHashCommonBackendCPUPreparationDecision.charge,
      Bool.false_eq_true,ite_false,Nat.zero_add]
  | some source =>
    rw [compile,WordHashCommonBackendRAMProducerStages.read_profile dataWidth source .tag _ state valid registers]
    rfl
  | step op next ih =>
    rw [compile,WordHashCommonBackendRAMProducerStages.arithmetic_one dataWidth _ _ state valid registers,
      ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth
        (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid)
        (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth
          (instruction (word dataWidth 0) (word dataWidth 0) (word dataWidth 0) op) state valid) registers]
    simp only [reference,WordHashCommonBackendCPUPreparationDecision.charge]
    apply Prod.ext
    · rfl
    · simp only [Nat.add_assoc] <;> rfl
  | branch condition first second ihf ihs =>
    rw [compile,WordHashCommonBackendRAMPreparationTest.test_profile]
    cases flag : (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).2 <;>
      simp only [reference,WordHashCommonBackendCPUPreparationDecision.charge,flag,
        Bool.false_eq_true,ite_false,ite_true]
    · rw [ihs (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
        (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers]
      dsimp only
      apply Prod.ext
      · rfl
      · simp only [Nat.add_assoc]
    · rw [ihf (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1
        (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) registers]
      dsimp only
      apply Prod.ext
      · rfl
      · simp only [Nat.add_assoc]

end DynamicLexBFS.WordHashCommonBackendRAMPreparationDecision
