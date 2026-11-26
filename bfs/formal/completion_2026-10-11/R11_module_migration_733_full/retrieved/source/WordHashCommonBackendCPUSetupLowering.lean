module
public import WordHashCommonBackendCPUShiftSuffix

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUSetupLowering
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonBackendCPUProgram.comparisonPrefix

inductive Lowered (dataWidth : Nat) :
    WordHashCommonBackendMachine.Program dataWidth → WordHashCommonBackendCPUProgram.Program dataWidth → Prop where
  | core (code : WordHashCommonMetadataMachine.Program (layout dataWidth budget)) :
      Lowered dataWidth (.core code) (WordHashCommonBackendCPUMetadata.translate code)
  | read (source : WordHashCommonBackendMachine.Field) (destination : WordHashCommonPrimitive.Register) :
      Lowered dataWidth (.read source destination) (.instruction (.move (ordinary destination) (register (.extra source))))
  | capture (destination : WordHashCommonBackendMachine.Field) (source : WordHashCommonPrimitive.Register) :
      Lowered dataWidth (.capture destination source) (.instruction (.move (register (.extra destination)) (ordinary source)))
  | sequence {a b : WordHashCommonBackendMachine.Program dataWidth} {p q : WordHashCommonBackendCPUProgram.Program dataWidth}
      (first : Lowered dataWidth a p) (second : Lowered dataWidth b q) :
      Lowered dataWidth (.sequence a b) (.sequence p q)
  | branch (comparison : WordHashCommonPrimitive.Comparison) (left right : WordHashCommonPrimitive.Register)
      {yes no : WordHashCommonBackendMachine.Program dataWidth} {yesCode noCode : WordHashCommonBackendCPUProgram.Program dataWidth}
      (yesProof : Lowered dataWidth yes yesCode) (noProof : Lowered dataWidth no noCode) :
      Lowered dataWidth (.branch comparison left right yes no)
        (.branch comparison (ordinary left) (ordinary right) yesCode noCode)

theorem backend_lift (dataWidth : Nat) (state : WordHashCommonBackendOwnedCaller.State dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth) : backend dataWidth (lift dataWidth state next)=next := rfl

theorem lift_lift (dataWidth : Nat) (state : WordHashCommonBackendOwnedCaller.State dataWidth)
    (first second : WordHashCommonBackendMachine.State dataWidth) :
    lift dataWidth (lift dataWidth state first) second=lift dataWidth state second := rfl

theorem effects_charge (dataWidth : Nat) {source : WordHashCommonBackendMachine.Program dataWidth}
    {code : WordHashCommonBackendCPUProgram.Program dataWidth} (lowered : Lowered dataWidth source code)
    (state : WordHashCommonBackendOwnedCaller.State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical code state).1=
      lift dataWidth state (WordHashCommonBackendMachine.execute source (backend dataWidth state)).1 ∧
    (WordHashCommonBackendCPUProgram.logical code state).2≤
      (WordHashCommonBackendMachine.execute source (backend dataWidth state)).2 := by
  induction lowered generalizing state with
  | core code => exact WordHashCommonBackendCPUMetadata.effects_charge dataWidth code state
  | read source destination => exact ⟨(WordHashCommonBackendCPUFields.read_effect dataWidth state source destination).symm,Nat.le_refl 1⟩
  | capture destination source => exact ⟨(WordHashCommonBackendCPUFields.capture_effect dataWidth state destination source).symm,Nat.le_refl 1⟩
  | @sequence a b p q first second ihf ihs =>
    have before:=ihf state
    have after:=ihs (WordHashCommonBackendCPUProgram.logical p state).1
    constructor
    · change (WordHashCommonBackendCPUProgram.logical q (WordHashCommonBackendCPUProgram.logical p state).1).1=_
      simpa only [before.1,backend_lift,lift_lift,WordHashCommonBackendMachine.execute] using after.1
    · change (WordHashCommonBackendCPUProgram.logical p state).2+
        (WordHashCommonBackendCPUProgram.logical q (WordHashCommonBackendCPUProgram.logical p state).1).2≤
        (WordHashCommonBackendMachine.execute a (backend dataWidth state)).2+
          (WordHashCommonBackendMachine.execute b (WordHashCommonBackendMachine.execute a (backend dataWidth state)).1).2
      have bound:=after.2
      rw [before.1,backend_lift] at bound
      rw [before.1]
      exact Nat.add_le_add before.2 bound
  | @branch comparison left right yes no yesCode noCode yesProof noProof ihy ihn =>
    have selected : WordHashCommonPrimitive.compare comparison
        (WordHashCommonBackendCPULenses.get state (ordinary left)) (WordHashCommonBackendCPULenses.get state (ordinary right))=
        WordHashCommonPrimitive.compare comparison ((backend dataWidth state).machine.core.registers left)
          ((backend dataWidth state).machine.core.registers right) := rfl
    cases choice : WordHashCommonPrimitive.compare comparison ((backend dataWidth state).machine.core.registers left)
        ((backend dataWidth state).machine.core.registers right) with
    | false =>
      have tail:=ihn state
      have bound:=tail.2
      simp only [WordHashCommonBackendCPUProgram.logical,selected,WordHashCommonBackendMachine.execute,choice,Bool.false_eq_true,ite_false]
      exact ⟨tail.1,by omega⟩
    | true =>
      have tail:=ihy state
      have bound:=tail.2
      simp only [WordHashCommonBackendCPUProgram.logical,selected,WordHashCommonBackendMachine.execute,choice,ite_true]
      exact ⟨tail.1,by omega⟩

theorem execution (dataWidth : Nat) {source : WordHashCommonBackendMachine.Program dataWidth}
    {code : WordHashCommonBackendCPUProgram.Program dataWidth} (lowered : Lowered dataWidth source code)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical=
      let result:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile code) physical.core
      ({physical with core:=result.1},result.2.length) := by
  induction lowered generalizing physical with
  | core code => rfl
  | read source destination => rfl
  | capture destination source => rfl
  | @sequence a b p q first second ihf ihs =>
    simp only [WordHashCommonBackendCPUTarget.compile,WordHashCommonBackendCPUTarget.execute,ihf,ihs,
      WordHashCommonBackendCPUProgram.compile,WordHashCommonPrimitive.execute,List.length_append]
  | @branch comparison left right yes no yesCode noCode yesProof noProof ihy ihn =>
    cases selected : WordHashCommonPrimitive.compare comparison
        ((WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary left) (ordinary right)) physical.core).1.registers .y)
        ((WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary left) (ordinary right)) physical.core).1.registers .z) <;>
      simp only [WordHashCommonBackendCPUTarget.compile,WordHashCommonBackendCPUTarget.execute,
        WordHashCommonBackendCPUProgram.compile,WordHashCommonPrimitive.execute,selected,Bool.false_eq_true,ite_false,ite_true,
        ihy,ihn,List.length_append,List.length_cons,Nat.add_comm,Nat.add_left_comm]

theorem correct_cost (dataWidth : Nat) {source : WordHashCommonBackendMachine.Program dataWidth}
    {code : WordHashCommonBackendCPUProgram.Program dataWidth} (lowered : Lowered dataWidth source code)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical)
    (safe : WordHashCommonBackendCPUProgram.Safe code logical) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute source (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).2≤
      8*(WordHashCommonBackendMachine.execute source (backend dataWidth logical)).2 := by
  rw [execution dataWidth lowered physical]
  have effect:=effects_charge dataWidth lowered logical
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth code physical.core logical represented safe
  exact ⟨by rw [effect.1] at actual;exact actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 effect.2)⟩

end DynamicLexBFS.WordHashCommonBackendCPUSetupLowering
