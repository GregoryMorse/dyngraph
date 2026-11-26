module
public import WordHashCommonBackendCPUPrimitive

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUMetadata
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUPrimitive (project lift metadataRegister ordinary)
open WordHashCommonBackendCPUInstructions (Rep)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def translate {dataWidth : Nat} : WordHashCommonMetadataMachine.Program (layout dataWidth budget) → WordHashCommonBackendCPUProgram.Program dataWidth
  | .core program => WordHashCommonBackendCPUPrimitive.translate program
  | .readBase destination => .instruction (.move (ordinary destination) (metadataRegister .base))
  | .readMask destination => .instruction (.move (ordinary destination) (metadataRegister .mask))
  | .captureBase source => .instruction (.move (metadataRegister .base) (ordinary source))
  | .captureMask source => .instruction (.move (metadataRegister .mask) (ordinary source))
  | .sequence first second => .sequence (translate first) (translate second)

theorem effects_charge (dataWidth : Nat) (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget)) (state : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (translate program) state).1=
      lift state (WordHashCommonMetadataMachine.execute program (project state)).1 ∧
    (WordHashCommonBackendCPUProgram.logical (translate program) state).2≤
      (WordHashCommonMetadataMachine.execute program (project state)).2.length := by
  induction program generalizing state with
  | core program => exact WordHashCommonBackendCPUPrimitive.effects_charge dataWidth program state
  | readBase destination => exact ⟨rfl,Nat.le_refl 1⟩
  | readMask destination => exact ⟨rfl,Nat.le_refl 1⟩
  | captureBase source => exact ⟨rfl,Nat.le_refl 1⟩
  | captureMask source => exact ⟨rfl,Nat.le_refl 1⟩
  | sequence first second ihf ihs =>
    have before:=ihf state
    have after:=ihs (WordHashCommonBackendCPUProgram.logical (translate first) state).1
    constructor
    · change (WordHashCommonBackendCPUProgram.logical (translate second)
        (WordHashCommonBackendCPUProgram.logical (translate first) state).1).1=_
      simpa only [before.1,WordHashCommonBackendCPUPrimitive.project_lift,WordHashCommonBackendCPUPrimitive.lift_lift,
        WordHashCommonMetadataMachine.execute] using after.1
    · change (WordHashCommonBackendCPUProgram.logical (translate first) state).2+
        (WordHashCommonBackendCPUProgram.logical (translate second) (WordHashCommonBackendCPUProgram.logical (translate first) state).1).2≤
        ((WordHashCommonMetadataMachine.execute first (project state)).2++
          (WordHashCommonMetadataMachine.execute second (WordHashCommonMetadataMachine.execute first (project state)).1).2).length
      rw [List.length_append]
      have bound:=after.2
      rw [before.1,WordHashCommonBackendCPUPrimitive.project_lift] at bound
      rw [before.1]
      exact Nat.add_le_add before.2 bound

theorem correct_cost (dataWidth : Nat) (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget))
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth machine.memory state) (safe : WordHashCommonBackendCPUProgram.Safe (translate program) state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).1.memory
      (lift state (WordHashCommonMetadataMachine.execute program (project state)).1) ∧
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (translate program)) machine).2.length≤
      8*(WordHashCommonMetadataMachine.execute program (project state)).2.length := by
  have translated:=effects_charge dataWidth program state
  have checked:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (translate program) machine state represented safe
  exact ⟨by simpa only [translated.1] using checked.1,Nat.le_trans checked.2 (Nat.mul_le_mul_left 8 translated.2)⟩

theorem captures_safe (dataWidth : Nat) (state : State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (translate (WordHashCommonMetadataMachine.captures (layout dataWidth budget))) state := by
  exact ⟨True.intro,True.intro⟩

theorem captures_count (dataWidth : Nat) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute
      (WordHashCommonBackendCPUProgram.compile (translate (WordHashCommonMetadataMachine.captures (layout dataWidth budget)))) machine).2.length=8 := rfl

theorem initialized_captures (dataWidth : Nat) (state : State dataWidth)
    (hardware : WordHashCommonPrimitive.Bank (layout dataWidth budget)) :
    let machine : WordHashCommonPrimitive.Machine (layout dataWidth budget):=
      ⟨(WordHashCommonBackendCPUStorage.install dataWidth state (WordHashCommonBackendCPULenses.memory state)).1,hardware⟩
    Rep dataWidth (WordHashCommonPrimitive.execute
      (WordHashCommonBackendCPUProgram.compile (translate (WordHashCommonMetadataMachine.captures (layout dataWidth budget)))) machine).1.memory
      (lift state (WordHashCommonMetadataMachine.execute (WordHashCommonMetadataMachine.captures (layout dataWidth budget)) (project state)).1) ∧
    (WordHashCommonPrimitive.execute
      (WordHashCommonBackendCPUProgram.compile (translate (WordHashCommonMetadataMachine.captures (layout dataWidth budget)))) machine).2.length=8 := by
  exact ⟨(correct_cost dataWidth _ _ state (WordHashCommonBackendCPUInstructions.installed_rep dataWidth state) (captures_safe dataWidth state)).1,
    captures_count dataWidth _⟩

end DynamicLexBFS.WordHashCommonBackendCPUMetadata
