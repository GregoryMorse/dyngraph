module
public import WordHashCommonBackendCPUDepthRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDepthTest
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUDepthFields (project lift Typed)

def code (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUDepthFields.readCode dataWidth .x)
    (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.literal .y (word (width (layout dataWidth budget)) 0)))))

def after (dataWidth : Nat) (logical : State dataWidth) : State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendDepthTest.profile dataWidth (project dataWidth logical)).1.1

def profile (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let prepared:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))) prepared.1
  ((staged.1,WordHashCommonPrimitive.compare .equal (staged.1.core.registers .y) (staged.1.core.registers .z)),prepared.2+staged.2+1)

def raw (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool :=
  let prepared:=WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical
  let staged:=WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))) prepared
  (staged,WordHashCommonPrimitive.compare .equal (staged.core.registers .y) (staged.core.registers .z))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects (dataWidth : Nat) (logical : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth) logical).1=after dataWidth logical := rfl

theorem safe (dataWidth : Nat) (logical : State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth) logical := ⟨True.intro,True.intro⟩

theorem count (dataWidth : Nat) (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth)) physical).2.length=7 := rfl

theorem profile_correct_cost (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (profile dataWidth physical).1.1.core.memory (after dataWidth logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧
      (profile dataWidth physical).1.2=decide ((project dataWidth logical).depth.val=0) ∧ (profile dataWidth physical).2=12 := by
  have prepared:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth) physical.core logical bank (safe dataWidth logical)
  rw [effects] at prepared
  have staged:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth .equal .x .y
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical).1
    (after dataWidth logical) prepared.1
  have snapshot:=WordHashCommonBackendDepthTest.profile_snapshot dataWidth (project dataWidth logical)
  have represented : Rep dataWidth (profile dataWidth physical).1.1.core.memory (after dataWidth logical) := by
    dsimp only [profile]
    rw [staged.1]
    exact prepared.1
  refine ⟨represented,?_,?_,?_,?_⟩
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendCore.snapshot_core reference core snapshot
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendSnapshot.transport_cache cache snapshot
  · change WordHashCommonPrimitive.compare .equal _ _=_
    rw [staged.2.2]
    exact WordHashCommonBackendDepthTest.profile_flag dataWidth (project dataWidth logical)
  · change (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical).2+_+1=12
    rw [staged.2.1]
    have seven : (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical).2=7 := count dataWidth physical.core
    rw [seven]

theorem erasure (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (profile dataWidth physical).1=raw dataWidth physical := by
  simp only [profile,raw,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state.val).1 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth logical,reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  let result:=raw dataWidth state.val
  (⟨result.1,ready dataWidth state⟩,result.2)

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth state).1.val.core.memory (after dataWidth logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth (after dataWidth logical)=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (run dataWidth state).2=decide ((state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register)).val=0) ∧
      (profile dataWidth state.val).2=12 := by
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  refine ⟨actual.1,actual.2.1,actual.2.2.1,WordHashCommonBackendCPUDepthFields.frame_lift _ _ _,?_,actual.2.2.2.2⟩
  rw [bank.bank WordHashCommonBackendCPUDepthFields.register,WordHashCommonBackendCPUDepthFields.get_depth]
  exact actual.2.2.2.1

theorem typed (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val depth) :
    Typed dataWidth (run dataWidth state).1.val depth := by
  have actual:=correct_cost dataWidth state logical reference bank core cache
  apply (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ actual.1).2
  rw [after,WordHashCommonBackendCPUDepthFields.project_lift,WordHashCommonBackendDepthTest.profile_depth]
  exact (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ bank).1 initial

theorem fuel_unchanged (dataWidth : Nat) (state : Live dataWidth) :
    fuel dataWidth (run dataWidth state).1.val=fuel dataWidth state.val := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=correct_cost dataWidth state logical reference bank core cache
  have before:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth state.val logical reference bank core
  have following:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth (run dataWidth state).1.val
    (after dataWidth logical) reference actual.1 actual.2.1
  exact following.trans before.symm

end DynamicLexBFS.WordHashCommonBackendCPUDepthTest
