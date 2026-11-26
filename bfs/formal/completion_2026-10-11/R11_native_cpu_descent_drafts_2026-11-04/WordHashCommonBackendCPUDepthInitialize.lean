module
public import WordHashCommonBackendCPUDepthTest
public import WordHashCommonBackendUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDepthInitialize
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (project lift Typed)

def code (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.literal .x (word (width (layout dataWidth budget)) 0)))))
    (WordHashCommonBackendCPUDepthFields.captureCode dataWidth .x)

def after (dataWidth : Nat) (logical : State dataWidth) : State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendDepth.execute (WordHashCommonBackendUnlink.initialProgram dataWidth) (project dataWidth logical)).1

def raw (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects (dataWidth : Nat) (logical : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth) logical).1=after dataWidth logical := rfl

theorem safe (dataWidth : Nat) (logical : State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth) logical := ⟨True.intro,True.intro⟩

theorem count (dataWidth : Nat) (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth)) physical).2.length=7 := rfl

theorem erasure (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) physical).1=raw dataWidth physical :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem ready (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth) state.val.core logical bank (safe dataWidth logical)
  rw [effects] at actual
  have rawBank : Rep dataWidth (raw dataWidth state.val).core.memory (after dataWidth logical) := by
    have target : Rep dataWidth
        (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) state.val).1.core.memory
        (after dataWidth logical) := actual.1
    rw [erasure] at target
    exact target
  have snapshot:=WordHashCommonBackendUnlink.initial_snapshot dataWidth (project dataWidth logical)
  refine ⟨after dataWidth logical,reference,rawBank,?_,?_⟩
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendCore.snapshot_core reference core snapshot
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendSnapshot.transport_cache cache snapshot

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state.val,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth state).val.core.memory (after dataWidth logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧
      Typed dataWidth (run dataWidth state).val (word dataWidth 0) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth (after dataWidth logical)=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) state.val).2=7 := by
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth) state.val.core logical bank (safe dataWidth logical)
  rw [effects] at actual
  have rawBank : Rep dataWidth (run dataWidth state).val.core.memory (after dataWidth logical) := by
    have target : Rep dataWidth
        (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth))) state.val).1.core.memory
        (after dataWidth logical) := actual.1
    rw [erasure] at target
    exact target
  have snapshot:=WordHashCommonBackendUnlink.initial_snapshot dataWidth (project dataWidth logical)
  refine ⟨rawBank,?_,?_,?_,WordHashCommonBackendCPUDepthFields.frame_lift _ _ _,count _ _⟩
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendCore.snapshot_core reference core snapshot
  · rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
    exact WordHashCommonBackendSnapshot.transport_cache cache snapshot
  · apply (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ rawBank).2
    rw [after,WordHashCommonBackendCPUDepthFields.project_lift]
    exact WordHashCommonBackendUnlink.initial_depth dataWidth (project dataWidth logical)

theorem typed_zero (dataWidth : Nat) (state : Live dataWidth) : Typed dataWidth (run dataWidth state).val (word dataWidth 0) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  exact (correct_cost dataWidth state logical reference bank core cache).2.2.2.1

theorem fuel_unchanged (dataWidth : Nat) (state : Live dataWidth) : fuel dataWidth (run dataWidth state).val=fuel dataWidth state.val := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=correct_cost dataWidth state logical reference bank core cache
  exact (WordHashCommonBackendCPULookupRound.fuel_matches dataWidth (run dataWidth state).val
    (after dataWidth logical) reference actual.1 actual.2.1).trans
      (WordHashCommonBackendCPULookupRound.fuel_matches dataWidth state.val logical reference bank core).symm

end DynamicLexBFS.WordHashCommonBackendCPUDepthInitialize
