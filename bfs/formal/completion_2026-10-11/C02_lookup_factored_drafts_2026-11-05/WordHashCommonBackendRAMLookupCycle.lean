module
public import WordHashCommonBackendRAMLookupComposition
public import WordHashCommonBackendRAMLookupObservation
public import WordHashCommonBackendRAMLookupSpecialization
public import WordHashCommonBackendRAMLookupAdvance
public import WordHashCommonBackendCPULookupRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupCycle
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile
  WordHashCommonBackendRAMLookupComposition.finish

-- C02.2b: one finite block, a conditional exit, and a fixed edge to this block.
-- Source construction and placement are separate C02.2c obligations.
structure Code (dataWidth : Nat) where
  body : WordHashCommonBackendCPUTarget.Program dataWidth
  comparison : WordHashCommonPrimitive.Comparison
  left : WordHashCommonPrimitive.Register
  right : WordHashCommonPrimitive.Register

def code (dataWidth : Nat) (base : Word dataWidth) : Code dataWidth :=
  ⟨.sequence (WordHashCommonBackendRAMLookupAdvance.code dataWidth base)
    (.sequence (WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .next 0)
      (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next)))),
    .equal,.y,.z⟩

def measureCode (dataWidth : Nat) (block : Code dataWidth) (state : State (layout dataWidth budget)) :
    (State (layout dataWidth budget) × Bool) × Nat :=
  let moved:=WordHashCommonBackendCPUTarget.execute block.body state
  ((moved.1,WordHashCommonPrimitive.compare block.comparison
    (moved.1.core.registers block.left) (moved.1.core.registers block.right)),moved.2+1)

def run (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    State (layout dataWidth budget) × Bool :=
  let block:=code dataWidth base
  let moved:=WordHashCommonBackendCPUTargetRuntime.run block.body state
  (moved,WordHashCommonPrimitive.compare block.comparison
    (moved.core.registers block.left) (moved.core.registers block.right))

-- The conditional edge costs one operation; the backward edge is counted later.
def profile (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (State (layout dataWidth budget) × Bool) × Nat :=
  measureCode dataWidth (code dataWidth base) state

theorem profile_original (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    profile dataWidth base state=
  let block:=code dataWidth base
  let moved:=WordHashCommonBackendCPUTarget.execute block.body state
  ((moved.1,WordHashCommonPrimitive.compare block.comparison
    (moved.1.core.registers block.left) (moved.1.core.registers block.right)),moved.2+1) := by
  rfl

theorem measured_sequence (dataWidth : Nat) (first : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State (layout dataWidth budget)) :
    measureCode dataWidth
      ⟨.sequence first (.sequence (WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .next 0)
        (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next)))),
        .equal,.y,.z⟩ state=
      WordHashCommonBackendRAMLookupComposition.finish dataWidth (WordHashCommonBackendCPUTarget.execute first state) := by
  exact WordHashCommonBackendRAMLookupSpecialization.sequence dataWidth first state

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    profile dataWidth base state=WordHashCommonBackendCPULookupRound.profile dataWidth base state := by
  exact (measured_sequence dataWidth
    (WordHashCommonBackendRAMLookupAdvance.code dataWidth base) state).trans
    ((congrArg (WordHashCommonBackendRAMLookupComposition.finish dataWidth)
      (WordHashCommonBackendRAMLookupAdvance.execute_eq dataWidth base state)).trans
        (WordHashCommonBackendRAMLookupComposition.reference dataWidth base state).symm)

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth base state).1=run dataWidth base state := by
  simp only [profile,measureCode,run,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    run dataWidth base state=WordHashCommonBackendCPURoundRuntime.round dataWidth base state := by
  exact (erasure dataWidth base state).symm.trans
    ((congrArg Prod.fst (profile_eq dataWidth base state)).trans
      (WordHashCommonBackendCPURoundRuntime.round_erasure dataWidth base state))

end DynamicLexBFS.WordHashCommonBackendRAMLookupCycle
