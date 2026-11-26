module
public import WordHashCommonBackendCPUTargetRuntime
public import WordHashCommonBackendCPULookupLoop
public import WordHashCommonBackendLookupCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURoundRuntime
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTargetRuntime (run)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def guard (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) × Bool :=
  let checked:=run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendGuard.program dataWidth location literal)) physical
  let staged:=run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))) checked
  (staged,WordHashCommonPrimitive.compare comparison (staged.core.registers .y) (staged.core.registers .z))

def write (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.atom dataWidth
    (.literal destination (word (width (layout dataWidth budget)) value)))) physical

def test (dataWidth : Nat) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) × Bool :=
  let loaded:=write dataWidth .next 0 physical
  let staged:=run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next))) loaded
  (staged,WordHashCommonPrimitive.compare .equal (staged.core.registers .y) (staged.core.registers .z))

def advance (dataWidth : Nat) (base : Word dataWidth) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  let checked:=guard dataWidth (.argument .initialized) 0 .equal physical
  if checked.2 then write dataWidth .tag 0 checked.1
  else
    let active:=guard dataWidth (.packet false .control) 6 .less checked.1
    if active.2 then
      write dataWidth .tag 1 (run (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendLookupStep.program dataWidth base)) active.1)
    else write dataWidth .tag 0 active.1

def round (dataWidth : Nat) (base : Word dataWidth) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) × Bool :=
  test dataWidth (advance dataWidth base physical)

theorem guard_erasure (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (physical : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUGuard.profile dataWidth location literal comparison physical).1=
      guard dataWidth location literal comparison physical := by
  simp only [WordHashCommonBackendCPUGuard.profile,guard,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem write_erasure (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (physical : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUControlLiteral.write dataWidth destination value physical).1=write dataWidth destination value physical :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem test_erasure (dataWidth : Nat) (physical : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUControlLiteral.test dataWidth physical).1=test dataWidth physical := by
  simp only [WordHashCommonBackendCPUControlLiteral.test,test,WordHashCommonBackendCPUTargetRuntime.erasure,write_erasure]

theorem advance_erasure (dataWidth : Nat) (base : Word dataWidth) (physical : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPULookupRound.advance dataWidth base physical).1=advance dataWidth base physical := by
  simp only [WordHashCommonBackendCPULookupRound.advance,advance,guard_erasure,write_erasure,WordHashCommonBackendCPUTargetRuntime.erasure]
  split
  · rfl
  · split <;> rfl

theorem round_erasure (dataWidth : Nat) (base : Word dataWidth) (physical : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPULookupRound.profile dataWidth base physical).1=round dataWidth base physical := by
  simp only [WordHashCommonBackendCPULookupRound.profile,round,advance_erasure,test_erasure]

end DynamicLexBFS.WordHashCommonBackendCPURoundRuntime
