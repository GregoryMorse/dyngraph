module
public import WordHashCommonBackendRAMGuardBranch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupAdvance
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

def writeCode (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat) : Program dataWidth :=
  WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.atom dataWidth
    (.literal destination (word (WordHashCommonLayout.width (layout dataWidth budget)) value)))

-- This finite program replaces both host branches in the actual lookup advance.
def code (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  WordHashCommonBackendRAMGuardBranch.code dataWidth (.argument .initialized) 0 .equal
    (writeCode dataWidth .tag 0)
    (WordHashCommonBackendRAMGuardBranch.code dataWidth (.packet false .control) 6 .less
      (.sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendLookupStep.program dataWidth base))
        (writeCode dataWidth .tag 1))
      (writeCode dataWidth .tag 0))

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTargetRuntime.run (code dataWidth base) state=
      WordHashCommonBackendCPURoundRuntime.advance dataWidth base state := by
  have measured : WordHashCommonBackendCPUTarget.execute (code dataWidth base) state=
      WordHashCommonBackendCPULookupRound.advance dataWidth base state := by
    simp only [code,WordHashCommonBackendRAMGuardBranch.execute_eq,writeCode,
      WordHashCommonBackendCPULookupRound.advance,WordHashCommonBackendCPUControlLiteral.write,
      WordHashCommonBackendCPUTarget.execute]
    split
    · rfl
    · split <;> simp only [Nat.add_assoc]
  exact (WordHashCommonBackendCPUTargetRuntime.erasure (code dataWidth base) state).symm.trans
    ((congrArg Prod.fst measured).trans
      (WordHashCommonBackendCPURoundRuntime.advance_erasure dataWidth base state))

theorem execute_eq (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTarget.execute (code dataWidth base) state=
      WordHashCommonBackendCPULookupRound.advance dataWidth base state := by
  simp only [code,WordHashCommonBackendRAMGuardBranch.execute_eq,writeCode,
    WordHashCommonBackendCPULookupRound.advance,WordHashCommonBackendCPUControlLiteral.write,
    WordHashCommonBackendCPUTarget.execute]
  split
  · rfl
  · split <;> simp only [Nat.add_assoc]

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget))
    (view : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : WordHashCommonBackendCPUInstructions.Rep dataWidth state.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (WordHashCommonBackendCPUFields.backend dataWidth view) reference)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendCPUFields.backend dataWidth view)) :
    (WordHashCommonBackendCPUTarget.execute (code dataWidth base) state).1=
        WordHashCommonBackendCPURoundRuntime.advance dataWidth base state ∧
      (WordHashCommonBackendCPUTarget.execute (code dataWidth base) state).2≤WordHashCommonROMNativeCall.allowance+665 := by
  rw [execute_eq]
  exact ⟨WordHashCommonBackendCPURoundRuntime.advance_erasure dataWidth base state,
    (WordHashCommonBackendCPULookupRound.advance_ready dataWidth base state view reference bank core cache).2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendRAMLookupAdvance
