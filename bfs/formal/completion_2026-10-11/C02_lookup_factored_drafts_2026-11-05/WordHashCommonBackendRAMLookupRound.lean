module
public import WordHashCommonBackendRAMLookupCycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupRound
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendRAMLookupCycle.run dataWidth base state.val).1 := by
  rw [WordHashCommonBackendRAMLookupCycle.run_eq]
  exact WordHashCommonBackendCPULookupRuntime.ready dataWidth base state

def step (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Bool :=
  let moved:=WordHashCommonBackendRAMLookupCycle.run dataWidth base state.val
  (⟨moved.1,ready dataWidth base state⟩,moved.2)

-- The conditional edge is in Cycle.profile; a continuing edge adds one jump.
def charged (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let moved:=step dataWidth base state
  (moved,(WordHashCommonBackendRAMLookupCycle.profile dataWidth base state.val).2+
    (if moved.2 then 0 else 1))

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (charged dataWidth base state).1=(WordHashCommonBackendCPULookupRound.round dataWidth base state).1 := by
  have same:=(WordHashCommonBackendRAMLookupCycle.run_eq dataWidth base state.val).trans
    (WordHashCommonBackendCPURoundRuntime.round_erasure dataWidth base state.val).symm
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst same
  · change (WordHashCommonBackendRAMLookupCycle.run dataWidth base state.val).2=
      (WordHashCommonBackendCPULookupRound.profile dataWidth base state.val).1.2
    exact congrArg Prod.snd same

theorem decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(charged dataWidth base state).1.2=true) :
    fuel dataWidth (charged dataWidth base state).1.1.val<fuel dataWidth state.val := by
  rw [erasure] at continuing ⊢
  exact WordHashCommonBackendCPULookupRound.round_decreases dataWidth base state continuing

theorem bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (view : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference)
    (cache : Cache dataWidth (backend dataWidth view)) :
    (charged dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+679 := by
  have original:=(WordHashCommonBackendCPULookupRound.ready dataWidth base state.val view reference bank core cache).2.2.2.2
  have edge : (if (step dataWidth base state).2 then 0 else 1)≤1 := by split <;> decide
  change (WordHashCommonBackendRAMLookupCycle.profile dataWidth base state.val).2+_≤_
  rw [WordHashCommonBackendRAMLookupCycle.profile_eq]
  exact Nat.le_trans (Nat.add_le_add original edge) (by rw [Nat.add_assoc];exact Nat.le_refl _)

end DynamicLexBFS.WordHashCommonBackendRAMLookupRound
