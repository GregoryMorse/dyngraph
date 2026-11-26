module
public import WordHashCommonBackendOwnedProtectedUnlink
public import WordHashCommonBackendOwnedFixed

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFoundCounters
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendControlState (value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

theorem pop_one_store (dataWidth : Nat) (base : Word dataWidth)
    (field : WordHashInteriorUnlinkCost.SavedField) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashPhysicalStack.execute base.val (.pop field) physical).store=physical.store := by
  rw [WordHashPhysicalStack.execute_eq_direct]
  simp only [WordHashPhysicalStack.directExecute]
  split <;> rfl

theorem pop_store (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.popCode physical).store=physical.store := by
  simp only [WordHashInteriorUnlinkCost.popCode,WordHashPhysicalStack.run,pop_one_store]

theorem recorded_counters (dataWidth : Nat) (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    value (WordHashCommonBackendCounterResult.reference destination physical) (headCounter destination)=
      WordHashPhysicalErase.headCount physical.core ∧
    value (WordHashCommonBackendCounterResult.reference destination physical) (liveCounter destination)=
      WordHashPhysicalErase.liveCount physical.core := by
  cases destination <;> exact ⟨rfl,rfl⟩

theorem pop_recorded_counters (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (physical : WordHashPhysicalControl.State dataWidth) :
    let after:=WordHashCommonBackendOwnedStack.reference base WordHashInteriorUnlinkCost.popCode
      (WordHashCommonBackendCounterResult.reference destination physical)
    value after (headCounter destination)=WordHashPhysicalErase.headCount after.core ∧
    value after (liveCounter destination)=WordHashPhysicalErase.liveCount after.core := by
  change value (WordHashCommonBackendCounterResult.reference destination physical) (headCounter destination)=
      (WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.popCode
        (WordHashCommonBackendCounterResult.reference destination physical).core).store.registers (.packet true .nodeTag) ∧
    value (WordHashCommonBackendCounterResult.reference destination physical) (liveCounter destination)=
      (WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.popCode
        (WordHashCommonBackendCounterResult.reference destination physical).core).store.registers (.packet true .fuel)
  simp only [WordHashCommonBackendCounterResult.reference_core,pop_store]
  exact recorded_counters dataWidth destination physical

theorem protected_counters (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool)
    (key : WordHashCommonBackendOwnedInput.Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    let after:=WordHashCommonBackendOwnedProtectedUnlink.reference base again destination key input physical
    value after (headCounter destination)=WordHashPhysicalErase.headCount after.core ∧
    value after (liveCounter destination)=WordHashPhysicalErase.liveCount after.core := by
  unfold WordHashCommonBackendOwnedProtectedUnlink.reference WordHashCommonBackendOwnedEraseUnlink.reference
    WordHashCommonBackendOwnedUnlink.reference
  dsimp only
  exact pop_recorded_counters dataWidth base destination _

theorem fixed_counters (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (operation : WordHashCommonBackendOwnedFixed.Operation) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    let after:=WordHashCommonBackendOwnedFixed.reference base destination operation input physical
    value after (headCounter destination)=WordHashPhysicalErase.headCount after.core ∧
    value after (liveCounter destination)=WordHashPhysicalErase.liveCount after.core := by
  unfold WordHashCommonBackendOwnedFixed.reference WordHashCommonBackendOwnedFixed.bodyReference
  dsimp only
  simp only [WordHashCommonBackendCounterResult.reference_core]
  exact recorded_counters dataWidth destination _

end DynamicLexBFS.WordHashCommonBackendFoundCounters
