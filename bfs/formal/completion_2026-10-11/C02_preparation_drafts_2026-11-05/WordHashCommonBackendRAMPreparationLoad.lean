module
public import WordHashCommonBackendRAMFrameReturnCost
public import WordHashCommonBackendCPUPreparationLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationLoad
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUOwnedArithmetic.run

-- C02-B/B2: the produced words replace the first literal of each old copy.
def code (dataWidth : Nat) (limit : Word dataWidth) (next : Program dataWidth) : Program dataWidth :=
  WordHashCommonBackendRAMDynamicCopy.code dataWidth .tag (.argument .start)
    (WordHashCommonBackendRAMDynamicCopy.code dataWidth .newCapacity (.argument .capacity)
      (WordHashCommonBackendRAMProducerStages.arithmetic dataWidth [.copy (.literal limit.val) (.parameter .bits)] next))

theorem profile_refines (dataWidth : Nat) (destination requested limit : Word dataWidth) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (destinationWord : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) destination)
    (requestedWord : registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) requested) :
    profile (code dataWidth limit next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUPreparationLoad.run dataWidth destination requested limit state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUPreparationLoad.charge dataWidth destination requested limit state valid+tail.2) := by
  rw [code,WordHashCommonBackendRAMDynamicCopy.step_profile dataWidth destination .tag _ _ state valid registers destinationWord,
    WordHashCommonBackendRAMDynamicCopy.step_profile dataWidth requested .newCapacity _ _ _ _ registers requestedWord,
    WordHashCommonBackendRAMProducerStages.arithmetic_profile]
  simp only [WordHashCommonBackendCPUPreparationLoad.run,WordHashCommonBackendCPUPreparationLoad.charge,
    WordHashCommonBackendCPUPreparationCode.run,WordHashCommonBackendCPUPreparationCode.charge,
    WordHashCommonBackendOwnedPreparationLoad.code,List.map,
    WordHashCommonBackendOwnedPreparationCode.instruction,
    WordHashCommonBackendCPUArithmeticList.run,WordHashCommonBackendCPUArithmeticList.charge]
  apply Prod.ext
  · rfl
  · omega

end DynamicLexBFS.WordHashCommonBackendRAMPreparationLoad
