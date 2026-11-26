module
public import WordHashCommonBackendRAMPreparationLoad
public import WordHashCommonBackendCPUReservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMDiscardReads
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashInteriorUnlinkCost (Source)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUWordRead.run

-- C02-B/B2: preserve every read's CPU effect, without decoding discarded values.
def code {A : Type} (dataWidth : Nat) (operand : A→Source) : List A→Program dataWidth→Program dataWidth
  | [],next => next
  | field::rest,next => .cpu (WordHashCommonBackendCPUWordRead.program dataWidth (operand field))
      (code dataWidth operand rest next)

theorem one_profile (dataWidth : Nat) (operand : Source) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (.cpu (WordHashCommonBackendCPUWordRead.program dataWidth operand) next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUWordRead.run dataWidth operand state valid).1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUWordRead.charge dataWidth operand state+tail.2) := by
  apply WordHashCommonBackendRAMWordTransfer.cpu_profile
  apply Prod.ext
  · unfold WordHashCommonBackendCPUWordRead.run
    exact WordHashCommonBackendCPUTargetRuntime.erasure _ _
  · rfl

theorem profile_refines {A R : Type} (dataWidth : Nat) (operand : A→Source)
    (put : R→A→Word dataWidth→R) (fields : List A) (initial : R) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (code dataWidth operand fields next) ⟨state.val,registers⟩=
      let expected:=WordHashCommonBackendCPUReadFields.run dataWidth operand put fields initial state valid
      let tail:=profile next ⟨expected.1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUReadFields.charge dataWidth operand put fields initial state valid+tail.2) := by
  induction fields generalizing initial state with
  | nil => simp only [code,WordHashCommonBackendCPUReadFields.run,
      WordHashCommonBackendCPUReadFields.charge,Nat.zero_add]
  | cons field rest ih =>
    rw [code,one_profile dataWidth (operand field) _ state valid registers,
      ih (put initial field (WordHashCommonBackendCPUWordRead.run dataWidth (operand field) state valid).2)
        (WordHashCommonBackendCPUWordRead.run dataWidth (operand field) state valid).1
        (WordHashCommonBackendCPUWordRead.valid_after dataWidth (operand field) state valid)]
    simp only [WordHashCommonBackendCPUReadFields.run,WordHashCommonBackendCPUReadFields.charge]
    apply Prod.ext
    · rfl
    · omega

end DynamicLexBFS.WordHashCommonBackendRAMDiscardReads
