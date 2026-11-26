module
public import WordHashCommonBackendRAMProducerStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMReadList
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers data_width valueAddress dataMask)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashInteriorUnlinkCost (Source)
open WordHashFrameReadProgram (Field)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUWordRead.run

-- A proof reference for the output of the actual load/mask instructions.
def put (dataWidth : Nat) (registers : Registers dataWidth) (entry : Source×Field) (value : Word dataWidth) : Registers dataWidth :=
  ⟨WordHashFrameReadProgram.put registers.frame entry.2 (WordHashCommonWord.embed (data_width dataWidth) value),
    valueAddress dataWidth,dataMask dataWidth⟩

def code (dataWidth : Nat) : List (Source×Field)→Program dataWidth→Program dataWidth
  | [],next => next
  | entry::rest,next => WordHashCommonBackendRAMProducerStages.read dataWidth entry.1 entry.2 (code dataWidth rest next)

def reference (dataWidth : Nat) (entries : List (Source×Field)) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) : Live dataWidth×Registers dataWidth :=
  WordHashCommonBackendCPUReadFields.run dataWidth Prod.fst (put dataWidth) entries registers state valid

def charge (dataWidth : Nat) (entries : List (Source×Field)) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) : Nat :=
  WordHashCommonBackendCPUReadFields.charge dataWidth Prod.fst (put dataWidth) entries registers state valid

theorem reference_pack (dataWidth : Nat) (entry : Source×Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    WordHashCommonBackendRAMWordCapture.reference dataWidth entry.1 entry.2 state valid registers=
      ⟨(WordHashCommonBackendCPUWordRead.run dataWidth entry.1 state valid).1.val,
        put dataWidth registers entry (WordHashCommonBackendCPUWordRead.run dataWidth entry.1 state valid).2⟩ := by
  rfl

theorem profile_refines (dataWidth : Nat) (entries : List (Source×Field)) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (code dataWidth entries next) ⟨state.val,registers⟩=
      let expected:=reference dataWidth entries state valid registers
      let tail:=profile next ⟨expected.1.val,expected.2⟩
      (tail.1,charge dataWidth entries state valid registers+4*entries.length+tail.2) := by
  induction entries generalizing state registers with
  | nil => simp only [code,reference,charge,WordHashCommonBackendCPUReadFields.run,
      WordHashCommonBackendCPUReadFields.charge,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  | cons entry rest ih =>
    rw [code,WordHashCommonBackendRAMProducerStages.read_profile dataWidth entry.1 entry.2 _ state valid registers,
      reference_pack,ih (WordHashCommonBackendCPUWordRead.run dataWidth entry.1 state valid).1
        (WordHashCommonBackendCPUWordRead.valid_after dataWidth entry.1 state valid)]
    simp only [reference,charge,WordHashCommonBackendCPUReadFields.run,
      WordHashCommonBackendCPUReadFields.charge,List.length_cons]
    apply Prod.ext
    · rfl
    · omega

end DynamicLexBFS.WordHashCommonBackendRAMReadList
