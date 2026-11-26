module
public import WordHashCommonBackendRAMWordTransfer
public import WordHashCommonBackendRAMDecisionStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMDynamicCopy
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUTarget (execute)
open WordHashCommonBackendRAMOutputMachine (State Registers Wide data_width)
open WordHashCommonBackendRAMWordTransfer (Program run profile)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendActions.writeRegister

-- The first literal of the original data-word generator is replaced by a
-- move from the selector payload. Every following mask/store/write is retained.
def suffix (dataWidth : Nat) (target : WordHashCallerIR.Location) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (.core (WordHashCommonPrimitive.block [
    .literal .x (WordHashCommonBackendCPUStorage.address dataWidth (WordHashCommonBackendCPUPrimitive.ordinary .y)),
    .store .x .y]))
    (.sequence
      (WordHashCommonBackendCPUTarget.compile (.core (.sequence (.readMask .z)
        (.core (.atom (.binary .bitAnd .y .y .z))))))
      (.sequence (.core (WordHashCommonBackendCPUFields.capture dataWidth .value .y))
        (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth target))))

def code (dataWidth : Nat) (field : WordHashFrameReadProgram.Field) (target : WordHashCallerIR.Location)
    (next : Program dataWidth) : Program dataWidth :=
  .moveOutput .y field (.cpu (suffix dataWidth target) next)

theorem native_factor (dataWidth : Nat) (value : Nat) (target : WordHashCallerIR.Location)
    (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    execute (WordHashCommonBackendCPUArithmeticCode.program dataWidth (.copy (.literal value) target)) state=
      let moved:=WordHashCommonBackendCPUTargetRuntime.run
        (.core (.atom (.literal .y (WordHashLookupPacket.word _ value)))) state
      let after:=execute (suffix dataWidth target) moved
      (after.1,1+after.2) := by
  simp only [WordHashCommonBackendCPUArithmeticCode.program,WordHashCommonBackendRegisterArithmetic.copyCode,
    WordHashCommonBackendActions.source,WordHashCommonFieldGenerator.generate,
    WordHashCommonBackendCPUTarget.compile,WordHashCommonBackendCPUMetadata.translate,
    WordHashCommonBackendCPUPrimitive.translate,WordHashCommonBackendCPUPrimitive.atom,
    WordHashCommonBackendCPUProgram.compile,WordHashCommonBackendCPUInstructions.program,
    WordHashCommonBackendCPUFields.capture,suffix,execute,
    WordHashCommonBackendCPUTargetRuntime.run,WordHashCommonPrimitive.block,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.run,WordHashCommonPrimitive.events,
    List.length_append,List.length_cons,List.length_nil]
  apply Prod.ext
  · rfl
  · omega

theorem step_profile (dataWidth : Nat) (value : Word dataWidth) (field : WordHashFrameReadProgram.Field)
    (target : WordHashCallerIR.Location) (next : Program dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : WordHashFrameReadProgram.get registers.frame field=WordHashCommonWord.embed (data_width dataWidth) value) :
    profile (code dataWidth field target next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUOwnedArithmetic.run dataWidth (.copy (.literal value.val) target) state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth (.copy (.literal value.val) target) state+tail.2) := by
  have moved:=WordHashCommonBackendRAMWordTransfer.transfer_literal dataWidth .y field ⟨state.val,registers⟩
    (WordHashLookupPacket.word _ value.val) (encoded.trans (WordHashCommonWord.embed_word (data_width dataWidth) value))
  have native:=native_factor dataWidth value.val target state.val
  have oldState : (execute (WordHashCommonBackendCPUArithmeticCode.program dataWidth (.copy (.literal value.val) target)) state.val).1=
      (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth (.copy (.literal value.val) target) state valid).val := by
    exact WordHashCommonBackendCPUTargetRuntime.erasure _ _
  have oldCost : (execute (WordHashCommonBackendCPUArithmeticCode.program dataWidth (.copy (.literal value.val) target)) state.val).2=
      WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth (.copy (.literal value.val) target) state := by rfl
  have states:=congrArg Prod.fst native
  have costs:=congrArg Prod.snd native
  rw [oldState] at states
  rw [oldCost] at costs
  dsimp only at states costs
  simp only [code,profile,moved]
  rw [←states]
  apply Prod.ext
  · rfl
  · have scalar (spent rest tail : Nat) (cost : spent=1+rest) : 1+(rest+tail)=spent+tail := by omega
    exact scalar _ _ _ costs

end DynamicLexBFS.WordHashCommonBackendRAMDynamicCopy
