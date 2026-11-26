module
public import WordHashCommonBackendRAMDynamicCopy
public import WordHashCommonBackendRAMSelectorProgram
public import WordHashCommonBackendCPUProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMProducerStages
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile run lift)
open WordHashCommonBackendRAMOutputMachine (Registers State)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashInteriorUnlinkCost (Source)
open WordHashFrameReadProgram (Field)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUWordRead.run

def arithmetic (dataWidth : Nat) : List Op→Program dataWidth→Program dataWidth
  | [],next => next
  | op::rest,next => .cpu (WordHashCommonBackendCPUArithmeticCode.program dataWidth op) (arithmetic dataWidth rest next)

def read (dataWidth : Nat) (source : Source) (field : Field) (next : Program dataWidth) : Program dataWidth :=
  lift (WordHashCommonBackendRAMWordCapture.code dataWidth source field (.stop true)) next next

def guard (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (yes no : Program dataWidth) : Program dataWidth :=
  lift (.cpu (WordHashCommonBackendRAMDecisionStages.guardCode dataWidth left right)
    (.branch comparison .y .z (.stop true) (.stop false))) yes no

theorem arithmetic_one (dataWidth : Nat) (op : Op) (next : Program dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (.cpu (WordHashCommonBackendCPUArithmeticCode.program dataWidth op) next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op state+tail.2) := by
  apply WordHashCommonBackendRAMWordTransfer.cpu_profile
  apply Prod.ext
  · unfold WordHashCommonBackendCPUOwnedArithmetic.run
    exact WordHashCommonBackendCPUTargetRuntime.erasure _ _
  · rfl

theorem arithmetic_profile (dataWidth : Nat) (ops : List Op) (next : Program dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (arithmetic dataWidth ops next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUArithmeticList.run dataWidth ops state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUArithmeticList.charge dataWidth ops state valid+tail.2) := by
  induction ops generalizing state with
  | nil => simp only [arithmetic,WordHashCommonBackendCPUArithmeticList.run,
      WordHashCommonBackendCPUArithmeticList.charge,Nat.zero_add]
  | cons op rest ih =>
    rw [arithmetic,arithmetic_one dataWidth op _ state valid registers,
      ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
        (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)]
    simp only [WordHashCommonBackendCPUArithmeticList.run,WordHashCommonBackendCPUArithmeticList.charge]
    apply Prod.ext
    · rfl
    · omega

theorem read_profile (dataWidth : Nat) (source : Source) (field : Field) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (read dataWidth source field next) ⟨state.val,registers⟩=
      let tail:=profile next (WordHashCommonBackendRAMWordCapture.reference dataWidth source field state valid registers)
      (tail.1,WordHashCommonBackendCPUWordRead.charge dataWidth source state+4+tail.2) := by
  rw [read,WordHashCommonBackendRAMWordTransfer.lift_profile,
    WordHashCommonBackendRAMWordCapture.step_profile dataWidth source field _ state valid registers]
  simp only [WordHashCommonBackendRAMOutputProgram.profile,ite_true]
  apply Prod.ext
  · rfl
  · omega

theorem guard_profile (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (yes no : Program dataWidth) (state : Live dataWidth) (registers : Registers dataWidth) :
    profile (guard dataWidth left right comparison yes no) ⟨state.val,registers⟩=
      let tested:=WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state
      let tail:=if tested.2 then profile yes ⟨tested.1.val,registers⟩ else profile no ⟨tested.1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUOwnedGuard.charge dataWidth left right comparison state+tail.2) := by
  rw [guard,WordHashCommonBackendRAMWordTransfer.lift_profile,
    WordHashCommonBackendRAMDecisionStages.guard_profile]
  cases flag : (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).2 <;>
    simp only [WordHashCommonBackendRAMDecisionStages.chooseProfile,flag,Bool.false_eq_true,ite_false,ite_true,
      WordHashCommonBackendRAMOutputProgram.profile]
  all_goals
    apply Prod.ext
    · rfl
    · omega

theorem cpu_preserves_frame (dataWidth : Nat) (code : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State dataWidth) :
    ({state with cpu:=WordHashCommonBackendCPUTargetRuntime.run code state.cpu} : State dataWidth).output=state.output := by
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMProducerStages
