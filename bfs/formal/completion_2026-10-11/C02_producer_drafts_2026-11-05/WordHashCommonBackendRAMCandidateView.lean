module
public import WordHashCommonBackendRAMReadList

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMCandidateView
open WordHashResidentProducer (Made)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers State data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMProducerStages (guard)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUOwnedGuard.run
  WordHashCommonBackendCPUWordRead.charge WordHashCommonBackendCPUOwnedGuard.charge

def entries : List (WordHashInteriorUnlinkCost.Source×WordHashFrameReadProgram.Field) :=
  [(.register (.parameter .bits),.firstBits),(.register (.parameter .salt),.firstSalt),
    (.register (.argument .initialized),.newCapacity)]

def code (dataWidth : Nat) (yes no : Program dataWidth) : Program dataWidth :=
  guard dataWidth (.register (.argument .live)) (.literal 1) .equal
    (WordHashCommonBackendRAMReadList.code dataWidth entries yes)
    (WordHashCommonBackendRAMReadList.code dataWidth entries no)

def reference (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) : State dataWidth×Bool :=
  let tested:=WordHashCommonBackendCPUCandidateView.tested dataWidth state
  let values:=WordHashCommonBackendRAMReadList.reference dataWidth entries tested.1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal state valid) registers
  (⟨values.1.val,values.2⟩,tested.2)

def Agreement (dataWidth : Nat) (actual : State dataWidth×Bool) (expected : Live dataWidth×Option (Made dataWidth)) : Prop :=
  actual.1.cpu=expected.1.val ∧ match expected.2 with
  | none => actual.2=false
  | some made => actual.2=true ∧
    actual.1.output.frame.firstBits=WordHashCommonWord.embed (data_width dataWidth) made.1.bits ∧
    actual.1.output.frame.firstSalt=WordHashCommonWord.embed (data_width dataWidth) made.1.salt ∧
    actual.1.output.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) made.2

theorem reference_agrees (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) : Agreement dataWidth (reference dataWidth state valid registers)
      (WordHashCommonBackendCPUCandidateView.run dataWidth state valid) := by
  have encode (following : Live dataWidth) (flag : Bool) (output : Registers dataWidth)
      (bits salt capacity : WordHashLookupPacket.Word dataWidth) :
      Agreement dataWidth
        (⟨following.val,⟨WordHashFrameReadProgram.put
          (WordHashFrameReadProgram.put (WordHashFrameReadProgram.put output.frame .firstBits
            (WordHashCommonWord.embed (data_width dataWidth) bits)) .firstSalt
            (WordHashCommonWord.embed (data_width dataWidth) salt)) .newCapacity
            (WordHashCommonWord.embed (data_width dataWidth) capacity),
          WordHashCommonBackendRAMOutputMachine.valueAddress dataWidth,WordHashCommonBackendRAMOutputMachine.dataMask dataWidth⟩⟩,flag)
        (following,if flag then some (⟨bits,salt⟩,capacity) else none) := by
    cases flag
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa only [reference,WordHashCommonBackendRAMReadList.reference,entries,
    WordHashCommonBackendCPUReadFields.run,WordHashCommonBackendRAMReadList.put,
    WordHashCommonBackendCPUCandidateView.run,WordHashCommonBackendCPUCandidateView.capacity,
    WordHashCommonBackendCPUCandidateView.salt,WordHashCommonBackendCPUCandidateView.bits] using
    encode (WordHashCommonBackendCPUCandidateView.capacity dataWidth state valid).1
      (WordHashCommonBackendCPUCandidateView.tested dataWidth state).2 registers
      (WordHashCommonBackendCPUCandidateView.bits dataWidth state valid).2
      (WordHashCommonBackendCPUCandidateView.salt dataWidth state valid).2
      (WordHashCommonBackendCPUCandidateView.capacity dataWidth state valid).2

theorem profile_refines (dataWidth : Nat) (yes no : Program dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (code dataWidth yes no) ⟨state.val,registers⟩=
      let expected:=reference dataWidth state valid registers
      let tail:=if expected.2 then profile yes expected.1 else profile no expected.1
      (tail.1,WordHashCommonBackendCPUCandidateView.charge dataWidth state valid+12+tail.2) := by
  have cost (current : Live dataWidth) (ready : Valid dataWidth current) (output : Registers dataWidth) :
      WordHashCommonBackendCPUOwnedGuard.charge dataWidth (.register (.argument .live)) (.literal 1) .equal current+
        WordHashCommonBackendRAMReadList.charge dataWidth entries
          (WordHashCommonBackendCPUCandidateView.tested dataWidth current).1
          (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal current ready) output=
        WordHashCommonBackendCPUCandidateView.charge dataWidth current ready := by
    simp only [WordHashCommonBackendCPUCandidateView.charge,WordHashCommonBackendRAMReadList.charge,
      entries,WordHashCommonBackendCPUReadFields.charge,WordHashCommonBackendCPUCandidateView.bits,
      WordHashCommonBackendCPUCandidateView.salt,WordHashCommonBackendCPUCandidateView.tested,
      Nat.add_zero,Nat.add_assoc]
  rw [code,WordHashCommonBackendRAMProducerStages.guard_profile]
  cases flag : (WordHashCommonBackendCPUCandidateView.tested dataWidth state).2
  all_goals
    simp only [WordHashCommonBackendCPUCandidateView.tested] at flag
    simp only [reference,WordHashCommonBackendCPUCandidateView.tested,flag,
      Bool.false_eq_true,ite_false,ite_true]
    rw [WordHashCommonBackendRAMReadList.profile_refines dataWidth entries _ _
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal state valid)]
    apply Prod.ext
    · rfl
    · have count : entries.length=3 := by rfl
      dsimp only
      rw [count]
      have scalar (guarded read tail expected : Nat) (same : guarded+read=expected) :
          guarded+(read+4*3+tail)=expected+12+tail := by omega
      exact scalar _ _ _ _ (cost state valid registers)

theorem move_agreement (dataWidth : Nat) (actual : State dataWidth×Bool)
    (expected : Live dataWidth×Option (Made dataWidth)) (after : WordHashCommonBackendCPUTarget.Program dataWidth)
    (following : Live dataWidth) (same : Agreement dataWidth actual expected)
    (moved : WordHashCommonBackendCPUTargetRuntime.run after expected.1.val=following.val) :
    Agreement dataWidth ({actual.1 with cpu:=WordHashCommonBackendCPUTargetRuntime.run after actual.1.cpu},actual.2)
      (following,expected.2) := by
  exact ⟨(congrArg (WordHashCommonBackendCPUTargetRuntime.run after) same.1).trans moved,same.2⟩

end DynamicLexBFS.WordHashCommonBackendRAMCandidateView
