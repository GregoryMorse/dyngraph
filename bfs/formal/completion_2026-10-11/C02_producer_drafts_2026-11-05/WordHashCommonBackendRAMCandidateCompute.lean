module
public import WordHashCommonBackendRAMProducerStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMCandidateCompute
open WordHashLookupPacket (Word word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMProducerStages (arithmetic guard)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUCandidateCode.run
  WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUCandidateGuard.run
  WordHashCommonBackendCPUOwnedGuard.charge WordHashCommonBackendCPUWordRead.charge

def input (dataWidth : Nat) (raw : Word dataWidth) (next : Program dataWidth) : Program dataWidth :=
  WordHashCommonBackendRAMDynamicCopy.code dataWidth .tag (.argument .start)
    (arithmetic dataWidth [.copy (.literal raw.val) (.argument .capacity),.copy (.literal 0) (.argument .live)] next)

def body (dataWidth : Nat) (next : Program dataWidth) : Program dataWidth :=
  arithmetic dataWidth (WordHashInteriorCandidate.bodyCode.map
    (WordHashCommonBackendOwnedCandidateCode.instruction (word dataWidth 0) (word dataWidth 0))) next

def tested (dataWidth : Nat) (yes no : Program dataWidth) : Program dataWidth :=
  guard dataWidth (.literal 1) (.register (.argument .start)) .less
    (guard dataWidth (.register (.argument .start)) (.literal dataWidth) .less yes no)
    (guard dataWidth (.register (.argument .start)) (.literal dataWidth) .less no no)

def code (dataWidth : Nat) (raw : Word dataWidth) (next : Program dataWidth) : Program dataWidth :=
  input dataWidth raw (tested dataWidth (body dataWidth next) next)

theorem input_profile (dataWidth : Nat) (bits raw : Word dataWidth) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits) :
    profile (input dataWidth raw next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUCandidateCompute.prepared dataWidth bits raw state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw WordHashInteriorCandidate.inputCode state valid+tail.2) := by
  rw [input,WordHashCommonBackendRAMDynamicCopy.step_profile dataWidth bits .tag _ _ state valid registers encoded,
    WordHashCommonBackendRAMProducerStages.arithmetic_profile]
  simp only [WordHashCommonBackendCPUCandidateCompute.prepared,WordHashCommonBackendCPUCandidateCode.run,
    WordHashCommonBackendCPUCandidateCode.charge,WordHashInteriorCandidate.inputCode,List.map,
    WordHashCommonBackendOwnedCandidateCode.instruction,WordHashCommonBackendCPUArithmeticList.run,
    WordHashCommonBackendCPUArithmeticList.charge]
  apply Prod.ext
  · rfl
  · omega

theorem body_profile (dataWidth : Nat) (bits raw : Word dataWidth) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (body dataWidth next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUCandidateCode.run dataWidth bits raw WordHashInteriorCandidate.bodyCode state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw WordHashInteriorCandidate.bodyCode state valid+tail.2) := by
  have same : WordHashInteriorCandidate.bodyCode.map (WordHashCommonBackendOwnedCandidateCode.instruction bits raw)=
      WordHashInteriorCandidate.bodyCode.map (WordHashCommonBackendOwnedCandidateCode.instruction (word dataWidth 0) (word dataWidth 0)) := by rfl
  simpa only [body,WordHashCommonBackendCPUCandidateCode.run,WordHashCommonBackendCPUCandidateCode.charge,same] using
    WordHashCommonBackendRAMProducerStages.arithmetic_profile dataWidth _ next state valid registers

theorem test_profile (dataWidth : Nat) (yes no : Program dataWidth) (state : Live dataWidth) (registers : Registers dataWidth) :
    profile (tested dataWidth yes no) ⟨state.val,registers⟩=
      let checked:=WordHashCommonBackendCPUCandidateGuard.run dataWidth state
      let tail:=if checked.2 then profile yes ⟨checked.1.val,registers⟩ else profile no ⟨checked.1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUCandidateGuard.charge dataWidth state+tail.2) := by
  have both {A : Type} (low high : Bool) (yes no : A×Nat) (first second : Nat) :
      (let tail:=if low then
          (let chosen:=if high then yes else no; (chosen.1,second+chosen.2))
        else (let chosen:=if high then no else no; (chosen.1,second+chosen.2))
       (tail.1,first+tail.2))=
      let chosen:=if low && high then yes else no
      (chosen.1,first+second+chosen.2) := by
    cases low <;> cases high <;> simp [Nat.add_assoc]
  rw [tested,WordHashCommonBackendRAMProducerStages.guard_profile]
  dsimp only
  have lowFunction : WordHashCommonBackendCPUOwnedGuard.run dataWidth (.literal 1) (.register (.argument .start)) .less=
      WordHashCommonBackendCPUCandidateGuard.low dataWidth := by rfl
  rw [lowFunction,
    WordHashCommonBackendRAMProducerStages.guard_profile dataWidth (.register (.argument .start)) (.literal dataWidth) .less
      yes no (WordHashCommonBackendCPUCandidateGuard.low dataWidth state).1 registers,
    WordHashCommonBackendRAMProducerStages.guard_profile dataWidth (.register (.argument .start)) (.literal dataWidth) .less
      no no (WordHashCommonBackendCPUCandidateGuard.low dataWidth state).1 registers]
  unfold WordHashCommonBackendCPUCandidateGuard.run WordHashCommonBackendCPUCandidateGuard.charge
  exact both (WordHashCommonBackendCPUCandidateGuard.low dataWidth state).2
    (WordHashCommonBackendCPUCandidateGuard.high dataWidth state).2
    (profile yes ⟨(WordHashCommonBackendCPUCandidateGuard.high dataWidth state).1.val,registers⟩)
    (profile no ⟨(WordHashCommonBackendCPUCandidateGuard.high dataWidth state).1.val,registers⟩) _ _

theorem profile_refines (dataWidth : Nat) (bits raw : Word dataWidth) (next : Program dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits) :
    profile (code dataWidth raw next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUCandidateCompute.run dataWidth bits raw state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUCandidateCompute.charge dataWidth bits raw state valid+tail.2) := by
  have choose {S A : Type} (flag : Bool) (before after : S) (next : S→A×Nat)
      (body : A×Nat) (spent : Nat)
      (same : body=((next after).1,spent+(next after).2)) :
      (if flag then body else next before)=
        let following:=if flag then after else before
        ((next following).1,(if flag then spent else 0)+(next following).2) := by
    as_aux_lemma => cases flag <;> simp_all
  have prepend {A : Type} (spent : Nat) (before after : A×Nat) (same : before=after) :
      (before.1,spent+before.2)=(after.1,spent+after.2) := by
    rw [same]
  let prepared:=WordHashCommonBackendCPUCandidateCompute.prepared dataWidth bits raw state valid
  let checked:=WordHashCommonBackendCPUCandidateCompute.checked dataWidth bits raw state valid
  have ready:=WordHashCommonBackendCPUCandidateCompute.checked_valid dataWidth bits raw state valid
  have bodyStep:=body_profile dataWidth bits raw next checked.1 ready registers
  have selected:=choose checked.2 checked.1
    (WordHashCommonBackendCPUCandidateCode.run dataWidth bits raw WordHashInteriorCandidate.bodyCode checked.1 ready)
    (fun current : Live dataWidth=>profile next ⟨current.val,registers⟩) _ _ bodyStep
  have testedStep:=test_profile dataWidth (body dataWidth next) next prepared registers
  have sameChecked : WordHashCommonBackendCPUCandidateGuard.run dataWidth prepared=checked := by rfl
  rw [sameChecked] at testedStep
  dsimp only at testedStep
  rw [selected] at testedStep
  have initial:=input_profile dataWidth bits raw (tested dataWidth (body dataWidth next) next) state valid registers encoded
  have composed:=initial.trans (prepend _ _ _ testedStep)
  have runEq : (if checked.2 then WordHashCommonBackendCPUCandidateCode.run dataWidth bits raw
      WordHashInteriorCandidate.bodyCode checked.1 ready else checked.1)=
      WordHashCommonBackendCPUCandidateCompute.run dataWidth bits raw state valid := by
    unfold WordHashCommonBackendCPUCandidateCompute.run
    rfl
  have totalEq : WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw WordHashInteriorCandidate.inputCode state valid+
      WordHashCommonBackendCPUCandidateGuard.charge dataWidth prepared+
      (if checked.2 then WordHashCommonBackendCPUCandidateCode.charge dataWidth bits raw
        WordHashInteriorCandidate.bodyCode checked.1 ready else 0)=
      WordHashCommonBackendCPUCandidateCompute.charge dataWidth bits raw state valid := by
    unfold WordHashCommonBackendCPUCandidateCompute.charge
    rfl
  simpa only [code,←Nat.add_assoc,runEq,totalEq] using composed

end DynamicLexBFS.WordHashCommonBackendRAMCandidateCompute
