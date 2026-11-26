module
public import WordHashCommonBackendRAMCandidateCompute
public import WordHashCommonBackendRAMCandidateView

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMCandidateProgram
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile run)
open WordHashCommonBackendRAMOutputMachine (Registers State data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMCandidateView (Agreement)
open WordHashCommonBackendRAMSelectorProgram (stack)
open WordHashCommonBackendOwnedCandidate (save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUCandidateCompute.run
  WordHashCommonBackendCPUOwnedGuard.run

def code (dataWidth : Nat) (base raw : Word dataWidth) : Program dataWidth :=
  .cpu (stack dataWidth base WordHashInteriorCandidate.saveCode save_supported)
    (WordHashCommonBackendRAMCandidateCompute.code dataWidth raw
      (WordHashCommonBackendRAMCandidateView.code dataWidth
        (.cpu (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported) (.stop true))
        (.cpu (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported) (.stop false))))

-- Proof reference only: actual execution keeps the selector payload in words.
def reference (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) : State dataWidth×Bool :=
  let computed:=WordHashCommonBackendCPUCandidateResult.computed dataWidth bits raw
    (WordHashCommonBackendCPUCandidate.saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid)
  let viewed:=WordHashCommonBackendRAMCandidateView.reference dataWidth computed
    (WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw
      (WordHashCommonBackendCPUCandidate.saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base WordHashInteriorCandidate.saveCode save_supported state valid)) registers
  ({viewed.1 with cpu:=(WordHashCommonBackendCPUTargetRuntime.run
    (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported) viewed.1.cpu)},viewed.2)

theorem finish_profile (dataWidth : Nat) (after : WordHashCommonBackendCPUTarget.Program dataWidth)
    (before : State dataWidth×Bool) :
    (if before.2 then profile (.cpu after (.stop true)) before.1 else profile (.cpu after (.stop false)) before.1)=
      (({before.1 with cpu:=WordHashCommonBackendCPUTargetRuntime.run after before.1.cpu},before.2),
        (WordHashCommonBackendCPUTarget.execute after before.1.cpu).2+1) := by
  cases before.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true,profile,
    WordHashCommonBackendCPUTargetRuntime.erasure]

theorem reference_agrees (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (reference dataWidth base bits raw state valid registers)
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw state valid) := by
  let saved:=WordHashCommonBackendCPUCandidate.saved dataWidth base state
  have savedValid:=WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base
    WordHashInteriorCandidate.saveCode save_supported state valid
  let computed:=WordHashCommonBackendCPUCandidateCompute.run dataWidth bits raw saved savedValid
  have computedValid:=WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw saved savedValid
  exact WordHashCommonBackendRAMCandidateView.move_agreement dataWidth
    (WordHashCommonBackendRAMCandidateView.reference dataWidth computed computedValid registers)
    (WordHashCommonBackendCPUCandidateView.run dataWidth computed computedValid)
    (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported)
    (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorCandidate.restoreCode restore_supported
      (WordHashCommonBackendCPUCandidateView.run dataWidth computed computedValid).1)
    (WordHashCommonBackendRAMCandidateView.reference_agrees dataWidth computed computedValid registers) (by rfl)

theorem profile_refines (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits) :
    profile (code dataWidth base raw) ⟨state.val,registers⟩=
      (reference dataWidth base bits raw state valid registers,
        WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw state valid+13) := by
  let saved:=WordHashCommonBackendCPUCandidate.saved dataWidth base state
  let savedValid:=WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base
    WordHashInteriorCandidate.saveCode save_supported state valid
  let computed:=WordHashCommonBackendCPUCandidateResult.computed dataWidth bits raw saved savedValid
  have computedValid:=WordHashCommonBackendCPUCandidateCompute.valid_after dataWidth bits raw saved savedValid
  let viewed:=WordHashCommonBackendRAMCandidateView.reference dataWidth computed computedValid registers
  have viewedAgreement:=WordHashCommonBackendRAMCandidateView.reference_agrees dataWidth computed computedValid registers
  have transport (instructions : List WordHashInteriorUnlinkCost.Instruction)
      (supported : WordHashPhysicalStack.codeOnly instructions)
      (actual : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (expected : Live dataWidth×Option (WordHashResidentProducer.Made dataWidth)) (same : actual=expected.1.val) :
      (WordHashCommonBackendCPUTarget.execute (stack dataWidth base instructions supported) actual).2=
        WordHashCommonBackendCPUOptionStack.charge dataWidth base instructions supported expected := by
    as_aux_lemma => rw [same];rfl
  have restored:=transport WordHashInteriorCandidate.restoreCode restore_supported viewed.1.cpu
    (WordHashCommonBackendCPUCandidateView.run dataWidth computed computedValid) viewedAgreement.1
  have computeProfile (current : Live dataWidth) (ready : Valid dataWidth current)
      (output : Registers dataWidth)
      (encoding : output.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits)
      (next : Program dataWidth) :
      profile (WordHashCommonBackendRAMCandidateCompute.code dataWidth raw next) ⟨current.val,output⟩=
        let tail:=profile next ⟨(WordHashCommonBackendCPUCandidateResult.computed dataWidth bits raw current ready).val,output⟩
        (tail.1,WordHashCommonBackendCPUCandidateCompute.charge dataWidth bits raw current ready+tail.2) := by
    as_aux_lemma =>
      exact WordHashCommonBackendRAMCandidateCompute.profile_refines dataWidth bits raw next current ready output encoding
  have chain (before after : WordHashCommonBackendCPUTarget.Program dataWidth)
      (calculate : Program dataWidth→Program dataWidth) (observe : Program dataWidth→Program dataWidth→Program dataWidth)
      (initial : State dataWidth)
      (first second : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (seen : State dataWidth×Bool) (a b c e : Nat)
      (start : WordHashCommonBackendCPUTarget.execute before initial.cpu=(first,a))
      (calculated : ∀ next,profile (calculate next) ⟨first,initial.output⟩=
        let tail:=profile next ⟨second,initial.output⟩; (tail.1,b+tail.2))
      (observed : ∀ yes no,profile (observe yes no) ⟨second,initial.output⟩=
        let tail:=if seen.2 then profile yes seen.1 else profile no seen.1; (tail.1,c+12+tail.2))
      (ended : (WordHashCommonBackendCPUTarget.execute after seen.1.cpu).2=e) :
      profile (.cpu before (calculate (observe (.cpu after (.stop true)) (.cpu after (.stop false))))) initial=
        (({seen.1 with cpu:=WordHashCommonBackendCPUTargetRuntime.run after seen.1.cpu},seen.2),a+(b+c)+e+13) := by
    as_aux_lemma =>
      rw [profile,start]
      dsimp only
      rw [calculated]
      dsimp only
      rw [observed]
      dsimp only
      rw [finish_profile]
      dsimp only
      rw [ended]
      apply Prod.ext
      · rfl
      · omega
  have saveMeasure : WordHashCommonBackendCPUTarget.execute
      (stack dataWidth base WordHashInteriorCandidate.saveCode save_supported) state.val=
      (saved.val,(WordHashCommonBackendCPUResume.listProfile dataWidth base WordHashInteriorCandidate.saveCode save_supported state).2) := by
    as_aux_lemma =>
      apply Prod.ext
      · exact WordHashCommonBackendCPUTargetRuntime.erasure _ _
      · rfl
  have result:=chain (stack dataWidth base WordHashInteriorCandidate.saveCode save_supported)
    (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported)
    (WordHashCommonBackendRAMCandidateCompute.code dataWidth raw) (WordHashCommonBackendRAMCandidateView.code dataWidth)
    ⟨state.val,registers⟩ saved.val computed.val viewed _ _ _ _ saveMeasure
    (computeProfile saved savedValid registers encoded)
    (fun yes no=>WordHashCommonBackendRAMCandidateView.profile_refines dataWidth yes no computed computedValid registers) restored
  have sameReference : ({viewed.1 with cpu:=(WordHashCommonBackendCPUTargetRuntime.run
      (stack dataWidth base WordHashInteriorCandidate.restoreCode restore_supported) viewed.1.cpu)},viewed.2)=
      reference dataWidth base bits raw state valid registers := by
    dsimp only [reference]
  have sameCost : (WordHashCommonBackendCPUResume.listProfile dataWidth base WordHashInteriorCandidate.saveCode save_supported state).2+
      (WordHashCommonBackendCPUCandidateCompute.charge dataWidth bits raw saved savedValid+
        WordHashCommonBackendCPUCandidateView.charge dataWidth computed computedValid)+
      WordHashCommonBackendCPUOptionStack.charge dataWidth base WordHashInteriorCandidate.restoreCode restore_supported
        (WordHashCommonBackendCPUCandidateView.run dataWidth computed computedValid)=
      WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw state valid := by
    as_aux_lemma =>
      unfold WordHashCommonBackendCPUCandidate.charge WordHashCommonBackendCPUCandidateResult.charge
      rfl
  rw [sameReference,sameCost] at result
  exact result

theorem run_refines (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (encoded : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits) :
    Agreement dataWidth (run (code dataWidth base raw) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw state valid) := by
  have measured:=congrArg Prod.fst (profile_refines dataWidth base bits raw state valid registers encoded)
  rw [WordHashCommonBackendRAMWordTransfer.erasure] at measured
  rw [measured]
  exact reference_agrees dataWidth base bits raw state valid registers

theorem correct_cost (dataWidth : Nat) (base bits raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) (hword : 7<2^dataWidth)
    (encoded : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) bits) :
    Agreement dataWidth (run (code dataWidth base raw) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUCandidate.run dataWidth base bits raw state valid) ∧
    (profile (code dataWidth base raw) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUCandidate.bound+13 := by
  have savedValid:=valid
  unfold Valid at valid
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPUCandidate.correct_cost dataWidth base bits raw state savedValid
    view input physical bank control cache owned hword
  refine ⟨run_refines dataWidth base bits raw state savedValid registers encoded,?_⟩
  rw [profile_refines dataWidth base bits raw state savedValid registers encoded]
  exact Nat.add_le_add_right old.2.2 13

end DynamicLexBFS.WordHashCommonBackendRAMCandidateProgram
