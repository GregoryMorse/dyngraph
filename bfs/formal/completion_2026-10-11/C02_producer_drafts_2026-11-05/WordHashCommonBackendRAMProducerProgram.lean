module
public import WordHashCommonBackendRAMCandidateProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMProducerProgram
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile run lift)
open WordHashCommonBackendRAMOutputMachine (Registers State)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMCandidateView (Agreement)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendRAMSelectorProgram.code WordHashCommonBackendRAMCandidateProgram.code
  WordHashCommonBackendCPUSelector.run WordHashCommonBackendCPUCandidate.run

def code (dataWidth : Nat) (base raw : Word dataWidth) : Program dataWidth :=
  lift (WordHashCommonBackendRAMSelectorProgram.code dataWidth base)
    (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw) (.stop false)

theorem pack_state (dataWidth : Nat) (state : State dataWidth)
    (cpu : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
    (same : state.cpu=cpu) : state=⟨cpu,state.output⟩ := by
  cases state
  cases same
  rfl

theorem profile_refines (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (profile (code dataWidth base raw) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUProducer.run dataWidth base raw state valid) ∧
    (profile (code dataWidth base raw) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUProducer.charge dataWidth base raw state valid+17 := by
  have observe (instructions : WordHashCommonBackendRAMOutputProgram.Code dataWidth)
      (initial : State dataWidth) (expected : Live dataWidth×Option (Word dataWidth))
      (correct : WordHashCommonBackendRAMDecisionProgram.Agreement dataWidth
        (WordHashCommonBackendRAMOutputProgram.run instructions initial) expected) :
      WordHashCommonBackendRAMDecisionProgram.Agreement dataWidth
        (WordHashCommonBackendRAMOutputProgram.profile instructions initial).1 expected := by
    as_aux_lemma =>
      rw [WordHashCommonBackendRAMOutputProgram.erasure]
      exact correct
  have liftAgreement (instructions : WordHashCommonBackendRAMOutputProgram.Code dataWidth)
      (candidate : Program dataWidth) (initial : State dataWidth)
      (expected : Live dataWidth×Option (WordHashResidentProducer.Made dataWidth)) (budget : Nat)
      (correct : let before:=WordHashCommonBackendRAMOutputProgram.profile instructions initial
        let tail:=if before.1.2 then profile candidate before.1.1 else profile (.stop false) before.1.1
        Agreement dataWidth tail.1 expected ∧ before.2-1+tail.2≤budget) :
      Agreement dataWidth (profile (lift instructions candidate (.stop false)) initial).1 expected ∧
        (profile (lift instructions candidate (.stop false)) initial).2≤budget := by
    as_aux_lemma =>
      rw [WordHashCommonBackendRAMWordTransfer.lift_profile]
      exact correct
  have join (before : (State dataWidth×Bool)×Nat) (chosen : Live dataWidth×Option (Word dataWidth))
      (ready : Valid dataWidth chosen.1) (selectionCharge : Nat)
      (same : WordHashCommonBackendRAMDecisionProgram.Agreement dataWidth before.1 chosen)
      (bounded : before.2≤selectionCharge+5) (positive : 1≤before.2) :
      let tail:=if before.1.2 then
        profile (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw) before.1.1
        else profile (.stop false) before.1.1
      Agreement dataWidth tail.1
        (WordHashCommonBackendCPUOptionBind.run chosen
          (fun bits=>WordHashCommonBackendCPUCandidate.run dataWidth base bits raw chosen.1 ready)) ∧
      before.2-1+tail.2≤WordHashCommonBackendCPUOptionBind.cost selectionCharge chosen
        (fun bits=>WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw chosen.1 ready)+17 := by
    as_aux_lemma =>
      dsimp only
      cases option : chosen.2 with
      | none =>
        have flag : before.1.2=false := by simpa only [option] using same.2
        simp only [flag,Bool.false_eq_true,ite_false,profile,
          WordHashCommonBackendCPUOptionBind.run,WordHashCommonBackendCPUOptionBind.cost,option,Nat.add_zero]
        exact ⟨⟨same.1,rfl⟩,by omega⟩
      | some bits =>
        have payload:=same.2
        simp only [option] at payload
        have measured:=WordHashCommonBackendRAMCandidateProgram.profile_refines dataWidth base bits raw
          chosen.1 ready before.1.1.output payload.2
        have adapted : profile (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw) before.1.1=
            (WordHashCommonBackendRAMCandidateProgram.reference dataWidth base bits raw chosen.1 ready before.1.1.output,
              WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw chosen.1 ready+13) := by
          calc
            _=profile (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw) ⟨chosen.1.val,before.1.1.output⟩ :=
              congrArg (profile (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw))
                (pack_state dataWidth before.1.1 chosen.1.val same.1)
            _=_ := measured
        simp only [payload.1,ite_true,adapted,WordHashCommonBackendCPUOptionBind.run,
          WordHashCommonBackendCPUOptionBind.cost,option]
        exact ⟨WordHashCommonBackendRAMCandidateProgram.reference_agrees dataWidth base bits raw
          chosen.1 ready before.1.1.output,by omega⟩
  have selected:=observe (WordHashCommonBackendRAMSelectorProgram.code dataWidth base) ⟨state.val,registers⟩
    (WordHashCommonBackendCPUSelector.run dataWidth base state valid)
    (WordHashCommonBackendRAMSelectorProgram.run_refines dataWidth base state valid registers)
  have result:=join (WordHashCommonBackendRAMOutputProgram.profile
    (WordHashCommonBackendRAMSelectorProgram.code dataWidth base) ⟨state.val,registers⟩)
    (WordHashCommonBackendCPUSelector.run dataWidth base state valid)
    (WordHashCommonBackendCPUSelector.valid_after dataWidth base state valid) _ selected
    (WordHashCommonBackendRAMSelectorProgram.cost_bound dataWidth base state valid registers)
    (WordHashCommonBackendRAMOutputProgram.positive dataWidth
      (WordHashCommonBackendRAMSelectorProgram.code dataWidth base) ⟨state.val,registers⟩)
  have runFunction : WordHashCommonBackendCPUProducer.run dataWidth base raw=
      fun current ready=>WordHashCommonBackendCPUOptionBind.run
        (WordHashCommonBackendCPUSelector.run dataWidth base current ready)
        (fun bits=>WordHashCommonBackendCPUCandidate.run dataWidth base bits raw
          (WordHashCommonBackendCPUSelector.run dataWidth base current ready).1
          (WordHashCommonBackendCPUSelector.valid_after dataWidth base current ready)) := by
    as_aux_lemma => rfl
  have costFunction : WordHashCommonBackendCPUProducer.charge dataWidth base raw=
      fun current ready=>WordHashCommonBackendCPUOptionBind.cost
        (WordHashCommonBackendCPUSelector.charge dataWidth base current ready)
        (WordHashCommonBackendCPUSelector.run dataWidth base current ready)
        (fun bits=>WordHashCommonBackendCPUCandidate.charge dataWidth base bits raw
          (WordHashCommonBackendCPUSelector.run dataWidth base current ready).1
          (WordHashCommonBackendCPUSelector.valid_after dataWidth base current ready)) := by
    as_aux_lemma => rfl
  have sameRun:=congrFun (congrFun runFunction state) valid
  have sameCost:=congrFun (congrFun costFunction state) valid
  rw [←sameRun,←sameCost] at result
  exact liftAgreement (WordHashCommonBackendRAMSelectorProgram.code dataWidth base)
    (WordHashCommonBackendRAMCandidateProgram.code dataWidth base raw) ⟨state.val,registers⟩
    (WordHashCommonBackendCPUProducer.run dataWidth base raw state valid)
    (WordHashCommonBackendCPUProducer.charge dataWidth base raw state valid+17) result

theorem run_refines (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (run (code dataWidth base raw) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUProducer.run dataWidth base raw state valid) := by
  have result:=(profile_refines dataWidth base raw state valid registers).1
  rw [WordHashCommonBackendRAMWordTransfer.erasure] at result
  exact result

theorem correct_cost (dataWidth : Nat) (base raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) (hword : 7<2^dataWidth) :
    Agreement dataWidth (run (code dataWidth base raw) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUProducer.run dataWidth base raw state valid) ∧
    (profile (code dataWidth base raw) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUProducer.bound+17 := by
  have savedValid:=valid
  unfold Valid at valid
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPUProducer.correct_cost dataWidth base raw state savedValid
    view input physical bank control cache owned hword
  exact ⟨run_refines dataWidth base raw state savedValid registers,
    Nat.le_trans (profile_refines dataWidth base raw state savedValid registers).2 (Nat.add_le_add_right old.2.2 17)⟩

end DynamicLexBFS.WordHashCommonBackendRAMProducerProgram
