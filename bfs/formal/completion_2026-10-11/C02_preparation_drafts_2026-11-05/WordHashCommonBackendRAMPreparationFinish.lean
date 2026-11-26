module
public import WordHashCommonBackendRAMReservationProgram
public import WordHashCommonBackendCPUPreparationInner

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationFinish
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers State data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMFrameReturnCost (Agreement)
open WordHashCommonBackendRAMWordContinuation (bind)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUPreparationFinish.run

def accepted (dataWidth : Nat) : Program dataWidth :=
  bind (WordHashCommonBackendRAMReservationProgram.code dataWidth)
    (WordHashCommonBackendRAMFrameReturnCost.code dataWidth true) (.stop false)

def requested (dataWidth : Nat) (limit : Word dataWidth) : Program dataWidth :=
  WordHashCommonBackendRAMPreparationLoad.code dataWidth limit
    (WordHashCommonBackendRAMPreparationTest.code dataWidth .same (accepted dataWidth) (.stop false))

def code (dataWidth : Nat) (limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  WordHashCommonBackendRAMPreparationDecision.compile dataWidth WordHashCommonBackendOwnedTarget.code
    (if present then requested dataWidth limit else .stop false)
    (WordHashCommonBackendRAMFrameReturnCost.code dataWidth false)

theorem accepted_profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    Agreement dataWidth (profile (accepted dataWidth) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUPreparationFinish.accepted dataWidth state valid) ∧
    (profile (accepted dataWidth) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUPreparationFinish.acceptedCharge dataWidth state valid+80 := by
  have finish {A : Type} (chosen : Live dataWidth×Option A) (ready : Valid dataWidth chosen.1)
      (before : (State dataWidth×Bool)×Nat) (charge : Nat)
      (same : WordHashCommonBackendRAMReservationProgram.FlagAgreement dataWidth before.1 chosen)
      (bounded : before.2≤charge+5) (positive : 1≤before.2) :
      let tail:=if before.1.2 then profile (WordHashCommonBackendRAMFrameReturnCost.code dataWidth true) before.1.1
        else profile (.stop false) before.1.1
      Agreement dataWidth tail.1 (WordHashCommonBackendCPUOptionBind.run chosen
        (fun _=>WordHashCommonBackendCPUFrameReturn.run dataWidth true chosen.1 ready)) ∧
      before.2-1+tail.2≤WordHashCommonBackendCPUOptionBind.cost charge chosen
        (fun _=>WordHashCommonBackendCPUFrameReturn.charge dataWidth true chosen.1 ready)+80 := by
    as_aux_lemma =>
      dsimp only
      cases option : chosen.2 with
      | none =>
        have flag : before.1.2=false := by simpa only [option,Option.isSome_none] using same.2
        simp only [flag,Bool.false_eq_true,ite_false,profile,WordHashCommonBackendCPUOptionBind.run,
          WordHashCommonBackendCPUOptionBind.cost,option,Nat.add_zero]
        exact ⟨⟨same.1,rfl⟩,by omega⟩
      | some value =>
        have flag : before.1.2=true := by simpa only [option,Option.isSome_some] using same.2
        have packed:=WordHashCommonBackendRAMProducerProgram.pack_state dataWidth before.1.1 chosen.1.val same.1
        have after:=WordHashCommonBackendRAMFrameReturnCost.profile_refines dataWidth true chosen.1 ready before.1.1.output
        simp only [flag,ite_true,WordHashCommonBackendCPUOptionBind.run,WordHashCommonBackendCPUOptionBind.cost,option]
        rw [packed]
        exact ⟨after.1,by rw [after.2];omega⟩
  have prefix:=WordHashCommonBackendRAMReservationProgram.profile_refines dataWidth state valid registers
  have joined:=finish (WordHashCommonBackendCPUReservation.run dataWidth state valid)
    (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid)
    (profile (WordHashCommonBackendRAMReservationProgram.code dataWidth) ⟨state.val,registers⟩) _ prefix.1 prefix.2
    (WordHashCommonBackendRAMWordContinuation.positive dataWidth _ _)
  rw [accepted,WordHashCommonBackendRAMWordContinuation.bind_profile]
  simpa only [WordHashCommonBackendCPUPreparationFinish.accepted,WordHashCommonBackendCPUPreparationFinish.acceptedCharge,
    WordHashCommonBackendCPUPreparationFinish.reserved] using joined

theorem requested_profile (dataWidth : Nat) (destination supply limit : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (destinationWord : registers.frame.tag=WordHashCommonWord.embed (data_width dataWidth) destination)
    (supplyWord : registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (requested dataWidth limit) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUPreparationFinish.requested dataWidth destination supply limit state valid) ∧
    (profile (requested dataWidth limit) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUPreparationFinish.requestedCharge dataWidth destination supply limit state valid+80 := by
  let loaded:=WordHashCommonBackendCPUPreparationLoad.run dataWidth destination supply limit state valid
  let checked:=WordHashCommonBackendCPUPreparationTest.run dataWidth .same loaded
  have loadedValid:=WordHashCommonBackendCPUPreparationLoad.valid_after dataWidth destination supply limit state valid
  have ready:=WordHashCommonBackendCPUPreparationTest.valid_after dataWidth .same loaded loadedValid
  have successful:=accepted_profile dataWidth checked.1 ready registers
  rw [requested,WordHashCommonBackendRAMPreparationLoad.profile_refines dataWidth destination supply limit _ state valid registers destinationWord supplyWord]
  dsimp only
  rw [WordHashCommonBackendRAMPreparationTest.test_profile]
  cases flag : checked.2
  all_goals
    simp only [WordHashCommonBackendCPUPreparationFinish.requested,
      WordHashCommonBackendCPUPreparationFinish.requestedCharge,
      WordHashCommonBackendCPUPreparationFinish.tested,WordHashCommonBackendCPUPreparationFinish.loaded,
      show WordHashCommonBackendCPUPreparationTest.run dataWidth .same
        (WordHashCommonBackendCPUPreparationLoad.run dataWidth destination supply limit state valid)=checked from rfl,
      flag,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨⟨rfl,rfl⟩,by simp only [profile];omega⟩
  · exact ⟨successful.1,by have bound:=successful.2;omega⟩

theorem profile_refines (dataWidth : Nat) (limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (code dataWidth limit present) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUPreparationInner.later dataWidth limit (if present then some supply else none) state valid) ∧
    (profile (code dataWidth limit present) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUPreparationInner.laterCharge dataWidth limit (if present then some supply else none) state valid+84 := by
  let chosen:=WordHashCommonBackendCPUTargetChoice.run dataWidth state valid
  have ready:=WordHashCommonBackendCPUTargetChoice.valid_after dataWidth state valid
  let selected:=WordHashCommonBackendRAMPreparationDecision.reference dataWidth WordHashCommonBackendOwnedTarget.code state valid registers
  have same:=WordHashCommonBackendRAMPreparationDecision.reference_agrees dataWidth WordHashCommonBackendOwnedTarget.code state valid registers
  have capacity:=WordHashCommonBackendRAMPreparationDecision.reference_capacity dataWidth WordHashCommonBackendOwnedTarget.code state valid registers
  have packed:=WordHashCommonBackendRAMProducerProgram.pack_state dataWidth selected.1 chosen.1.val same.1
  rw [code,WordHashCommonBackendRAMPreparationDecision.profile_refines]
  dsimp only
  cases option : chosen.2 with
  | none =>
    have flag : selected.2=false := by simpa only [option] using same.2
    have after:=WordHashCommonBackendRAMFrameReturnCost.profile_refines dataWidth false chosen.1 ready selected.1.output
    simp only [flag,Bool.false_eq_true,ite_false]
    rw [packed]
    refine ⟨?_,?_⟩
    · simpa only [WordHashCommonBackendCPUPreparationInner.later,WordHashCommonBackendCPUPreparationInner.selected,
        WordHashCommonBackendCPUPreparationFinish.run,option] using after.1
    · have count:=after.2
      simp only [WordHashCommonBackendCPUPreparationInner.laterCharge,WordHashCommonBackendCPUPreparationInner.selected,
        WordHashCommonBackendCPUPreparationFinish.charge,option]
      omega
  | some destination =>
    have payload:=same.2
    simp only [option] at payload
    simp only [payload.1,ite_true]
    rw [packed]
    cases present with
    | false =>
      simp only [Bool.false_eq_true,ite_false,profile,WordHashCommonBackendCPUPreparationInner.later,
        WordHashCommonBackendCPUPreparationInner.laterCharge,WordHashCommonBackendCPUPreparationInner.selected,
        WordHashCommonBackendCPUPreparationFinish.run,WordHashCommonBackendCPUPreparationFinish.charge,option]
      exact ⟨⟨rfl,rfl⟩,by omega⟩
    | true =>
      have supplied : selected.1.output.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply :=
        capacity.trans (supplyWord rfl)
      have after:=requested_profile dataWidth destination supply limit chosen.1 ready selected.1.output payload.2 supplied
      simp only [ite_true]
      refine ⟨?_,?_⟩
      · simpa only [WordHashCommonBackendCPUPreparationInner.later,WordHashCommonBackendCPUPreparationInner.selected,
          WordHashCommonBackendCPUPreparationFinish.run,option] using after.1
      · have bound:=after.2
        simp only [WordHashCommonBackendCPUPreparationInner.laterCharge,WordHashCommonBackendCPUPreparationInner.selected,
          WordHashCommonBackendCPUPreparationFinish.charge,option]
        omega

end DynamicLexBFS.WordHashCommonBackendRAMPreparationFinish
