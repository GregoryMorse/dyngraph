module
public import WordHashCommonBackendRAMDiscardReads

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMReservationProgram
open WordHashLookupPacket (Word word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (State Registers)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUReservation.run

def FlagAgreement {A : Type} (dataWidth : Nat) (actual : State dataWidth×Bool)
    (expected : Live dataWidth×Option A) : Prop :=
  actual.1.cpu=expected.1.val ∧ actual.2=expected.2.isSome

def read (dataWidth : Nat) : Program dataWidth :=
  WordHashCommonBackendRAMDiscardReads.code dataWidth WordHashCommonBackendCPUReservationView.source
    WordHashCommonBackendCPUReservationView.fields (.stop true)

def code (dataWidth : Nat) : Program dataWidth :=
  WordHashCommonBackendRAMPreparationDecision.compile dataWidth WordHashCommonBackendOwnedReservationCode.code
    (read dataWidth) (.stop false)

theorem read_profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    profile (read dataWidth) ⟨state.val,registers⟩=
      ((⟨(WordHashCommonBackendCPUReservationView.run dataWidth state valid).1.val,registers⟩,true),
        WordHashCommonBackendCPUReservationView.charge dataWidth state valid+1) := by
  simpa only [read,WordHashCommonBackendCPUReservationView.run,WordHashCommonBackendCPUReservationView.charge,
    profile] using WordHashCommonBackendRAMDiscardReads.profile_refines dataWidth
      WordHashCommonBackendCPUReservationView.source WordHashCommonBackendCPUReservationView.put
      WordHashCommonBackendCPUReservationView.fields (WordHashCommonBackendCPUReservationView.initial dataWidth)
      (.stop true) state valid registers

theorem profile_refines (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    FlagAgreement dataWidth (profile (code dataWidth) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUReservation.run dataWidth state valid) ∧
    (profile (code dataWidth) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUReservation.charge dataWidth state valid+5 := by
  have finish (chosen : Live dataWidth×Option (Word dataWidth)) (ready : Valid dataWidth chosen.1)
      (selected : State dataWidth×Bool)
      (same : WordHashCommonBackendRAMDecisionProgram.Agreement dataWidth selected chosen) :
      let tail:=if selected.2 then profile (read dataWidth) selected.1 else profile (.stop false) selected.1
      FlagAgreement dataWidth tail.1 (WordHashCommonBackendCPUOptionBind.run chosen
        (fun _=>((WordHashCommonBackendCPUReservationView.run dataWidth chosen.1 ready).1,
          some (WordHashCommonBackendCPUReservationView.run dataWidth chosen.1 ready).2))) ∧
      (if selected.2 then 4 else 0)+tail.2≤WordHashCommonBackendCPUOptionBind.cost 0 chosen
        (fun _=>WordHashCommonBackendCPUReservationView.charge dataWidth chosen.1 ready)+5 := by
    as_aux_lemma =>
      dsimp only
      cases option : chosen.2 with
      | none =>
        have flag : selected.2=false := by simpa only [option] using same.2
        simp only [flag,Bool.false_eq_true,ite_false,profile,WordHashCommonBackendCPUOptionBind.run,
          WordHashCommonBackendCPUOptionBind.cost,option,Nat.zero_add]
        exact ⟨⟨same.1,rfl⟩,by decide⟩
      | some value =>
        have payload:=same.2
        simp only [option] at payload
        have packed:=WordHashCommonBackendRAMProducerProgram.pack_state dataWidth selected.1 chosen.1.val same.1
        simp only [payload.1,ite_true,WordHashCommonBackendCPUOptionBind.run,
          WordHashCommonBackendCPUOptionBind.cost,option,Nat.zero_add]
        rw [packed,read_profile dataWidth chosen.1 ready]
        exact ⟨⟨rfl,rfl⟩,by omega⟩
  let selected:=WordHashCommonBackendRAMPreparationDecision.reference dataWidth
    WordHashCommonBackendOwnedReservationCode.code state valid registers
  have same:=WordHashCommonBackendRAMPreparationDecision.reference_agrees dataWidth
    WordHashCommonBackendOwnedReservationCode.code state valid registers
  have next:=finish (WordHashCommonBackendCPUReservationCode.run dataWidth state valid)
    (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid) selected same
  rw [code,WordHashCommonBackendRAMPreparationDecision.profile_refines]
  dsimp only
  refine ⟨?_,?_⟩
  · simpa only [WordHashCommonBackendCPUReservation.run,WordHashCommonBackendCPUReservation.selected,
      WordHashCommonBackendCPUReservation.read] using next.1
  · have scalar (a b c : Nat) (bound : b≤c+5) : a+b≤a+c+5 := by omega
    have inequality:=scalar (WordHashCommonBackendCPUReservationCode.charge dataWidth state valid) _ _ next.2
    simpa only [WordHashCommonBackendCPUReservation.charge,WordHashCommonBackendCPUReservation.selected,
      WordHashCommonBackendCPUReservationCode.charge,WordHashCommonBackendCPUOptionBind.cost,
      Nat.zero_add,Nat.add_assoc] using inequality

end DynamicLexBFS.WordHashCommonBackendRAMReservationProgram
