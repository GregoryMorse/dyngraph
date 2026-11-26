module
public import WordHashCommonBackendRAMPreparationDecision
public import WordHashCommonBackendRAMFrameReturnProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMFrameReturnCost
open WordHashCommonBackendRAMOutputMachine (State Registers embedFrame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashFrameReadProgram (Field put)
open WordHashCommonBackendCPUFrameRead (source)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUWordRead.charge

-- C02-B/B2: all fifteen returned frame words are canonical RAM words.
def Agreement (dataWidth : Nat) (actual : State dataWidth×Bool)
    (expected : Live dataWidth×Option (WordHashFlatControl.Frame dataWidth)) : Prop :=
  actual.1.cpu=expected.1.val ∧ match expected.2 with
  | none => actual.2=false
  | some frame => actual.2=true ∧ actual.1.output.frame=embedFrame dataWidth frame

def code (dataWidth : Nat) (enter : Bool) : WordHashCommonBackendRAMWordTransfer.Program dataWidth :=
  WordHashCommonBackendRAMWordTransfer.lift (WordHashCommonBackendRAMFrameReturnProgram.code dataWidth enter)
    (.stop true) (.stop false)

theorem fields_charge (dataWidth : Nat) (fields : List Field) (initial : WordHashFlatControl.Frame dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (WordHashCommonBackendRAMOutputProgram.profile
      (WordHashCommonBackendRAMFrameSnapshot.fieldsCode dataWidth fields) ⟨state.val,registers⟩).2=
      WordHashCommonBackendCPUReadFields.charge dataWidth source put fields initial state valid+4*fields.length+1 := by
  induction fields generalizing initial state registers with
  | nil => rfl
  | cons field rest ih =>
    have packed : WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers=
        ⟨(WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1.val,
          (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output⟩ := by rfl
    rw [WordHashCommonBackendRAMFrameSnapshot.fieldsCode,
      WordHashCommonBackendRAMWordCapture.step_profile dataWidth (source field) field _ state valid registers,packed]
    dsimp only
    rw [ih (put initial field (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).2)
      (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1
      (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid)
      (WordHashCommonBackendRAMWordCapture.reference dataWidth (source field) field state valid registers).output]
    simp only [WordHashCommonBackendCPUReadFields.charge,List.length_cons]
    omega

theorem snapshot_charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    (WordHashCommonBackendRAMOutputProgram.profile (WordHashCommonBackendRAMFrameSnapshot.code dataWidth)
      ⟨state.val,registers⟩).2=WordHashCommonBackendCPUFrameRead.charge dataWidth state valid+76 := by
  have counted:=fields_charge dataWidth WordHashCallerIR.fields
    (WordHashCommonBackendOwnedFrameRead.zeroFrame dataWidth) state valid
    ⟨WordHashCommonBackendOwnedFrameRead.zeroFrame
      (WordHashCommonLayout.width (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)),registers.address,registers.mask⟩
  have length : WordHashCallerIR.fields.length=15 := by rfl
  rw [length] at counted
  rw [WordHashCommonBackendRAMFrameSnapshot.code,WordHashCommonBackendRAMFrameSnapshot.initialize_profile]
  change 15+_=WordHashCommonBackendCPUFrameRead.charge dataWidth state valid+76
  rw [counted]
  unfold WordHashCommonBackendCPUFrameRead.charge
  omega

theorem old_return_agrees (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (WordHashCommonBackendRAMOutputProgram.run
      (WordHashCommonBackendRAMFrameReturnProgram.code dataWidth enter) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid) := by
  cases enter with
  | false =>
    have actual:=WordHashCommonBackendRAMFrameSnapshot.run_refines dataWidth state valid registers
    exact ⟨actual.1,actual.2.2,actual.2.1⟩
  | true =>
    have actual:=WordHashCommonBackendRAMFrameSnapshot.run_refines dataWidth
      (WordHashCommonBackendCPUCurrentFrame.run dataWidth .entered state valid)
      (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth .entered state valid) registers
    simp only [WordHashCommonBackendRAMFrameReturnProgram.code,ite_true,WordHashCommonBackendRAMOutputProgram.run,
      WordHashCommonBackendRAMNativeFrame.current_run dataWidth .entered state valid]
    exact ⟨actual.1,actual.2.2,actual.2.1⟩

theorem old_return_charge (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (WordHashCommonBackendRAMOutputProgram.profile
      (WordHashCommonBackendRAMFrameReturnProgram.code dataWidth enter) ⟨state.val,registers⟩).2=
      WordHashCommonBackendCPUFrameReturn.charge dataWidth enter state valid+76 := by
  cases enter with
  | false => exact snapshot_charge dataWidth state valid registers
  | true =>
    simp only [WordHashCommonBackendRAMFrameReturnProgram.code,ite_true,WordHashCommonBackendRAMOutputProgram.profile,
      WordHashCommonBackendCPUTargetRuntime.erasure,
      WordHashCommonBackendRAMNativeFrame.current_run dataWidth .entered state valid,
      WordHashCommonBackendRAMNativeFrame.current_cost dataWidth .entered state valid]
    rw [snapshot_charge]
    unfold WordHashCommonBackendCPUFrameReturn.charge WordHashCommonBackendCPUCurrentFrameResult.charge
    omega

theorem profile_refines (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (WordHashCommonBackendRAMWordTransfer.profile (code dataWidth enter) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid) ∧
    (WordHashCommonBackendRAMWordTransfer.profile (code dataWidth enter) ⟨state.val,registers⟩).2=
      WordHashCommonBackendCPUFrameReturn.charge dataWidth enter state valid+76 := by
  have identity (before : (State dataWidth×Bool)×Nat) (positive : 1≤before.2) :
      (let tail:=if before.1.2 then WordHashCommonBackendRAMWordTransfer.profile (.stop true) before.1.1
          else WordHashCommonBackendRAMWordTransfer.profile (.stop false) before.1.1
       (tail.1,before.2-1+tail.2))=before := by
    as_aux_lemma =>
      rcases before with ⟨⟨current,flag⟩,spent⟩
      cases flag <;> simp only [WordHashCommonBackendRAMWordTransfer.profile,Bool.false_eq_true,ite_false,ite_true]
      all_goals
        apply Prod.ext
        · rfl
        · omega
  have exactProfile : WordHashCommonBackendRAMWordTransfer.profile (code dataWidth enter) ⟨state.val,registers⟩=
      WordHashCommonBackendRAMOutputProgram.profile
        (WordHashCommonBackendRAMFrameReturnProgram.code dataWidth enter) ⟨state.val,registers⟩ := by
    rw [code,WordHashCommonBackendRAMWordTransfer.lift_profile]
    exact identity _ (WordHashCommonBackendRAMOutputProgram.positive dataWidth _ _)
  rw [exactProfile]
  refine ⟨?_,old_return_charge dataWidth enter state valid registers⟩
  rw [WordHashCommonBackendRAMOutputProgram.erasure]
  exact old_return_agrees dataWidth enter state valid registers

end DynamicLexBFS.WordHashCommonBackendRAMFrameReturnCost
