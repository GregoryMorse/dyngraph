module
public import WordHashCommonBackendCPUReservationView
public import WordHashCommonBackendOwnedReservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReservation
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashWordProgram (Context)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUReservationCode.run WordHashCommonBackendCPUReservationView.run WordHashCommonBackendCPUOptionBind.run

def selected (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUReservationCode.run dataWidth state valid
def read (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReservationView.run dataWidth (selected dataWidth state valid).1 (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUOptionBind.run (selected dataWidth state valid)
  (fun _=>((read dataWidth state valid).1,some (read dataWidth state valid).2))

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUOptionBind.cost
  (WordHashCommonBackendCPUReservationCode.charge dataWidth state valid) (selected dataWidth state valid)
  (fun _=>WordHashCommonBackendCPUReservationView.charge dataWidth (selected dataWidth state valid).1 (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid))

def bound : Nat := WordHashCommonBackendCPUReservationCode.bound+160

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth state valid).1 input (WordHashCommonBackendOwnedReservation.reference physical).1 ∧
      (run dataWidth state valid).2=(WordHashCommonBackendOwnedReservation.reference physical).2 ∧ charge dataWidth state valid≤bound := by
  have selection:=WordHashCommonBackendCPUReservationCode.correct_cost dataWidth state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=selection.1
  have shown:=WordHashCommonBackendCPUReservationView.correct_cost dataWidth (selected dataWidth state valid).1
    (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid) middle input (WordHashCommonBackendOwnedReservationCode.reference physical).1 b c k o
  let post : Live dataWidth→Option (Context dataWidth)→Prop:=fun current answer=>
    Result dataWidth current input (WordHashCommonBackendOwnedReservation.reference physical).1 ∧ answer=(WordHashCommonBackendOwnedReservation.reference physical).2
  have noCase : (selected dataWidth state valid).2=none→post (selected dataWidth state valid).1 none := by
    intro chosen
    have choice:=selection.2.1.symm.trans chosen
    have same : WordHashCommonBackendOwnedReservation.reference physical=((WordHashCommonBackendOwnedReservationCode.reference physical).1,none) := by
      unfold WordHashCommonBackendOwnedReservation.reference
      dsimp only
      rw [choice]
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨selection.1,rfl⟩
  have yesCase : ∀ flag,(selected dataWidth state valid).2=some flag→post (read dataWidth state valid).1 (some (read dataWidth state valid).2) := by
    intro flag chosen
    have choice:=selection.2.1.symm.trans chosen
    have same : WordHashCommonBackendOwnedReservation.reference physical=((WordHashCommonBackendOwnedReservationCode.reference physical).1,
        some (WordHashPhysicalPreparation.reservationView (WordHashCommonBackendOwnedReservationCode.reference physical).1.core)) := by
      unfold WordHashCommonBackendOwnedReservation.reference
      dsimp only
      rw [choice]
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨shown.1,congrArg some shown.2.1⟩
  have result:=WordHashCommonBackendCPUOptionBind.correct_cost (selected dataWidth state valid)
    (fun _=>((read dataWidth state valid).1,some (read dataWidth state valid).2)) post
    (WordHashCommonBackendCPUReservationCode.charge dataWidth state valid) WordHashCommonBackendCPUReservationCode.bound 160
    (fun _=>WordHashCommonBackendCPUReservationView.charge dataWidth (selected dataWidth state valid).1 (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid))
    noCase yesCase selection.2.2 (fun _=>shown.2.2)
  exact ⟨result.1.1,result.1.2,result.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUOptionBind.valid_after (selected dataWidth state valid) (fun _=>((read dataWidth state valid).1,some (read dataWidth state valid).2))
    (Valid dataWidth) (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid)
    (fun _=>WordHashCommonBackendCPUReservationView.valid_after dataWidth (selected dataWidth state valid).1 (WordHashCommonBackendCPUReservationCode.valid_after dataWidth state valid))

end DynamicLexBFS.WordHashCommonBackendCPUReservation
