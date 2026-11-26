module
public import WordHashCommonBackendCPUReservation
public import WordHashCommonBackendOwnedPreparationFinish

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationFinish
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUReservation.run WordHashCommonBackendCPUFrameReturn.run
  WordHashCommonBackendCPUOptionBind.run WordHashCommonBackendCPUPreparationLoad.run WordHashCommonBackendCPUPreparationTest.run

def reserved (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUReservation.run dataWidth state valid
def accepted (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUOptionBind.run (reserved dataWidth state valid)
  (fun _=>WordHashCommonBackendCPUFrameReturn.run dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid))

def acceptedCharge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUOptionBind.cost
  (WordHashCommonBackendCPUReservation.charge dataWidth state valid) (reserved dataWidth state valid)
  (fun _=>WordHashCommonBackendCPUFrameReturn.charge dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid))
def acceptedBound : Nat := WordHashCommonBackendCPUReservation.bound+WordHashCommonBackendCPUFrameReturn.bound true

theorem accepted_correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (accepted dataWidth state valid).1 input (WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical).1 ∧
      (accepted dataWidth state valid).2=(WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical).2 ∧ acceptedCharge dataWidth state valid≤acceptedBound := by
  have reservation:=WordHashCommonBackendCPUReservation.correct_cost dataWidth state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=reservation.1
  have entered:=WordHashCommonBackendCPUFrameReturn.correct_cost dataWidth true (reserved dataWidth state valid).1
    (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid) middle input (WordHashCommonBackendOwnedReservation.reference physical).1 b c k o
  let post : Live dataWidth→Option (Frame dataWidth)→Prop:=fun current answer=>
    Result dataWidth current input (WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical).1 ∧ answer=(WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical).2
  have noCase : (reserved dataWidth state valid).2=none→post (reserved dataWidth state valid).1 none := by
    intro chosen
    have choice:=reservation.2.1.symm.trans chosen
    have same : WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical=((WordHashCommonBackendOwnedReservation.reference physical).1,none) := by
      unfold WordHashCommonBackendOwnedPreparationFinish.acceptedReference
      dsimp only
      rw [choice]
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨reservation.1,rfl⟩
  have yesCase : ∀ context,(reserved dataWidth state valid).2=some context→post
      (WordHashCommonBackendCPUFrameReturn.run dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid)).1
      (WordHashCommonBackendCPUFrameReturn.run dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid)).2 := by
    intro context chosen
    have choice:=reservation.2.1.symm.trans chosen
    have same : WordHashCommonBackendOwnedPreparationFinish.acceptedReference physical=
        WordHashCommonBackendCPUFrameReturn.reference dataWidth true (WordHashCommonBackendOwnedReservation.reference physical).1 := by
      unfold WordHashCommonBackendOwnedPreparationFinish.acceptedReference
      dsimp only
      rw [choice]
      rfl
    change Result _ _ _ _ ∧ _
    rw [same]
    exact ⟨entered.1,entered.2.1⟩
  have result:=WordHashCommonBackendCPUOptionBind.correct_cost (reserved dataWidth state valid)
    (fun _=>WordHashCommonBackendCPUFrameReturn.run dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid)) post
    (WordHashCommonBackendCPUReservation.charge dataWidth state valid) WordHashCommonBackendCPUReservation.bound (WordHashCommonBackendCPUFrameReturn.bound true)
    (fun _=>WordHashCommonBackendCPUFrameReturn.charge dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid))
    noCase yesCase reservation.2.2 (fun _=>entered.2.2)
  exact ⟨result.1.1,result.1.2,result.2⟩

theorem accepted_valid (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (accepted dataWidth state valid).1 :=
  WordHashCommonBackendCPUOptionBind.valid_after (reserved dataWidth state valid)
    (fun _=>WordHashCommonBackendCPUFrameReturn.run dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid))
    (Valid dataWidth) (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid)
    (fun _=>WordHashCommonBackendCPUFrameReturn.valid_after dataWidth true (reserved dataWidth state valid).1 (WordHashCommonBackendCPUReservation.valid_after dataWidth state valid))

def loaded (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationLoad.run dataWidth destination supply limit state valid
def tested (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUPreparationTest.run dataWidth .same (loaded dataWidth destination supply limit state valid)

def requested (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  if (tested dataWidth destination supply limit state valid).2 then accepted dataWidth (tested dataWidth destination supply limit state valid).1
    (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth .same (loaded dataWidth destination supply limit state valid) (WordHashCommonBackendCPUPreparationLoad.valid_after dataWidth destination supply limit state valid))
  else ((tested dataWidth destination supply limit state valid).1,none)

def requestedCharge (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUPreparationLoad.charge dataWidth destination supply limit state valid+
    WordHashCommonBackendCPUPreparationTest.charge dataWidth .same (loaded dataWidth destination supply limit state valid)+
    (if (tested dataWidth destination supply limit state valid).2 then acceptedCharge dataWidth (tested dataWidth destination supply limit state valid).1
      (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth .same (loaded dataWidth destination supply limit state valid) (WordHashCommonBackendCPUPreparationLoad.valid_after dataWidth destination supply limit state valid)) else 0)
def requestedBound : Nat := 576+197+acceptedBound

theorem requested_correct_cost (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (requested dataWidth destination supply limit state valid).1 input (WordHashCommonBackendOwnedPreparationFinish.requestedReference destination supply limit physical).1 ∧
      (requested dataWidth destination supply limit state valid).2=(WordHashCommonBackendOwnedPreparationFinish.requestedReference destination supply limit physical).2 ∧
      requestedCharge dataWidth destination supply limit state valid≤requestedBound := by
  have load:=WordHashCommonBackendCPUPreparationLoad.correct_cost dataWidth destination supply limit state valid view input physical bank control cache owned hword
  obtain ⟨first,b,c,k,o⟩:=load.1
  have test:=WordHashCommonBackendCPUPreparationTest.correct_cost dataWidth .same (loaded dataWidth destination supply limit state valid) first input
    (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=test.1
  have yes:=accepted_correct_cost dataWidth (tested dataWidth destination supply limit state valid).1
    (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth .same (loaded dataWidth destination supply limit state valid) (WordHashCommonBackendCPUPreparationLoad.valid_after dataWidth destination supply limit state valid))
    second input (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) sb sc sk so hword
  have chosen : (tested dataWidth destination supply limit state valid).2=WordHashPhysicalPreparation.test (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical).core.store .same := test.2.1
  cases flag : (tested dataWidth destination supply limit state valid).2 with
  | false =>
    have same : WordHashCommonBackendOwnedPreparationFinish.requestedReference destination supply limit physical=
        (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical,none) := by
      unfold WordHashCommonBackendOwnedPreparationFinish.requestedReference
      dsimp only
      rw [←chosen,flag]
      rfl
    rw [same]
    simp only [requested,requestedCharge,flag,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact ⟨test.1,True.intro,Nat.le_trans (Nat.add_le_add load.2 test.2.2) (Nat.le_add_right _ _)⟩
  | true =>
    have same : WordHashCommonBackendOwnedPreparationFinish.requestedReference destination supply limit physical=
        WordHashCommonBackendOwnedPreparationFinish.acceptedReference (WordHashCommonBackendOwnedPreparationLoad.reference destination supply limit physical) := by
      unfold WordHashCommonBackendOwnedPreparationFinish.requestedReference
      dsimp only
      rw [←chosen,flag]
      rfl
    rw [same]
    simp only [requested,requestedCharge,flag,ite_true]
    exact ⟨yes.1,yes.2.1,Nat.add_le_add (Nat.add_le_add load.2 test.2.2) yes.2.2⟩

theorem requested_valid (dataWidth : Nat) (destination supply limit : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (requested dataWidth destination supply limit state valid).1 := by
  unfold requested
  split
  · exact accepted_valid dataWidth _ _
  · exact WordHashCommonBackendCPUPreparationTest.valid_after dataWidth .same (loaded dataWidth destination supply limit state valid) (WordHashCommonBackendCPUPreparationLoad.valid_after dataWidth destination supply limit state valid)

def run (dataWidth : Nat) (limit : Word dataWidth) (supply selected : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Option (Frame dataWidth) :=
  match selected,supply with
  | none,_ => WordHashCommonBackendCPUFrameReturn.run dataWidth false state valid
  | some _,none => (state,none)
  | some destination,some wanted => requested dataWidth destination wanted limit state valid

def charge (dataWidth : Nat) (limit : Word dataWidth) (supply selected : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  match selected,supply with
  | none,_ => WordHashCommonBackendCPUFrameReturn.charge dataWidth false state valid
  | some _,none => 0
  | some destination,some wanted => requestedCharge dataWidth destination wanted limit state valid
def bound : Nat := max 600 requestedBound

theorem correct_cost (dataWidth : Nat) (limit : Word dataWidth) (supply selected : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth limit supply selected state valid).1 input (WordHashCommonBackendOwnedPreparationFinish.reference limit supply selected physical).1 ∧
      (run dataWidth limit supply selected state valid).2=(WordHashCommonBackendOwnedPreparationFinish.reference limit supply selected physical).2 ∧ charge dataWidth limit supply selected state valid≤bound := by
  cases selected with
  | none =>
    have result:=WordHashCommonBackendCPUFrameReturn.correct_cost dataWidth false state valid view input physical bank control cache owned
    exact ⟨result.1,result.2.1,Nat.le_trans result.2.2 (Nat.le_max_left _ _)⟩
  | some destination => cases supply with
    | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.zero_le _⟩
    | some wanted =>
      have result:=requested_correct_cost dataWidth destination wanted limit state valid view input physical bank control cache owned hword
      exact ⟨result.1,result.2.1,Nat.le_trans result.2.2 (Nat.le_max_right _ _)⟩

theorem valid_after (dataWidth : Nat) (limit : Word dataWidth) (supply selected : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth limit supply selected state valid).1 := by
  cases selected with
  | none => exact WordHashCommonBackendCPUFrameReturn.valid_after dataWidth false state valid
  | some destination => cases supply with
    | none => exact valid
    | some wanted => exact requested_valid dataWidth destination wanted limit state valid

end DynamicLexBFS.WordHashCommonBackendCPUPreparationFinish
