module
public import WordHashCommonBackendOwnedReservationCode
public import WordHashCommonBackendOwnedReservationView
public import WordHashCommonBackendOwnedProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReservation
open WordHashLookupPacket (Word)
open WordHashWordProgram (Context)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def someResult {S T : Type} (result : (S×T)×Nat) : (S×Option T)×Nat :=
  ((result.1.1,some result.1.2),result.2+1)

theorem some_fields {S T : Type} (result : (S×T)×Nat) :
    (someResult result).1.1=result.1.1 ∧
    (someResult result).1.2=some result.1.2 ∧ (someResult result).2=result.2+1 := ⟨rfl,rfl,rfl⟩

def readSome (width : Nat) (state : State width) : (State width×Option (Context width))×Nat :=
  let read:=WordHashCommonBackendOwnedReservationView.run width state
  someResult read

attribute [local irreducible] WordHashCommonBackendOwnedReservationView.run

theorem read_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (readSome width state).1.1.current.control physical ∧
    Cache width (readSome width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (readSome width state).1.1 input ∧
    (readSome width state).1.2=some (WordHashPhysicalPreparation.reservationView physical.core) ∧
    (readSome width state).2≤26 := by
  have result:=WordHashCommonBackendOwnedReservationView.run_correct_cost width state input physical h cache owned
  have fields : (readSome width state).1.1=(WordHashCommonBackendOwnedReservationView.run width state).1.1 ∧
      (readSome width state).1.2=some (WordHashCommonBackendOwnedReservationView.run width state).1.2 ∧
      (readSome width state).2=(WordHashCommonBackendOwnedReservationView.run width state).2+1 :=
    some_fields (WordHashCommonBackendOwnedReservationView.run width state)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact result.1
  · rw [fields.1];exact result.2.1
  · rw [fields.1];exact result.2.2.1
  · rw [fields.2.1,result.2.2.2.1]
  · rw [fields.2.2];have bounded:=result.2.2.2.2;omega

def run (width : Nat) (state : State width) : (State width×Option (Context width))×Nat :=
  let selected:=WordHashCommonBackendOwnedReservationCode.run width state
  WordHashCommonBackendOwnedProducer.bind selected (fun _ current=>readSome width current)

def reference {width : Nat} (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Context width) :=
  let selected:=WordHashCommonBackendOwnedReservationCode.reference physical
  match selected.2 with
  | none => (selected.1,none)
  | some _ => (selected.1,some (WordHashPhysicalPreparation.reservationView selected.1.core))

theorem reference_actual (width : Nat) (physical : WordHashPhysicalControl.State width) :
    ((reference physical).1.core,(reference physical).2)=WordHashPhysicalPreparation.reserve physical.core := by
  simp only [reference,WordHashCommonBackendOwnedReservationCode.reference,
    WordHashPhysicalPreparation.reserve,WordHashPhysicalPreparation.primitive,
    WordHashPhysicalPreparation.reservationView]
  repeat' first | rfl | (split <;> try simp_all)

attribute [local irreducible] WordHashCommonBackendOwnedReservationCode.run readSome
  WordHashCommonBackendOwnedProducer.bind

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control (reference physical).1 ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧ (run width state).1.2=(reference physical).2 ∧ (run width state).2≤213 := by
  have selected:=WordHashCommonBackendOwnedReservationCode.run_correct_cost width state input physical h cache owned hword
  have read :
      Rep (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.1.current.control
        (WordHashCommonBackendOwnedReservationCode.reference physical).1 ∧
      Cache width (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.1.current.control.bank.bank.backend ∧
      OwnedRep (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.1 input ∧
      (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.2=
        some (WordHashPhysicalPreparation.reservationView (WordHashCommonBackendOwnedReservationCode.reference physical).1.core) ∧
      (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).2≤26 := by
    exact read_correct_cost width (WordHashCommonBackendOwnedReservationCode.run width state).1.1
      input (WordHashCommonBackendOwnedReservationCode.reference physical).1 selected.1 selected.2.1 selected.2.2.1
  let post : State width→Option (Context width)→Prop:=fun current result=>
    Rep current.current.control (reference physical).1 ∧ Cache width current.current.control.bank.bank.backend ∧
    OwnedRep current input ∧ result=(reference physical).2
  have noneCase : (WordHashCommonBackendOwnedReservationCode.run width state).1.2=none→
      post (WordHashCommonBackendOwnedReservationCode.run width state).1.1 none := by
    intro choice
    have flag:=selected.2.2.2.1.symm.trans choice
    have same : reference physical=((WordHashCommonBackendOwnedReservationCode.reference physical).1,none) := by
      unfold reference
      dsimp only
      rw [flag]
    change Rep _ (reference physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨selected.1,selected.2.1,selected.2.2.1,rfl⟩
  have someCase : ∀ marker,(WordHashCommonBackendOwnedReservationCode.run width state).1.2=some marker→
      post (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.1
        (readSome width (WordHashCommonBackendOwnedReservationCode.run width state).1.1).1.2 := by
    intro marker choice
    have flag:=selected.2.2.2.1.symm.trans choice
    have same : reference physical=((WordHashCommonBackendOwnedReservationCode.reference physical).1,
        some (WordHashPhysicalPreparation.reservationView (WordHashCommonBackendOwnedReservationCode.reference physical).1.core)) := by
      unfold reference
      dsimp only
      rw [flag]
    change Rep _ (reference physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    have result:=read
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1⟩
  have result:=WordHashCommonBackendOwnedProducer.bind_correct
    (WordHashCommonBackendOwnedReservationCode.run width state) (fun _ current=>readSome width current)
    post 186 26 noneCase someCase selected.2.2.2.2 (fun _=>read.2.2.2.2)
  exact ⟨result.1.1,result.1.2.1,result.1.2.2.1,result.1.2.2.2,result.2⟩

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReservation
