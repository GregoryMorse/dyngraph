module
public import WordHashCommonBackendOwnedWordRead
public import WordHashPhysicalPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReservationView
open WordHashLookupPacket (Word)
open WordHashWordProgram (Context)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def join {S : Type} {width : Nat} (start capacity initialized live : (S×Word width)×Nat) : (S×Context width)×Nat :=
  ((live.1.1,⟨start.1.2,capacity.1.2,initialized.1.2,live.1.2⟩),start.2+capacity.2+initialized.2+live.2+1)

theorem join_fields {S : Type} {width : Nat} (start capacity initialized live : (S×Word width)×Nat) :
    (join start capacity initialized live).1.1=live.1.1 ∧
    (join start capacity initialized live).1.2=⟨start.1.2,capacity.1.2,initialized.1.2,live.1.2⟩ ∧
    (join start capacity initialized live).2=start.2+capacity.2+initialized.2+live.2+1 := ⟨rfl,rfl,rfl⟩

def run (width : Nat) (state : State width) : (State width×Context width)×Nat :=
  let start:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .capacity)) state
  let capacity:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt)) start.1.1
  let initialized:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized)) capacity.1.1
  let live:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .live)) initialized.1.1
  join start capacity initialized live

attribute [local irreducible] WordHashCommonBackendOwnedWordRead.run

theorem run_fields (width : Nat) (state : State width) :
    let start:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .capacity)) state
    let capacity:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt)) start.1.1
    let initialized:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized)) capacity.1.1
    let live:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .live)) initialized.1.1
    (run width state).1.1=live.1.1 ∧
    (run width state).1.2=⟨start.1.2,capacity.1.2,initialized.1.2,live.1.2⟩ ∧
    (run width state).2=start.2+capacity.2+initialized.2+live.2+1 := by
  let start:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .capacity)) state
  let capacity:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt)) start.1.1
  let initialized:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized)) capacity.1.1
  let live:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .live)) initialized.1.1
  exact join_fields start capacity initialized live

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=WordHashPhysicalPreparation.reservationView physical.core ∧ (run width state).2≤25 := by
  let start:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .capacity)) state
  let capacity:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt)) start.1.1
  let initialized:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized)) capacity.1.1
  have hs:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.argument .capacity))
    state input physical h cache owned
  have hc:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.parameter .salt))
    start.1.1 input physical hs.1 hs.2.1 hs.2.2.1
  have hi:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.argument .initialized))
    capacity.1.1 input physical hc.1 hc.2.1 hc.2.2.1
  have hl:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.argument .live))
    initialized.1.1 input physical hi.1 hi.2.1 hi.2.2.1
  have fields:=run_fields width state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact hl.1
  · rw [fields.1];exact hl.2.1
  · rw [fields.1];exact hl.2.2.1
  · rw [fields.2.1,hs.2.2.2.1,hc.2.2.2.1,hi.2.2.2.1,hl.2.2.2.1]
    rfl
  · rw [fields.2.2]
    have a:=hs.2.2.2.2;have b:=hc.2.2.2.2;have c:=hi.2.2.2.2;have d:=hl.2.2.2.2
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d) 1

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReservationView
