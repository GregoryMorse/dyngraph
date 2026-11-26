import WordHashCommonBackendOwnedDualGuard
import WordHashCommonBackendOwnedDualSuccess
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDualAfterPut
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualGuard (missing)

attribute [local irreducible] WordHashCommonBackendOwnedDualGuard.run
  WordHashCommonBackendOwnedDualSuccess.run

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  if missing physical then ⟨physical,false⟩ else
    ⟨WordHashCommonBackendOwnedDualSuccess.reference base input physical,true⟩

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  if missing physical then input else WordHashCommonBackendOwnedDualSuccess.outputInput base input physical

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  if missing physical then 15+1 else 15+WordHashCommonBackendOwnedDualSuccess.charge base input physical+1

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let checked:=WordHashCommonBackendOwnedDualGuard.run dataWidth state
  if checked.1.2 then ((checked.1.1,false),checked.2+1) else
    let moved:=WordHashCommonBackendOwnedDualSuccess.run dataWidth base checked.1.1
      (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword
    ((moved.1,true),checked.2+moved.2+1)

theorem run_missing_eq (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (absent : (WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true) :
    let checked:=WordHashCommonBackendOwnedDualGuard.run dataWidth state
    run dataWidth base state ready hword=((checked.1.1,false),checked.2+1) := by
  simp only [run,absent,ite_true]

theorem run_found_eq (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (present : ¬(WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true) :
    let checked:=WordHashCommonBackendOwnedDualGuard.run dataWidth state
    let moved:=WordHashCommonBackendOwnedDualSuccess.run dataWidth base checked.1.1
      (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword
    run dataWidth base state ready hword=((moved.1,true),checked.2+moved.2+1) := by
  simp only [run,present,ite_false]

attribute [local irreducible] run

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.1.current.control (reference base input physical).state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=(reference base input physical).accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hc:=WordHashCommonBackendOwnedDualGuard.run_correct_cost dataWidth state input physical h cache owned
  by_cases absent : missing physical=true
  · have actual : (WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true:=hc.2.2.2.1.trans absent
    rw [run_missing_eq dataWidth base state ready hword actual]
    simp only [reference,outputInput,charge,absent,ite_true]
    exact ⟨hc.1,hc.2.1,hc.2.2.1,rfl,Nat.add_le_add hc.2.2.2.2 (Nat.le_refl 1)⟩
  · have actual : ¬(WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true := by
      intro contradictory
      exact absent (hc.2.2.2.1.symm.trans contradictory)
    have hs:=WordHashCommonBackendOwnedDualSuccess.run_correct_cost dataWidth base
      (WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.1
      (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword input physical
      hc.1 hc.2.1 hc.2.2.1
    rw [run_found_eq dataWidth base state ready hword actual]
    simp only [reference,outputInput,charge,absent,ite_false]
    exact ⟨hs.1,hs.2.1,hs.2.2.1,rfl,
      Nat.add_le_add (Nat.add_le_add hc.2.2.2.2 hs.2.2.2) (Nat.le_refl 1)⟩

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,(reference base input physical).state,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDualAfterPut
