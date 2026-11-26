module
public import WordHashCommonBackendOwnedDualGuard
public import WordHashCommonBackendOwnedDualSuccess
public import WordHashCommonBackendOwnedDualResult

@[expose] public section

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
  WordHashCommonBackendOwnedDualSuccess.run WordHashCommonBackendOwnedDualResult.tag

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

def fromChecked (dataWidth : Nat) (base : Word dataWidth) (checked : (State dataWidth×Bool)×Nat)
    (ready : Ready dataWidth checked.1.1) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  if checked.1.2 then WordHashCommonBackendOwnedDualResult.tag dataWidth false checked.2 (checked.1.1,0) else
    WordHashCommonBackendOwnedDualResult.tag dataWidth true checked.2
      (WordHashCommonBackendOwnedDualSuccess.run dataWidth base checked.1.1 ready hword)

theorem from_checked_correct_cost (dataWidth : Nat) (base : Word dataWidth)
    (checked : (State dataWidth×Bool)×Nat) (ready : Ready dataWidth checked.1.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep checked.1.1.current.control physical) (cache : Cache dataWidth checked.1.1.current.control.bank.bank.backend)
    (owned : OwnedRep checked.1.1 input) (same : checked.1.2=missing physical)
    (prior : Nat) (bounded : checked.2≤prior) :
    Rep (fromChecked dataWidth base checked ready hword).1.1.current.control (reference base input physical).state ∧
    Cache dataWidth (fromChecked dataWidth base checked ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (fromChecked dataWidth base checked ready hword).1.1 (outputInput base input physical) ∧
    (fromChecked dataWidth base checked ready hword).1.2=(reference base input physical).accepted ∧
    (fromChecked dataWidth base checked ready hword).2≤
      if missing physical then prior+1 else prior+WordHashCommonBackendOwnedDualSuccess.charge base input physical+1 := by
  by_cases absent : missing physical=true
  · have actual : checked.1.2=true:=same.trans absent
    have hp:=WordHashCommonBackendOwnedDualResult.tag_correct_cost dataWidth false checked.2 prior
      (checked.1.1,0) input physical 0 bounded ⟨h,cache,owned,Nat.le_refl 0⟩
    simpa only [fromChecked,actual,reference,outputInput,absent,ite_true,Nat.add_zero] using hp
  · have actual : ¬checked.1.2=true := by
      intro contradictory
      exact absent (same.symm.trans contradictory)
    have hs:=WordHashCommonBackendOwnedDualSuccess.run_correct_cost dataWidth base
      checked.1.1 ready hword input physical h cache owned
    have hp:=WordHashCommonBackendOwnedDualResult.tag_correct_cost dataWidth true checked.2 prior
      (WordHashCommonBackendOwnedDualSuccess.run dataWidth base checked.1.1 ready hword)
      (WordHashCommonBackendOwnedDualSuccess.outputInput base input physical)
      (WordHashCommonBackendOwnedDualSuccess.reference base input physical)
      (WordHashCommonBackendOwnedDualSuccess.charge base input physical) bounded hs
    simpa only [fromChecked,actual,reference,outputInput,absent,Bool.false_eq_true,ite_false] using hp

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  fromChecked dataWidth base (WordHashCommonBackendOwnedDualGuard.run dataWidth state)
    (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword

theorem run_missing_eq (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (absent : (WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true) :
    let checked:=WordHashCommonBackendOwnedDualGuard.run dataWidth state
    run dataWidth base state ready hword=((checked.1.1,false),checked.2+1) := by
  simp only [run,fromChecked,absent,ite_true,WordHashCommonBackendOwnedDualResult.tag,Nat.add_zero]

theorem run_found_eq (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (present : ¬(WordHashCommonBackendOwnedDualGuard.run dataWidth state).1.2=true) :
    let checked:=WordHashCommonBackendOwnedDualGuard.run dataWidth state
    let moved:=WordHashCommonBackendOwnedDualSuccess.run dataWidth base checked.1.1
      (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword
    run dataWidth base state ready hword=((moved.1,true),checked.2+moved.2+1) := by
  simp only [run,fromChecked,present,Bool.false_eq_true,ite_false,WordHashCommonBackendOwnedDualResult.tag]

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
  unfold run charge
  have hc:=WordHashCommonBackendOwnedDualGuard.run_correct_cost dataWidth state input physical h cache owned
  exact from_checked_correct_cost dataWidth base (WordHashCommonBackendOwnedDualGuard.run dataWidth state)
    (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth state ready) hword input physical
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 15 hc.2.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,(reference base input physical).state,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDualAfterPut
