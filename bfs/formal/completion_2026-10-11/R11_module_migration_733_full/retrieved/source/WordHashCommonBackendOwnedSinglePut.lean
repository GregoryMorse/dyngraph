module
public import WordHashCommonBackendOwnedSingleBindings

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSinglePut
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)
open WordHashCommonBackendOwnedSingleBindings (placed putPhysical)

def join {S : Type} (placed : S×Nat) (checked : (S×Bool)×Nat) (finished : S×Nat) : (S×Bool)×Nat :=
  ((finished.1,Bool.not checked.1.2),placed.2+checked.2+finished.2+1)

theorem join_fields {S : Type} (placed : S×Nat) (checked : (S×Bool)×Nat) (finished : S×Nat) :
    (join placed checked finished).1.1=finished.1 ∧ (join placed checked finished).1.2= Bool.not checked.1.2 ∧
    (join placed checked finished).2=placed.2+checked.2+finished.2+1 := ⟨rfl,rfl,rfl⟩

def placing (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedControlPut.run dataWidth base false retainedKey retainedValue state ready hword

def checking (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualGuard.run dataWidth (placing dataWidth base state ready hword).1

def finishing (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedSingleFrame.run dataWidth (checking dataWidth base state ready hword).1.1

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let first:=WordHashCommonBackendOwnedControlPut.run dataWidth base false retainedKey retainedValue state ready hword
  let second:=WordHashCommonBackendOwnedDualGuard.run dataWidth first.1
  let third:=WordHashCommonBackendOwnedSingleFrame.run dataWidth second.1.1
  join first second third

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashPhysicalCore.finishPut input.frame (putPhysical base input physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedSingleFrame.outputInput input (placed base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedControlPut.charge base false retainedKey retainedValue input physical+15+
    WordHashCommonBackendOwnedSingleFrame.bound+1

theorem run_fields (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    (run dataWidth base state ready hword).1.1=(finishing dataWidth base state ready hword).1 ∧
    (run dataWidth base state ready hword).1.2= Bool.not (checking dataWidth base state ready hword).1.2 ∧
    (run dataWidth base state ready hword).2=(placing dataWidth base state ready hword).2+
      (checking dataWidth base state ready hword).2+(finishing dataWidth base state ready hword).2+1 :=
  join_fields (placing dataWidth base state ready hword) (checking dataWidth base state ready hword)
    (finishing dataWidth base state ready hword)

attribute [local irreducible] run join WordHashCommonBackendOwnedControlPut.run
  WordHashCommonBackendOwnedDualGuard.run WordHashCommonBackendOwnedSingleFrame.run

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    WordHashCommonBackendCore.CoreRep dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend
      (reference base input physical).core ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (outputInput base input physical).frame=(reference base input physical).frame ∧
    (run dataWidth base state ready hword).1.2=(reference base input physical).accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hp:=WordHashCommonBackendOwnedControlPut.run_correct_cost dataWidth base false retainedKey retainedValue
    state ready hword input physical h cache owned
  have hg:=WordHashCommonBackendOwnedDualGuard.run_correct_cost dataWidth
    (placing dataWidth base state ready hword).1 input (placed base input physical) hp.1 hp.2.1 hp.2.2.1
  have hf:=WordHashCommonBackendOwnedSingleFrame.run_correct_cost dataWidth
    (checking dataWidth base state ready hword).1.1 input (placed base input physical) hg.1 hg.2.1 hg.2.2.1
  have core:=hf.1.1
  rw [WordHashCommonBackendOwnedSingleBindings.put_finish_core] at core
  have fields:=run_fields dataWidth base state ready hword
  rw [fields.1,fields.2.1,fields.2.2]
  refine ⟨core,hf.2.1,hf.2.2.1,WordHashCommonBackendOwnedSingleBindings.put_finish_frame dataWidth base input physical,?_,?_⟩
  · have tested : (checking dataWidth base state ready hword).1.2=
        WordHashCommonBackendOwnedDualGuard.missing (placed base input physical) := hg.2.2.2.1
    exact (congrArg Bool.not tested).trans
      (WordHashCommonBackendOwnedSingleBindings.put_accepted dataWidth base input physical)
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hp.2.2.2 hg.2.2.2.2) hf.2.2.2) 1

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  rw [(run_fields dataWidth base state ready hword).1]
  exact WordHashCommonBackendOwnedSingleFrame.run_ready dataWidth (checking dataWidth base state ready hword).1.1
    (WordHashCommonBackendOwnedDualGuard.run_ready dataWidth (placing dataWidth base state ready hword).1
      (WordHashCommonBackendOwnedControlPut.run_ready dataWidth base false retainedKey retainedValue state ready hword))

end DynamicLexBFS.WordHashCommonBackendOwnedSinglePut
