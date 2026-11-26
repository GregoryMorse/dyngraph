module
public import WordHashCommonBackendOwnedSingleBindings

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSingleErase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)
open WordHashCommonBackendOwnedSingleBindings (removed removedInput erasePhysical)

def join {S : Type} (removed finished : S×Nat) : (S×Bool)×Nat :=
  ((finished.1,true),removed.2+finished.2+1)

theorem join_fields {S : Type} (removed finished : S×Nat) :
    (join removed finished).1.1=finished.1 ∧ (join removed finished).1.2=true ∧
    (join removed finished).2=removed.2+finished.2+1 := ⟨rfl,rfl,rfl⟩

def removing (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey state ready hword

def finishing (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedSingleFrame.run dataWidth (removing dataWidth base state ready hword).1

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let first:=WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey state ready hword
  let second:=WordHashCommonBackendOwnedSingleFrame.run dataWidth first.1
  join first second

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashPhysicalCore.finishErase input.frame (erasePhysical base input physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedSingleFrame.outputInput (removedInput base input physical) (removed base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedControlErase.charge base false retainedKey input physical+
    WordHashCommonBackendOwnedSingleFrame.bound+1

theorem run_fields (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    (run dataWidth base state ready hword).1.1=(finishing dataWidth base state ready hword).1 ∧
    (run dataWidth base state ready hword).1.2=true ∧
    (run dataWidth base state ready hword).2=(removing dataWidth base state ready hword).2+
      (finishing dataWidth base state ready hword).2+1 :=
  join_fields (removing dataWidth base state ready hword) (finishing dataWidth base state ready hword)

attribute [local irreducible] run join WordHashCommonBackendOwnedControlErase.run
  WordHashCommonBackendOwnedSingleFrame.run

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
  have he:=WordHashCommonBackendOwnedControlErase.run_correct_cost dataWidth base false retainedKey
    state ready hword input physical h cache owned
  have hf:=WordHashCommonBackendOwnedSingleFrame.run_correct_cost dataWidth
    (removing dataWidth base state ready hword).1 (removedInput base input physical)
    (removed base input physical) he.1 he.2.1 he.2.2.1
  have core:=hf.1.1
  rw [WordHashCommonBackendOwnedSingleBindings.erase_finish_core] at core
  have fields:=run_fields dataWidth base state ready hword
  rw [fields.1,fields.2.1,fields.2.2]
  exact ⟨core,hf.2.1,hf.2.2.1,WordHashCommonBackendOwnedSingleBindings.erase_finish_frame dataWidth base input physical,
    rfl,Nat.add_le_add_right (Nat.add_le_add he.2.2.2 hf.2.2.2) 1⟩

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  rw [(run_fields dataWidth base state ready hword).1]
  exact WordHashCommonBackendOwnedSingleFrame.run_ready dataWidth (removing dataWidth base state ready hword).1
    (WordHashCommonBackendOwnedControlErase.run_ready dataWidth base false retainedKey state ready hword)

end DynamicLexBFS.WordHashCommonBackendOwnedSingleErase
