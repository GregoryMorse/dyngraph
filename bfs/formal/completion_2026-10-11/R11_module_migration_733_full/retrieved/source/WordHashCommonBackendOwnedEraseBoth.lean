module
public import WordHashCommonBackendOwnedDualSuccess
public import WordHashCommonBackendOwnedEraseRetention

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEraseBoth
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)

attribute [local irreducible] WordHashCommonBackendOwnedControlErase.run WordHashPhysicalControl.erase

def first {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedControlErase.reference base false retainedKey input physical

def firstInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedControlErase.outputInput base false retainedKey input physical

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedControlErase.reference base true retainedKey
    (firstInput base input physical) (first base input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base input physical=(WordHashPhysicalControl.eraseBoth base.val input.limit input.frame
      input.packet input.value physical).state := by
  have retained:=WordHashCommonBackendOwnedEraseRetention.output_fields dataWidth base false retainedKey input physical
  have hf:=WordHashCommonBackendOwnedOtherCounters.packed_reference dataWidth base false retainedKey True.intro input physical
  change first base input physical=_ at hf
  have hs:=WordHashCommonBackendOwnedOtherCounters.packed_reference dataWidth base true retainedKey True.intro
    (firstInput base input physical) (first base input physical)
  change reference base input physical=
    let after:=firstInput base input physical
    let before:=first base input physical
    let removed:=WordHashPhysicalControl.erase base.val after.limit after.frame true before.newHead before.newCount
      after.packet after.value before.core
    ⟨removed.state,before.oldHead,before.oldCount,removed.heads,removed.lives⟩ at hs
  dsimp only at hs
  change (firstInput base input physical).frame=input.frame ∧
    (firstInput base input physical).packet=input.packet ∧ (firstInput base input physical).limit=input.limit ∧
    (firstInput base input physical).value=input.value ∧ (firstInput base input physical).next=input.next at retained
  rw [retained.1,retained.2.1,retained.2.2.1,retained.2.2.2.1] at hs
  rw [hf] at hs
  exact hs

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedControlErase.outputInput base true retainedKey
    (firstInput base input physical) (first base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedControlErase.charge base false retainedKey input physical+
    WordHashCommonBackendOwnedControlErase.charge base true retainedKey
      (firstInput base input physical) (first base input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (old : State dataWidth×Nat)
    (ready : Ready dataWidth old.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth old.2
    (WordHashCommonBackendOwnedControlErase.run dataWidth base true retainedKey old.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (old : State dataWidth×Nat)
    (ready : Ready dataWidth old.1) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep old.1.current.control physical)
    (cache : Cache dataWidth old.1.current.control.bank.bank.backend) (owned : OwnedRep old.1 input)
    (prior : Nat) (bounded : old.2≤prior) :
    Rep (finish dataWidth base old ready hword).1.current.control
      (WordHashCommonBackendOwnedControlErase.reference base true retainedKey input physical) ∧
    Cache dataWidth (finish dataWidth base old ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base old ready hword).1
      (WordHashCommonBackendOwnedControlErase.outputInput base true retainedKey input physical) ∧
    (finish dataWidth base old ready hword).2≤prior+
      WordHashCommonBackendOwnedControlErase.charge base true retainedKey input physical := by
  have hs:=WordHashCommonBackendOwnedControlErase.run_correct_cost dataWidth base true retainedKey
    old.1 ready hword input physical h cache owned
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth old.2 prior
    (WordHashCommonBackendOwnedControlErase.run dataWidth base true retainedKey old.1 ready hword)
    (WordHashCommonBackendOwnedControlErase.outputInput base true retainedKey input physical)
    (WordHashCommonBackendOwnedControlErase.reference base true retainedKey input physical)
    (WordHashCommonBackendOwnedControlErase.charge base true retainedKey input physical) bounded hs

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth base (WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey state ready hword)
    (WordHashCommonBackendOwnedControlErase.run_ready dataWidth base false retainedKey state ready hword) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.current.control
      (WordHashPhysicalControl.eraseBoth base.val input.limit input.frame input.packet input.value physical).state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hf:=WordHashCommonBackendOwnedControlErase.run_correct_cost dataWidth base false retainedKey
    state ready hword input physical h cache owned
  have hs:=finish_correct_cost dataWidth base
    (WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey state ready hword)
    (WordHashCommonBackendOwnedControlErase.run_ready dataWidth base false retainedKey state ready hword)
    hword (firstInput base input physical) (first base input physical) hf.1 hf.2.1 hf.2.2.1
    (WordHashCommonBackendOwnedControlErase.charge base false retainedKey input physical) hf.2.2.2
  change Rep _ (reference base input physical) ∧ _ at hs
  rw [reference_exact] at hs
  exact hs

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalControl.eraseBoth base.val input.limit input.frame input.packet input.value physical).state,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEraseBoth
