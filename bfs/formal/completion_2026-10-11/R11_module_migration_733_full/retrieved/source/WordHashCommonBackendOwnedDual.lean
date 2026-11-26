module
public import WordHashCommonBackendOwnedRawControlPut
public import WordHashCommonBackendOwnedDualAfterPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDual
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)

attribute [local irreducible] WordHashCommonBackendOwnedRawControlPut.run
  WordHashCommonBackendOwnedDualAfterPut.run WordHashPhysicalControl.put

def placed {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedRawControlPut.reference base true retainedKey retainedValue input physical

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  WordHashCommonBackendOwnedDualAfterPut.reference base input (placed base input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base input physical=WordHashPhysicalControl.dual base.val input.limit input.frame
      input.packet input.value input.next physical := by
  have hp:=WordHashCommonBackendOwnedRawControlPut.reference_exact dataWidth base true retainedKey retainedValue
    True.intro True.intro input physical
  unfold reference placed WordHashCommonBackendOwnedDualAfterPut.reference
  rw [hp,WordHashCommonBackendOwnedDualSuccess.reference_exact]
  unfold WordHashPhysicalControl.dual WordHashCommonBackendOwnedDualGuard.missing
  simp only [decide_eq_true_eq]
  rfl

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedDualAfterPut.outputInput base input (placed base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedRawControlPut.charge base true retainedKey retainedValue input physical+
    WordHashCommonBackendOwnedDualAfterPut.charge base input (placed base input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (inserted : State dataWidth×Nat)
    (ready : Ready dataWidth inserted.1) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.addResult dataWidth inserted.2
    (WordHashCommonBackendOwnedDualAfterPut.run dataWidth base inserted.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (inserted : State dataWidth×Nat)
    (ready : Ready dataWidth inserted.1) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep inserted.1.current.control physical)
    (cache : Cache dataWidth inserted.1.current.control.bank.bank.backend) (owned : OwnedRep inserted.1 input)
    (prior : Nat) (bounded : inserted.2≤prior) :
    Rep (finish dataWidth base inserted ready hword).1.1.current.control
      (WordHashCommonBackendOwnedDualAfterPut.reference base input physical).state ∧
    Cache dataWidth (finish dataWidth base inserted ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base inserted ready hword).1.1
      (WordHashCommonBackendOwnedDualAfterPut.outputInput base input physical) ∧
    (finish dataWidth base inserted ready hword).1.2=
      (WordHashCommonBackendOwnedDualAfterPut.reference base input physical).accepted ∧
    (finish dataWidth base inserted ready hword).2≤prior+
      WordHashCommonBackendOwnedDualAfterPut.charge base input physical := by
  have hc:=WordHashCommonBackendOwnedDualAfterPut.run_correct_cost dataWidth base inserted.1 ready hword input physical h cache owned
  exact WordHashCommonBackendOwnedDualResult.add_result_correct dataWidth inserted.2 prior
    (WordHashCommonBackendOwnedDualAfterPut.run dataWidth base inserted.1 ready hword)
    (WordHashCommonBackendOwnedDualAfterPut.outputInput base input physical)
    (WordHashCommonBackendOwnedDualAfterPut.reference base input physical).state
    (WordHashCommonBackendOwnedDualAfterPut.reference base input physical).accepted
    (WordHashCommonBackendOwnedDualAfterPut.charge base input physical) bounded hc

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth base
    (WordHashCommonBackendOwnedRawControlPut.run dataWidth base true retainedKey retainedValue state ready hword)
    (WordHashCommonBackendOwnedRawControlPut.run_ready dataWidth base true retainedKey retainedValue state ready hword) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.1.current.control
      (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=
      (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hp:=WordHashCommonBackendOwnedRawControlPut.run_correct_cost dataWidth base true retainedKey retainedValue
    state ready hword input physical h cache owned
  have hc:=finish_correct_cost dataWidth base
    (WordHashCommonBackendOwnedRawControlPut.run dataWidth base true retainedKey retainedValue state ready hword)
    (WordHashCommonBackendOwnedRawControlPut.run_ready dataWidth base true retainedKey retainedValue state ready hword)
    hword input (placed base input physical) hp.1 hp.2.1 hp.2.2.1
    (WordHashCommonBackendOwnedRawControlPut.charge base true retainedKey retainedValue input physical) hp.2.2.2
  change Rep _ (reference base input physical).state ∧ _ ∧ _ ∧ _=(reference base input physical).accepted ∧ _ at hc
  rw [reference_exact] at hc
  exact hc

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).state,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDual
