module
public import WordHashCommonBackendOwnedTransferLoad
public import WordHashCommonBackendOwnedTransferAfterLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedTransfer
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedTransferLoad.run
  WordHashCommonBackendOwnedTransferAfterLoad.run WordHashPhysicalControl.dual

def loadedReference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedTransferLoad.reference base input physical

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  WordHashCommonBackendOwnedTransferAfterLoad.reference base input (loadedReference base input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base input physical=WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical := by
  unfold reference loadedReference
  rw [WordHashCommonBackendOwnedTransferLoad.reference_exact]
  unfold WordHashCommonBackendOwnedTransferAfterLoad.reference
    WordHashCommonBackendOwnedTransferAfterLoad.missing WordHashCommonBackendOwnedTransferAfterLoad.successReference
    WordHashPhysicalControl.transfer
  rfl

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedTransferAfterLoad.outputInput base input (loadedReference base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedTransferLoad.bound+
    WordHashCommonBackendOwnedTransferAfterLoad.charge base input (loadedReference base input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (loaded : State dataWidth×Nat)
    (ready : Ready dataWidth loaded.1) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.addResult dataWidth loaded.2
    (WordHashCommonBackendOwnedTransferAfterLoad.run dataWidth base loaded.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (loaded : State dataWidth×Nat)
    (ready : Ready dataWidth loaded.1) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep loaded.1.current.control physical)
    (cache : Cache dataWidth loaded.1.current.control.bank.bank.backend) (owned : OwnedRep loaded.1 input)
    (prior : Nat) (bounded : loaded.2≤prior) :
    Rep (finish dataWidth base loaded ready hword).1.1.current.control
      (WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).state ∧
    Cache dataWidth (finish dataWidth base loaded ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base loaded ready hword).1.1
      (WordHashCommonBackendOwnedTransferAfterLoad.outputInput base input physical) ∧
    (finish dataWidth base loaded ready hword).1.2=
      (WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).accepted ∧
    (finish dataWidth base loaded ready hword).2≤prior+
      WordHashCommonBackendOwnedTransferAfterLoad.charge base input physical := by
  have ht:=WordHashCommonBackendOwnedTransferAfterLoad.run_correct_cost dataWidth base loaded.1 ready hword input physical h cache owned
  exact WordHashCommonBackendOwnedDualResult.add_result_correct dataWidth loaded.2 prior
    (WordHashCommonBackendOwnedTransferAfterLoad.run dataWidth base loaded.1 ready hword)
    (WordHashCommonBackendOwnedTransferAfterLoad.outputInput base input physical)
    (WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).state
    (WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).accepted
    (WordHashCommonBackendOwnedTransferAfterLoad.charge base input physical) bounded ht

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth base (WordHashCommonBackendOwnedTransferLoad.run dataWidth state ready)
    (WordHashCommonBackendOwnedTransferLoad.run_ready dataWidth base state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    let expected:=WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical
    Rep (run dataWidth base state ready hword).1.1.current.control expected.state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=expected.accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hl:=WordHashCommonBackendOwnedTransferLoad.run_correct_cost dataWidth base state ready input physical h cache owned
  have hr:=WordHashCommonBackendOwnedTransferLoad.reference_exact dataWidth base input physical
  have readyRep : Rep (WordHashCommonBackendOwnedTransferLoad.run dataWidth state ready).1.current.control
      (loadedReference base input physical) := by
    rw [loadedReference,hr]
    exact hl.1
  have ht:=finish_correct_cost dataWidth base (WordHashCommonBackendOwnedTransferLoad.run dataWidth state ready)
    (WordHashCommonBackendOwnedTransferLoad.run_ready dataWidth base state ready) hword input
    (loadedReference base input physical) readyRep hl.2.1 hl.2.2.1 WordHashCommonBackendOwnedTransferLoad.bound hl.2.2.2
  change Rep _ (reference base input physical).state ∧ _ ∧ _ ∧ _=(reference base input physical).accepted ∧ _ at ht
  rw [reference_exact] at ht
  exact ht

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical).state,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedTransfer
