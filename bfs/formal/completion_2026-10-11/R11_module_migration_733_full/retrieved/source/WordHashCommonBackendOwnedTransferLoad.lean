module
public import WordHashCommonBackendOwnedLoadSetup
public import WordHashCommonBackendOwnedTransferWords

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedTransferLoad
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedRefresh.run WordHashCommonBackendOwnedLoadSetup.run
  WordHashCommonBackendOwnedTransferWords.profile WordHashPhysicalBank.setup WordHashPhysicalBank.refresh

def bodyReference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedTransferWords.reference base
    (WordHashCommonBackendOwnedLoadSetup.reference false input physical)

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  bodyReference base input (WordHashCommonBackendOwnedRefresh.reference false input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base input physical=
      let core:=WordHashPhysicalControl.load base.val input.limit input.frame input.packet physical
      {physical with core:=core} := by
  unfold reference bodyReference WordHashCommonBackendOwnedTransferWords.reference
    WordHashCommonBackendOwnedLoadSetup.reference
  rw [WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh]
  unfold WordHashPhysicalControl.load WordHashPhysicalControl.loadReady
  dsimp only
  have frame_eq:=WordHashCommonBackendOwnedEraseUnlink.refresh_frame dataWidth false input physical
  change (WordHashFlatABI.view (WordHashPhysicalBank.refresh input.frame false
    physical.oldHead physical.oldCount input.packet physical.core).store).frame=
      WordHashCommonBackendOwnedMaterialized.selectedFrame false input physical at frame_eq
  rw [frame_eq]
  rfl

def wordsBoundAt (allowance : Nat) : Nat := allowance+allowance

def bodyBoundAt (allowance : Nat) : Nat := WordHashCommonBackendOwnedLoadSetup.boundAt allowance+wordsBoundAt allowance

def refreshBoundAt (allowance : Nat) : Nat := 174+(474+allowance+allowance)

def boundAt (allowance : Nat) : Nat := refreshBoundAt allowance+bodyBoundAt allowance

def wordsBound : Nat := wordsBoundAt WordHashCommonROMNativeAllowanceValue.value
def bodyBound : Nat := bodyBoundAt WordHashCommonROMNativeAllowanceValue.value
def refreshBound : Nat := refreshBoundAt WordHashCommonROMNativeAllowanceValue.value
def bound : Nat := boundAt WordHashCommonROMNativeAllowanceValue.value

theorem bound_equalities (allowance : Nat) :
    wordsBoundAt allowance=allowance+allowance ∧
    bodyBoundAt allowance=WordHashCommonBackendOwnedLoadSetup.boundAt allowance+wordsBoundAt allowance ∧
    refreshBoundAt allowance=174+(474+allowance+allowance) ∧
    boundAt allowance=refreshBoundAt allowance+bodyBoundAt allowance := ⟨rfl,rfl,rfl,rfl⟩

def tail (dataWidth : Nat) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth prepared.2
    (WordHashCommonBackendOwnedTransferWords.profile dataWidth prepared.1)

theorem tail_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (cache : Cache dataWidth prepared.1.current.control.bank.bank.backend)
    (owned : OwnedRep prepared.1 input) (prior : Nat) (bounded : prepared.2≤prior) :
    Rep (tail dataWidth prepared).1.current.control (WordHashCommonBackendOwnedTransferWords.reference base physical) ∧
    Cache dataWidth (tail dataWidth prepared).1.current.control.bank.bank.backend ∧
    OwnedRep (tail dataWidth prepared).1 input ∧ (tail dataWidth prepared).2≤prior+wordsBound := by
  have hw:=WordHashCommonBackendOwnedTransferWords.profile_correct_cost dataWidth base prepared.1 input physical h cache owned
  have pair : WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance=WordHashCommonROMNativeAllowanceValue.value+WordHashCommonROMNativeAllowanceValue.value := by
    simpa only [Nat.zero_add] using WordHashCommonROMNativeAllowanceValue.linear_pair_eq 0
  have converted:=WordHashCommonBackendOwnedLoadSetup.bound_spec_congr pair hw
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth prepared.2 prior
    (WordHashCommonBackendOwnedTransferWords.profile dataWidth prepared.1) input
    (WordHashCommonBackendOwnedTransferWords.reference base physical) wordsBound bounded converted

def body (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) : State dataWidth×Nat :=
  tail dataWidth (WordHashCommonBackendOwnedLoadSetup.run dataWidth false state ready)

theorem body_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (body dataWidth state ready).1.current.control (bodyReference base input physical) ∧
    Cache dataWidth (body dataWidth state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (body dataWidth state ready).1 input ∧ (body dataWidth state ready).2≤bodyBound := by
  have hs:=WordHashCommonBackendOwnedLoadSetup.run_correct_cost dataWidth false state ready input physical h cache owned
  have completed:=tail_correct_cost dataWidth base (WordHashCommonBackendOwnedLoadSetup.run dataWidth false state ready) input
    (WordHashCommonBackendOwnedLoadSetup.reference false input physical) hs.1 hs.2.1 hs.2.2.1
    WordHashCommonBackendOwnedLoadSetup.bound hs.2.2.2
  exact WordHashCommonBackendOwnedLoadSetup.bound_spec_congr
    (bound_equalities WordHashCommonROMNativeAllowanceValue.value).2.1.symm completed

def finish (dataWidth : Nat) (refreshed : State dataWidth×Nat) (ready : Ready dataWidth refreshed.1) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth refreshed.2 (body dataWidth refreshed.1 ready)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (refreshed : State dataWidth×Nat)
    (ready : Ready dataWidth refreshed.1) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep refreshed.1.current.control physical) (cache : Cache dataWidth refreshed.1.current.control.bank.bank.backend)
    (owned : OwnedRep refreshed.1 input) (prior : Nat) (bounded : refreshed.2≤prior) :
    Rep (finish dataWidth refreshed ready).1.current.control (bodyReference base input physical) ∧
    Cache dataWidth (finish dataWidth refreshed ready).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth refreshed ready).1 input ∧ (finish dataWidth refreshed ready).2≤prior+bodyBound := by
  have hb:=body_correct_cost dataWidth base refreshed.1 ready input physical h cache owned
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth refreshed.2 prior
    (body dataWidth refreshed.1 ready) input (bodyReference base input physical) bodyBound bounded hb

def run (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) : State dataWidth×Nat :=
  finish dataWidth (WordHashCommonBackendOwnedRefresh.run dataWidth false state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth false state ready)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    let core:=WordHashPhysicalControl.load base.val input.limit input.frame input.packet physical
    let after : WordHashPhysicalControl.State dataWidth:={physical with core:=core}
    Rep (run dataWidth state ready).1.current.control after ∧
    Cache dataWidth (run dataWidth state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state ready).1 input ∧ (run dataWidth state ready).2≤bound := by
  have hr:=WordHashCommonBackendOwnedRefresh.run_correct_cost dataWidth false state ready input physical h cache owned
  have ht:=finish_correct_cost dataWidth base (WordHashCommonBackendOwnedRefresh.run dataWidth false state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth false state ready) input
    (WordHashCommonBackendOwnedRefresh.reference false input physical) hr.1 hr.2.1 hr.2.2.1 refreshBound
    (WordHashCommonBackendOwnedLoadSetup.bound_le_congr
      (congrArg (fun amount : Nat => 174+amount) (WordHashCommonROMNativeAllowanceValue.linear_pair_eq 474)) hr.2.2.2)
  change Rep _ (reference base input physical) ∧ _ at ht
  rw [reference_exact] at ht
  exact WordHashCommonBackendOwnedLoadSetup.bound_spec_congr
    (bound_equalities WordHashCommonROMNativeAllowanceValue.value).2.2.2.symm ht

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,input,{physical with core:=WordHashPhysicalControl.load base.val input.limit input.frame input.packet physical},hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedTransferLoad
