module
public import WordHashCommonBackendOwnedRawPut
public import WordHashCommonROMNativeAllowanceValue

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedLoadSetup
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendBankLiveFront.front

def reference {dataWidth : Nat} (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let frame:=selectedFrame destination input physical
  let core:=WordHashPhysicalBank.setup input.limit frame destination input.packet
    (WordHashControlFrames.live frame destination) (word dataWidth 0) (word dataWidth 0) physical.core
  {physical with core:=core}

def bodyBoundAt (allowance : Nat) : Nat := 474+allowance+allowance

def boundAt (allowance : Nat) : Nat := 174+bodyBoundAt allowance

def bodyBound : Nat := bodyBoundAt WordHashCommonROMNativeAllowanceValue.value
def bound : Nat := boundAt WordHashCommonROMNativeAllowanceValue.value

theorem bound_equalities (allowance : Nat) :
    bodyBoundAt allowance=474+allowance+allowance ∧
    boundAt allowance=174+bodyBoundAt allowance := ⟨rfl,rfl⟩

theorem bound_le_congr {observed before after : Nat} (equal : before=after)
    (correct : observed≤before) : observed≤after := by
  cases equal
  exact correct

theorem bound_spec_congr {P Q R : Prop} {observed before after : Nat} (equal : before=after)
    (correct : P ∧ Q ∧ R ∧ observed≤before) : P ∧ Q ∧ R ∧ observed≤after := by
  cases equal
  exact correct

def finish (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank) : State dataWidth×Nat :=
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  WordHashCommonBackendOwnedRawPut.finish dataWidth prepared (WordHashCommonBackendBankLiveFront.front dataWidth destination false live)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (WordHashCommonBackendOwnedMaterialized.callInput destination
        (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) (.current (.literal 0))
        (.current (.literal 0)) (.stored (.argument .live)) input physical))
    (prior : Nat) (bounded : prepared.2≤prior) :
    Rep (finish dataWidth destination prepared ready).1.current.control (reference destination input physical) ∧
    Cache dataWidth (finish dataWidth destination prepared ready).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth destination prepared ready).1 input ∧
    (finish dataWidth destination prepared ready).2≤prior+bodyBound := by
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at hi
  have hp:=WordHashCommonBackendBankLiveFront.front_refines dataWidth destination false live
    (WordHashMaterializedSetup.source input.limit (selectedFrame destination input physical) physical.core.store.heap
      input.packet (WordHashControlFrames.live (selectedFrame destination input physical) destination)
      (word dataWidth 0) (word dataWidth 0)) physical.core h.1 hi
  exact WordHashCommonBackendOwnedRawPut.finish_correct_cost dataWidth prepared
    (WordHashCommonBackendBankLiveFront.front dataWidth destination false live) input physical
    (reference destination input physical).core h owned hp.1 prior bodyBound bounded
    (bound_le_congr (WordHashCommonROMNativeAllowanceValue.linear_pair_eq 474) hp.2)

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) : State dataWidth×Nat :=
  finish dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth
      (WordHashCommonBackendOwnedMaterialized.unlinkPlan destination (.current (.literal 0))) state)
    (WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination
      (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) (.current (.literal 0))
      (.current (.literal 0)) (.stored (.argument .live)) state ready)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth destination state ready).1.current.control (reference destination input physical) ∧
    Cache dataWidth (run dataWidth destination state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination state ready).1 input ∧ (run dataWidth destination state ready).2≤bound := by
  have hp:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination
    (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) (.current (.literal 0))
    (.current (.literal 0)) (.stored (.argument .live)) state input physical h cache owned
  have finished:=finish_correct_cost dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth
      (WordHashCommonBackendOwnedMaterialized.unlinkPlan destination (.current (.literal 0))) state)
    (WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination
      (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) (.current (.literal 0))
      (.current (.literal 0)) (.stored (.argument .live)) state ready)
    input physical hp.1 hp.2.2.1 hp.2.2.2.1 174 hp.2.2.2.2
  exact bound_spec_congr (bound_equalities WordHashCommonROMNativeAllowanceValue.value).2.symm finished

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth destination state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,input,reference destination input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedLoadSetup
