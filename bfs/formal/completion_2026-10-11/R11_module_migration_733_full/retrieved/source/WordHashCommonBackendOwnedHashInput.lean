module
public import WordHashCommonBackendOwnedMaterialized

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedHashInput
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedInput.produce

def fuel (destination : Bool) : Operand :=
  .stored (.frame (if destination then .otherCount else .count))

def plan (destination : Bool) (key : Operand) : Source→Operand
  | .frame field => .stored (.frame field)
  | .packet field => .stored (.packet field)
  | .argument .start => fuel destination
  | .argument .capacity => key
  | .argument .initialized => .current (.literal 0)
  | .argument .live => .stored (.argument .live)

def callInput {dataWidth : Nat} (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashMaterializedSetup.source input.limit input.frame physical.core.store.heap input.packet
    (WordHashControlFrames.live input.frame destination) (meaning key input physical) (word dataWidth 0)

theorem fuel_meaning (dataWidth : Nat) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    meaning (fuel destination) input physical=WordHashControlFrames.live input.frame destination := by
  cases destination <;> rfl

theorem plan_meaning (dataWidth : Nat) (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (source : Source) :
    meaning (plan destination key source) input physical=WordHashCallerIngress.read (callInput destination key input physical) source := by
  cases source with
  | frame field => rfl
  | packet field => rfl
  | argument field =>
    cases field with
    | start => exact fuel_meaning dataWidth destination input physical
    | capacity => rfl
    | initialized => rfl
    | live => rfl

theorem prepare_refines (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    let prepared:=WordHashCommonBackendOwnedInput.produce dataWidth (plan destination key) state
    Rep prepared.1.current.control physical ∧ Cache dataWidth prepared.1.current.control.bank.bank.backend ∧
    OwnedRep prepared.1 input ∧ WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (callInput destination key input physical) ∧ prepared.2≤174 := by
  have hp:=WordHashCommonBackendOwnedInput.initialized_values dataWidth (plan destination key) state input physical h cache owned
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2⟩
  intro source
  exact (hp.2.2.2.1 source).trans (congrArg
    (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
    (plan_meaning dataWidth destination key input physical source))

theorem prepare_ready (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) :
    WordHashCommonBackendBankState.Ready dataWidth
      (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination key) state).1.current.control.bank.bank := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=prepare_refines dataWidth destination key state input physical h cache owned
  exact ⟨hp.2.1,physical.core,callInput destination key input physical,hp.1.1,hp.2.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedHashInput
