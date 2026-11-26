module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMaterialized
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

attribute [local irreducible] WordHashCommonBackendOwnedInput.produce

def framePlan (destination : Bool) (field : WordHashFrameReadProgram.Field) : Operand :=
  if destination then
    match field with
    | .otherHead => .counter (headCounter true)
    | .otherCount => .counter (liveCounter true)
    | _ => .stored (.frame field)
  else
    match field with
    | .head => .counter (headCounter false)
    | .count => .counter (liveCounter false)
    | _ => .stored (.frame field)

def selectedFrame {dataWidth : Nat} (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashFlatControl.Frame dataWidth :=
  WordHashFrameCounters.update input.frame destination
    ⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩

theorem frame_plan_meaning (dataWidth : Nat) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (field : WordHashFrameReadProgram.Field) :
    meaning (framePlan destination field) input physical=
      WordHashFrameReadProgram.get (selectedFrame destination input physical) field := by
  cases destination <;> cases field <;> rfl

def plan (destination : Bool) (fuel argument next limit : Operand) : Source→Operand
  | .frame field => framePlan destination field
  | .packet field => .stored (.packet field)
  | .argument .start => fuel
  | .argument .capacity => argument
  | .argument .initialized => next
  | .argument .live => limit

def callInput {dataWidth : Nat} (destination : Bool) (fuel argument next limit : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashMaterializedSetup.source (meaning limit input physical) (selectedFrame destination input physical)
    physical.core.store.heap input.packet (meaning fuel input physical)
    (meaning argument input physical) (meaning next input physical)

theorem plan_meaning (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (source : Source) :
    meaning (plan destination fuel argument next limit source) input physical=
      WordHashCallerIngress.read (callInput destination fuel argument next limit input physical) source := by
  cases source with
  | frame field => exact frame_plan_meaning dataWidth destination input physical field
  | packet field => rfl
  | argument field => cases field <;> rfl

theorem prepare_refines (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand)
    (state : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    let prepared:=WordHashCommonBackendOwnedInput.produce dataWidth (plan destination fuel argument next limit) state
    Rep prepared.1.current.control physical ∧ Cache dataWidth prepared.1.current.control.bank.bank.backend ∧
    OwnedRep prepared.1 input ∧ WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (callInput destination fuel argument next limit input physical) ∧ prepared.2≤174 := by
  have hp:=WordHashCommonBackendOwnedInput.initialized_values dataWidth
    (plan destination fuel argument next limit) state input physical h cache owned
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2⟩
  intro source
  exact (hp.2.2.2.1 source).trans (congrArg
    (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
    (plan_meaning dataWidth destination fuel argument next limit input physical source))

theorem prepare_bank_ready (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) :
    WordHashCommonBackendBankState.Ready dataWidth
      (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination fuel argument next limit) state).1.current.control.bank.bank := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=prepare_refines dataWidth destination fuel argument next limit state input physical h cache owned
  exact ⟨hp.2.1,physical.core,callInput destination fuel argument next limit input physical,hp.1.1,hp.2.2.2.1⟩

def unlinkPlan (destination : Bool) (key : Operand) : Source→Operand :=
  plan destination (.counter (liveCounter destination)) key (.current (.literal 0)) (.stored (.argument .live))

theorem unlink_input (dataWidth : Nat) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    callInput destination (.counter (liveCounter destination)) key (.current (.literal 0)) (.stored (.argument .live)) input physical=
      WordHashMaterializedSetup.source input.limit (selectedFrame destination input physical) physical.core.store.heap
        input.packet (WordHashControlFrames.live (selectedFrame destination input physical) destination)
        (meaning key input physical) (word dataWidth 0) := by
  cases destination <;> rfl

end DynamicLexBFS.WordHashCommonBackendOwnedMaterialized
