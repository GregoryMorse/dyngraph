module
public import WordHashCommonBackendOwnedFrameInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCurrentFrameInput
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

inductive Action where
  | entered
  | metadata (lane : Bool)

def caller : Action→WordHashCommonFamily.Caller
  | .entered => .frameEntered
  | .metadata lane => .frameMetadata lane

def code : Action→WordHashResidentIR.Code
  | .entered => WordHashInteriorPreparation.enteredCode
  | .metadata lane => WordHashResidentLifecycle.metadataCode lane

theorem caller_code (action : Action) :
    WordHashCommonFamily.callerCode (caller action)=WordHashCallerIR.lift (code action) := by
  cases action <;> rfl

def context {width : Nat} : Action→WordHashPhysicalControl.State width→WordHashWordProgram.Context width
  | .entered,physical => WordHashPhysicalPreparation.reservationView physical.core
  | .metadata _,physical => ⟨physical.core.store.registers (.parameter .bits),
      physical.core.store.registers (.parameter .salt),word width 0,word width 0⟩

def contextOperand : Action→WordHashWordProgram.Meta→Operand
  | .entered,.start => .current (.register (.argument .capacity))
  | .entered,.capacity => .current (.register (.parameter .salt))
  | .entered,.initialized => .current (.register (.argument .initialized))
  | .entered,.live => .current (.register (.argument .live))
  | .metadata _,.start => .current (.register (.parameter .bits))
  | .metadata _,.capacity => .current (.register (.parameter .salt))
  | .metadata _,.initialized | .metadata _,.live => .current (.literal 0)

def plan (action : Action) : Source→Operand
  | .frame field => .current (.register (.frame .current field))
  | .packet .control => contextOperand action .start
  | .packet .fuel => contextOperand action .capacity
  | .packet .cursor => contextOperand action .initialized
  | .packet .query => contextOperand action .live
  | source => .stored source

def callInput {width : Nat} (action : Action) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : Input width :=
  let ctx:=context action physical
  {input with frame:=(WordHashFlatABI.view physical.core.store).frame, packet:={input.packet with pc:=ctx.start,fuel:=ctx.capacity,cursor:=ctx.initialized,query:=ctx.live}}

theorem plan_meaning (width : Nat) (action : Action) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (source : Source) :
    meaning (plan action source) input physical=WordHashCallerIngress.read (callInput action input physical) source := by
  cases source with
  | frame field => cases field <;> rfl
  | argument field => cases field <;> rfl
  | packet field => cases field <;> cases action <;> rfl

theorem load_input_agree (width : Nat) (action : Action) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (instruction : WordHashCallerIngress.Instruction)
    (member : instruction∈WordHashInteriorFrame.loadCode) :
    WordHashCallerIngress.read (callInput action input physical) instruction.2=
      WordHashCallerIngress.read (WordHashInteriorFrame.source (WordHashFlatABI.view physical.core.store).frame
        (context action physical) physical.core.store) instruction.2 := by
  unfold WordHashInteriorFrame.loadCode at member
  obtain ⟨location,locationMember,rfl⟩:=List.mem_map.mp member
  unfold WordHashInteriorFrame.locations at locationMember
  rcases List.mem_append.mp locationMember with frame|ctx
  · obtain ⟨field,_,rfl⟩:=List.mem_map.mp frame
    cases field <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctx
    rcases ctx with rfl|rfl|rfl|rfl <;> rfl

theorem ingress_exact (width : Nat) (action : Action) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalCaller.ingress (callInput action input physical) WordHashInteriorFrame.loadCode physical.core=
      WordHashPhysicalFrame.load (WordHashFlatABI.view physical.core.store).frame (context action physical) physical.core :=
  WordHashCommonBackendOwnedFrameInput.ingress_agree width _ _ _
    (load_input_agree width action input physical) physical.core

theorem input_refines (width : Nat) (action : Action) (state : State width)
    (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedInput.produce width (plan action) state).1.current.control physical ∧
    Cache width (WordHashCommonBackendOwnedInput.produce width (plan action) state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedInput.produce width (plan action) state).1 input ∧
    WordHashCommonBackendIngress.InputRep (WordHashCommonBackendOwnedInput.produce width (plan action) state).1.current.control.bank.bank
      (callInput action input physical) ∧
    (WordHashCommonBackendOwnedInput.produce width (plan action) state).2≤174 := by
  have result:=WordHashCommonBackendOwnedInput.initialized_values width (plan action) state input physical h cache owned
  refine ⟨result.1,result.2.1,result.2.2.1,?_,result.2.2.2.2⟩
  intro source
  exact (result.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget))
      (plan_meaning width action input physical source))

theorem load_code_length : WordHashInteriorFrame.loadCode.length=19 := rfl

end DynamicLexBFS.WordHashCommonBackendOwnedCurrentFrameInput
