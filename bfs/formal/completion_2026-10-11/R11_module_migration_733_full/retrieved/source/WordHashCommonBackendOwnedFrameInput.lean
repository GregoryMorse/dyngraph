module
public import WordHashCommonBackendOwnedInput
public import WordHashCommonBackendCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrameInput
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

inductive Action where
  | normalize | single | dual

def caller : Action → WordHashCommonFamily.Caller
  | .normalize => .frameNormalize
  | .single => .frameCounter false
  | .dual => .frameDual

def code : Action → WordHashResidentIR.Code
  | .normalize => WordHashResidentLifecycle.normalizeCode
  | .single => WordHashResidentLifecycle.counterCode false
  | .dual => WordHashABIResidentCore.dualCode

theorem caller_code (action : Action) :
    WordHashCommonFamily.callerCode (caller action)=WordHashCallerIR.lift (code action) := by
  cases action <;> rfl

def context {dataWidth : Nat} : Action → WordHashPhysicalControl.State dataWidth → WordHashWordProgram.Context dataWidth
  | .normalize,_ => ⟨word dataWidth 0,word dataWidth 0,word dataWidth 0,word dataWidth 0⟩
  | .single,physical => ⟨physical.oldHead,physical.oldCount,word dataWidth 0,word dataWidth 0⟩
  | .dual,physical => ⟨physical.oldHead,physical.oldCount,physical.newHead,physical.newCount⟩

def contextOperand : Action → WordHashWordProgram.Meta → Operand
  | .normalize,_ => .current (.literal 0)
  | .single,.start => .counter .oldHead
  | .single,.capacity => .counter .oldCount
  | .single,.initialized => .current (.literal 0)
  | .single,.live => .current (.literal 0)
  | .dual,.start => .counter .oldHead
  | .dual,.capacity => .counter .oldCount
  | .dual,.initialized => .counter .newHead
  | .dual,.live => .counter .newCount

def plan (action : Action) : Source → Operand
  | .packet .control => contextOperand action .start
  | .packet .fuel => contextOperand action .capacity
  | .packet .cursor => contextOperand action .initialized
  | .packet .query => contextOperand action .live
  | source => .stored source

def callInput {dataWidth : Nat} (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  let ctx:=context action physical
  {input with packet:={input.packet with pc:=ctx.start,fuel:=ctx.capacity,cursor:=ctx.initialized,query:=ctx.live}}

theorem plan_meaning (dataWidth : Nat) (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (source : Source) :
    meaning (plan action source) input physical=WordHashCallerIngress.read (callInput action input physical) source := by
  cases source with
  | frame field => rfl
  | argument field => cases field <;> rfl
  | packet field => cases field <;> cases action <;> rfl

theorem run_agree (dataWidth : Nat) (left right : Input dataWidth)
    (moves : List WordHashCallerIngress.Instruction)
    (agree : ∀ instruction∈moves,WordHashCallerIngress.read left instruction.2=WordHashCallerIngress.read right instruction.2)
    (store : WordHashFlatCaller.Store dataWidth) :
    WordHashCallerIngress.run left moves store=WordHashCallerIngress.run right moves store := by
  induction moves generalizing store with
  | nil => rfl
  | cons first rest ih =>
    simp only [WordHashCallerIngress.run]
    rw [agree first List.mem_cons_self]
    exact ih (fun instruction member=>agree instruction (List.mem_cons_of_mem _ member)) _

theorem ingress_agree (dataWidth : Nat) (left right : Input dataWidth)
    (moves : List WordHashCallerIngress.Instruction)
    (agree : ∀ instruction∈moves,WordHashCallerIngress.read left instruction.2=WordHashCallerIngress.read right instruction.2)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalCaller.ingress left moves physical=WordHashPhysicalCaller.ingress right moves physical :=
  congrArg (fun store=>{physical with store:=store}) (run_agree dataWidth left right moves agree physical.store)

theorem load_input_agree (dataWidth : Nat) (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (instruction : WordHashCallerIngress.Instruction)
    (member : instruction∈WordHashInteriorFrame.loadCode) :
    WordHashCallerIngress.read (callInput action input physical) instruction.2=
      WordHashCallerIngress.read (WordHashInteriorFrame.source input.frame (context action physical) physical.core.store) instruction.2 := by
  unfold WordHashInteriorFrame.loadCode at member
  obtain ⟨location,locationMember,rfl⟩:=List.mem_map.mp member
  unfold WordHashInteriorFrame.locations at locationMember
  rcases List.mem_append.mp locationMember with frame|ctx
  · obtain ⟨field,_,rfl⟩:=List.mem_map.mp frame
    cases field <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctx
    rcases ctx with rfl|rfl|rfl|rfl <;> rfl

theorem ingress_exact (dataWidth : Nat) (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalCaller.ingress (callInput action input physical) WordHashInteriorFrame.loadCode physical.core=
      WordHashPhysicalFrame.load input.frame (context action physical) physical.core :=
  ingress_agree dataWidth _ _ _ (load_input_agree dataWidth action input physical) physical.core

theorem input_refines (dataWidth : Nat) (action : Action) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state).1.current.control physical ∧
    Cache dataWidth (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state).1 input ∧
    WordHashCommonBackendIngress.InputRep (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state).1.current.control.bank.bank
      (callInput action input physical) ∧
    (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state).2≤174 := by
  have hp:=WordHashCommonBackendOwnedInput.initialized_values dataWidth (plan action) state input physical h cache owned
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2⟩
  intro source
  exact (hp.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (plan_meaning dataWidth action input physical source))

theorem load_code_length : WordHashInteriorFrame.loadCode.length=19 := rfl

end DynamicLexBFS.WordHashCommonBackendOwnedFrameInput
