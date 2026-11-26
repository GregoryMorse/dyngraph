module
public import WordHashErasedMachineABI
public import WordHashErasedPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerIR
open WordHashLookupPacket WordHashFlatControl
open WordHashFrameReadProgram (Field)
open WordHashWordProgram (Context Meta)
open WordHashMachineABI (Parameter)
inductive Bank where
  | current | saved | returned
structure State (width : Nat) where
  active : WordHashMachineABI.Machine width
  arguments : Context width
  saved : Frame width
  savedPacket : Packet width
  returned : Frame width
inductive Location where
  | frame (bank : Bank) (field : Field)
  | packet (saved : Bool) (field : WordHashScalarLanguage.Reg)
  | argument (field : Meta)
  | input (field : Meta)
  | context (field : Meta)
  | parameter (field : Parameter)
def get {width : Nat} (state : State width) : Location → Word width
  | .frame .current field => WordHashFrameReadProgram.get state.active.frame field
  | .frame .saved field => WordHashFrameReadProgram.get state.saved field
  | .frame .returned field => WordHashFrameReadProgram.get state.returned field
  | .packet saved field => WordHashScalarLanguage.get (if saved then state.savedPacket else state.active.packet) field
  | .argument field => WordHashWordProgram.contextGet state.arguments field
  | .input field => WordHashWordProgram.contextGet state.active.inputs field
  | .context field => WordHashWordProgram.contextGet state.active.context field
  | .parameter field => WordHashMachineABI.parameterGet state.active.parameters field
def put {width : Nat} (state : State width) (location : Location) (value : Word width) : State width :=
  match location with
  | .frame .current field => {state with active:={state.active with frame:=WordHashFrameReadProgram.put state.active.frame field value}}
  | .frame .saved field => {state with saved:=WordHashFrameReadProgram.put state.saved field value}
  | .frame .returned field => {state with returned:=WordHashFrameReadProgram.put state.returned field value}
  | .packet saved field => if saved then {state with savedPacket:=WordHashScalarLanguage.put state.savedPacket field value}
      else {state with active:={state.active with packet:=WordHashScalarLanguage.put state.active.packet field value}}
  | .argument field => {state with arguments:=WordHashMachineABI.contextPut state.arguments field value}
  | .input field => {state with active:={state.active with inputs:=WordHashMachineABI.contextPut state.active.inputs field value}}
  | .context field => {state with active:={state.active with context:=WordHashMachineABI.contextPut state.active.context field value}}
  | .parameter field => {state with active:={state.active with parameters:=WordHashMachineABI.parameterPut state.active.parameters field value}}
inductive Expr where
  | literal (value : Nat)
  | read (location : Location)
def evaluate {width : Nat} (state : State width) : Expr → Word width
  | .literal value => word width value
  | .read location => get state location
inductive Test where
  | equal (left right : Expr)
  | less (left right : Expr)
def test {width : Nat} (state : State width) : Test → Bool
  | .equal left right => decide ((evaluate state left).val=(evaluate state right).val)
  | .less left right => decide ((evaluate state left).val<(evaluate state right).val)
inductive Code where
  | skip
  | assign (location : Location) (expr : Expr)
  | sequence (first second : Code)
  | branch (condition : Test) (yes no : Code)
def run {width : Nat} : Code → State width → State width
  | .skip,state => state
  | .assign location expr,state => put state location (evaluate state expr)
  | .sequence first second,state => run second (run first state)
  | .branch condition yes no,state => if test state condition then run yes state else run no state
def charged {width : Nat} : Code → State width → State width × Nat
  | .skip,state => (state,1)
  | .assign location expr,state => (put state location (evaluate state expr),2)
  | .sequence first second,state =>
    let before:=charged first state
    let after:=charged second before.1
    (after.1,before.2+after.2+1)
  | .branch condition yes no,state =>
    let selected:=if test state condition then charged yes state else charged no state
    (selected.1,selected.2+4)
theorem run_erasure {width : Nat} (code : Code) (state : State width) : run code state=(charged code state).1 := by
  induction code generalizing state with
  | skip | assign => rfl
  | sequence first second ihf ihs => simp only [run,charged,ihf,ihs]
  | branch condition yes no ihy ihn => simp only [run,charged];split <;> simp only [ihy,ihn]
def bound : Code → Nat
  | .skip => 1
  | .assign _ _ => 2
  | .sequence first second => bound first+bound second+1
  | .branch _ yes no => max (bound yes) (bound no)+4
theorem work_bound {width : Nat} (code : Code) (state : State width) : (charged code state).2≤bound code := by
  induction code generalizing state with
  | skip | assign => exact Nat.le_refl _
  | sequence first second ihf ihs => have h:=ihf state;have h':=ihs (charged first state).1;simp only [charged,bound];omega
  | branch condition yes no ihy ihn => have h:=ihy state;have h':=ihn state;simp only [charged,bound];split <;> omega
def block : List Code → Code
  | [] => .skip
  | head::tail => .sequence head (block tail)
def fields : List Field := [.tag,.source,.destination,.oldCapacity,.newCapacity,.firstReserved,.secondReserved,
  .head,.count,.otherHead,.otherCount,.firstBits,.firstSalt,.secondBits,.secondSalt]
def registers : List WordHashScalarLanguage.Reg := [.control,.fuel,.cursor,.query,.nodeTag,.key,.value,.next,.answerTag,.answer]
def frameCopy (source destination : Bank) : List Code := fields.map (fun field=>.assign (.frame destination field) (.read (.frame source field)))
def packetCopy (source destination : Bool) : List Code := registers.map (fun field=>.assign (.packet destination field) (.read (.packet source field)))
def saveCode : Code := block (frameCopy .current .saved ++ packetCopy false true)
def restoreCode : Code := block (frameCopy .saved .current ++ packetCopy true false)
def returnCode : Code := block (frameCopy .returned .current)
def restorePacketCode : Code := block (packetCopy true false)
def commitCode : Code := .sequence returnCode restorePacketCode
def argumentCode : Code := block ([.start,.capacity,.initialized,.live].map (fun field=>.assign (.input field) (.read (.argument field))))
def clearContextCode : Code := block ([.start,.capacity,.initialized,.live].map (fun field=>.assign (.context field) (.literal 0)))
theorem save_output {width : Nat} (state : State width) :
    run saveCode state={state with saved:=state.active.frame,savedPacket:=state.active.packet} := by
  rcases state with ⟨⟨inputs,context,parameters,packet,frame,heap⟩,arguments,saved,savedPacket,returned⟩
  cases frame;cases packet;cases saved;cases savedPacket;cases returned
  rfl
theorem restore_output {width : Nat} (state : State width) :
    run restoreCode state={state with active:={state.active with frame:=state.saved,packet:=state.savedPacket}} := by
  rcases state with ⟨⟨inputs,context,parameters,packet,frame,heap⟩,arguments,saved,savedPacket,returned⟩
  cases frame;cases packet;cases saved;cases savedPacket;cases returned
  rfl
theorem commit_output {width : Nat} (state : State width) :
    run commitCode state={state with active:={state.active with frame:=state.returned,packet:=state.savedPacket}} := by
  rcases state with ⟨⟨inputs,context,parameters,packet,frame,heap⟩,arguments,saved,savedPacket,returned⟩
  cases frame;cases packet;cases saved;cases savedPacket;cases returned
  rfl
theorem return_output {width : Nat} (state : State width) :
    run returnCode state={state with active:={state.active with frame:=state.returned}} := by
  rcases state with ⟨⟨inputs,context,parameters,packet,frame,heap⟩,arguments,saved,savedPacket,returned⟩
  cases frame;cases returned
  rfl
theorem return_bound : bound returnCode=46 := rfl
theorem argument_output {width : Nat} (state : State width) :
    run argumentCode state={state with active:={state.active with inputs:=state.arguments}} := by rfl
theorem context_output {width : Nat} (state : State width) :
    run clearContextCode state={state with active:={state.active with context:=WordHashResidentPreparation.emptyContext width}} := by rfl
theorem transport_bounds : bound saveCode=76 ∧ bound restoreCode=76 ∧ bound commitCode=78 ∧ bound argumentCode=13 ∧ bound clearContextCode=13 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
def liftExpr : WordHashResidentIR.Expr → Expr
  | .literal value => .literal value
  | .field field => .read (.frame .current field)
  | .metadata field => .read (.context field)
def liftTest : WordHashResidentIR.Test → Test
  | .equal left right => .equal (liftExpr left) (liftExpr right)
  | .less left right => .less (liftExpr left) (liftExpr right)
def lift : WordHashResidentIR.Code → Code
  | .skip => .skip
  | .assign field expr => .assign (.frame .current field) (liftExpr expr)
  | .sequence first second => .sequence (lift first) (lift second)
  | .branch condition yes no => .branch (liftTest condition) (lift yes) (lift no)
theorem expression_lift {width : Nat} (expr : WordHashResidentIR.Expr) (state : State width) :
    evaluate state (liftExpr expr)=WordHashErasedResidentIR.evaluate state.active.context state.active.frame expr := by cases expr <;> rfl
theorem test_lift {width : Nat} (condition : WordHashResidentIR.Test) (state : State width) :
    test state (liftTest condition)=WordHashErasedResidentIR.test state.active.context state.active.frame condition := by
  cases condition <;> simp only [test,liftTest,WordHashErasedResidentIR.test,expression_lift]
theorem run_lift {width : Nat} (code : WordHashResidentIR.Code) (state : State width) :
    run (lift code) state={state with active:={state.active with frame:=WordHashErasedResidentIR.run state.active.context code state.active.frame}} := by
  induction code generalizing state with
  | skip => rfl
  | assign => simp only [lift,run,expression_lift];rfl
  | sequence first second ihf ihs => simp only [lift,run,ihf,ihs,WordHashErasedResidentIR.run]
  | branch condition yes no ihy ihn =>
    simp only [lift,run,test_lift,WordHashErasedResidentIR.run]
    split <;> simp only [ihy,ihn]
theorem bound_lift (code : WordHashResidentIR.Code) : bound (lift code)=WordHashResidentIR.bound code := by
  induction code <;> simp only [lift,bound,WordHashResidentIR.bound, *]
def normalizeCode : Code := .sequence clearContextCode (lift WordHashResidentLifecycle.normalizeCode)
theorem normalize_output {width : Nat} (state : State width) :
    run normalizeCode state={state with active:={state.active with context:=WordHashResidentPreparation.emptyContext width, frame:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode state.active.frame}} := by
  simp only [normalizeCode,run,context_output,run_lift]
theorem normalize_bound : bound normalizeCode=48 := by rw [normalizeCode,bound,transport_bounds.2.2.2.2,bound_lift];rfl
end DynamicLexBFS.WordHashCallerIR
