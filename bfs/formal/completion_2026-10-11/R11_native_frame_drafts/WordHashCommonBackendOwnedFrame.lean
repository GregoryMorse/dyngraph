import WordHashCommonBackendOwnedFrameInput
import WordHashCommonBackendOwnedRefresh
import WordHashCommonROMNativeAllowanceValue
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrame
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedFrameInput (Action plan context code caller callInput)

attribute [local irreducible] WordHashCommonBackendOwnedInput.produce
  WordHashCommonBackendIngress.profile WordHashCommonBackendMachine.execute
  WordHashCommonROMNativeCall.allowance
  WordHashPhysicalCaller.raw WordHashPhysicalFrame.load

def reference {dataWidth : Nat} (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=(WordHashPhysicalFrame.raw (context action physical) (code action) input.frame physical.core).core}

theorem reference_raw (dataWidth : Nat) (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference action input physical=
      {physical with core:=(WordHashPhysicalCaller.raw (WordHashCallerIR.lift (code action))
        (WordHashPhysicalFrame.load input.frame (context action physical) physical.core))} := rfl

def finish (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  let entered:=WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
  let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (caller action))) entered.1.backend
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 ({entered.1 with backend:=changed.1},changed.2)
  (adapted.1,prepared.2+entered.2+adapted.2)

def bound : Nat := 174+114+WordHashCommonROMNativeCall.allowance

theorem finish_correct_cost (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (cache : Cache dataWidth prepared.1.current.control.bank.bank.backend)
    (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank (callInput action input physical))
    (prior : Nat) (bounded : prepared.2≤prior) :
    Rep (finish dataWidth action prepared).1.current.control (reference action input physical) ∧
    Cache dataWidth (finish dataWidth action prepared).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth action prepared).1 input ∧
    (finish dataWidth action prepared).2≤prior+114+WordHashCommonROMNativeCall.allowance := by
  have he:=WordHashCommonBackendIngress.run_correct_cost dataWidth WordHashInteriorFrame.loadCode
    prepared.1.current.control.bank.bank (callInput action input physical) physical.core h.1 cache hi
  rw [WordHashCommonBackendIngress.run_eq_profile] at he
  have hc:=WordHashCommonBackendCaller.caller_refines dataWidth (caller action)
    (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend
    (WordHashPhysicalCaller.ingress (callInput action input physical) WordHashInteriorFrame.loadCode physical.core) he.1 he.2.1
  have core:=hc.1
  rw [WordHashCommonBackendOwnedFrameInput.caller_code,WordHashCommonBackendOwnedFrameInput.ingress_exact] at core
  have hr:=WordHashCommonBackendOwnedRefresh.with_ingress_rep dataWidth prepared.1
    ({(WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1
      with backend:=(WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend).1},0)
    physical (WordHashPhysicalCaller.raw (WordHashCallerIR.lift (code action))
      (WordHashPhysicalFrame.load input.frame (context action physical) physical.core)) h core
  have stateCorrect : Rep (finish dataWidth action prepared).1.current.control (reference action input physical) := by
    rw [reference_raw]
    exact hr
  refine ⟨stateCorrect,hc.2.1,owned,?_⟩
  have count:=he.2.2.2
  rw [WordHashCommonBackendOwnedFrameInput.load_code_length] at count
  have countExact : (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode
      prepared.1.current.control.bank.bank).2≤114 := count
  have nativeBound:=Nat.le_trans hc.2.2 (Nat.le_of_eq WordHashCommonROMNativeAllowanceValue.value_eq.symm)
  have literalBound : (finish dataWidth action prepared).2≤prior+114+WordHashCommonROMNativeAllowanceValue.value :=
    Nat.add_le_add (Nat.add_le_add bounded countExact) nativeBound
  have chargeEq : prior+114+WordHashCommonROMNativeAllowanceValue.value=
      prior+114+WordHashCommonROMNativeCall.allowance :=
    congrArg (fun amount : Nat=>prior+114+amount) WordHashCommonROMNativeAllowanceValue.value_eq
  exact Nat.le_trans literalBound (Nat.le_of_eq chargeEq)

def run (dataWidth : Nat) (action : Action) (state : State dataWidth) : State dataWidth×Nat :=
  finish dataWidth action (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state)

theorem run_correct_cost (dataWidth : Nat) (action : Action) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth action state).1.current.control (reference action input physical) ∧
    Cache dataWidth (run dataWidth action state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth action state).1 input ∧
    (run dataWidth action state).2≤bound := by
  have hp:=WordHashCommonBackendOwnedFrameInput.input_refines dataWidth action state input physical h cache owned
  exact finish_correct_cost dataWidth action (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state)
    input physical hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 174 hp.2.2.2.2

theorem normalize_exact (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference .normalize input physical).core=(WordHashPhysicalFrame.normalize input.frame physical.core).core := rfl

theorem single_exact (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference .single input physical).core=(WordHashPhysicalFrame.single input.frame physical.oldHead physical.oldCount physical.core).core := rfl

theorem dual_exact (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference .dual input physical).core=
      (WordHashPhysicalFrame.dual input.frame physical.oldHead physical.oldCount physical.newHead physical.newCount physical.core).core := rfl

theorem run_ready (dataWidth : Nat) (action : Action) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth action state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth action state input physical h cache owned
  exact ⟨hp.2.1,input,reference action input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFrame
