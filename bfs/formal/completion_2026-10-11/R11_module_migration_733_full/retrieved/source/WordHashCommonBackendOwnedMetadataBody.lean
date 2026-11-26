module
public import WordHashCommonBackendOwnedMetadataInput
public import WordHashCommonBackendOwnedFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMetadataBody
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMetadataInput (plan context callInput)

def reference {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width :=
  {physical with core:=(WordHashPhysicalFrame.raw (context params) (WordHashResidentLifecycle.metadataCode lane) frame physical.core).core}

def finish (width : Nat) (lane : Bool) (prepared : State width×Nat) : State width×Nat :=
  let entered:=WordHashCommonBackendIngress.profile width WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
  let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (.frameMetadata lane))) entered.1.backend
  WordHashCommonBackendOwnedFrame.join prepared entered changed

def bound : Nat := 174+114+WordHashCommonROMNativeCall.allowance

def run (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : State width) : State width×Nat :=
  finish width lane (WordHashCommonBackendOwnedInput.produce width (plan frame params) state)

attribute [local irreducible] WordHashCommonBackendOwnedInput.produce WordHashCommonBackendIngress.profile
  WordHashCommonBackendMachine.execute WordHashCommonROMNativeCall.allowance WordHashPhysicalCaller.raw WordHashPhysicalFrame.load

theorem finish_fields (width : Nat) (lane : Bool) (prepared : State width×Nat) :
    let entered:=WordHashCommonBackendIngress.profile width WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
    let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (.frameMetadata lane))) entered.1.backend
    (finish width lane prepared).1.current.control.bank.bank.backend=changed.1 ∧
    (finish width lane prepared).1.current.control.counters=prepared.1.current.control.counters ∧
    (finish width lane prepared).1.owned=prepared.1.owned ∧
    (finish width lane prepared).2=prepared.2+entered.2+changed.2 := by
  let entered:=WordHashCommonBackendIngress.profile width WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
  let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (.frameMetadata lane))) entered.1.backend
  exact ⟨WordHashCommonBackendOwnedFrame.join_backend prepared entered changed,
    WordHashCommonBackendOwnedFrame.join_counters prepared entered changed,
    WordHashCommonBackendOwnedFrame.join_owned prepared entered changed,
    WordHashCommonBackendOwnedFrame.join_count prepared entered changed⟩

theorem finish_correct_cost (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (prepared : State width×Nat) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep prepared.1.current.control physical) (cache : Cache width prepared.1.current.control.bank.bank.backend)
    (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank (callInput frame params input))
    (prior : Nat) (bounded : prepared.2≤prior) :
    Rep (finish width lane prepared).1.current.control (reference frame params lane physical) ∧
    Cache width (finish width lane prepared).1.current.control.bank.bank.backend ∧
    OwnedRep (finish width lane prepared).1 input ∧
    (finish width lane prepared).2≤prior+114+WordHashCommonROMNativeCall.allowance := by
  have entered:=WordHashCommonBackendIngress.run_correct_cost width WordHashInteriorFrame.loadCode
    prepared.1.current.control.bank.bank (callInput frame params input) physical.core h.1 cache hi
  rw [WordHashCommonBackendIngress.run_eq_profile] at entered
  have called:=WordHashCommonBackendCaller.caller_refines width (.frameMetadata lane)
    (WordHashCommonBackendIngress.profile width WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend
    (WordHashPhysicalCaller.ingress (callInput frame params input) WordHashInteriorFrame.loadCode physical.core) entered.1 entered.2.1
  have code : WordHashCommonFamily.callerCode (.frameMetadata lane)=WordHashCallerIR.lift (WordHashResidentLifecycle.metadataCode lane) := rfl
  have correct:=called.1
  rw [code,WordHashCommonBackendOwnedMetadataInput.ingress_exact] at correct
  have fields:=finish_fields width lane prepared
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · rw [fields.1];exact correct
    · intro counter
      rw [fields.2.1];exact h.2 counter
  · rw [fields.1];exact called.2.1
  · intro source
    rw [fields.2.2.1];exact owned source
  · rw [fields.2.2.2]
    have enteredBound:=entered.2.2.2
    rw [WordHashCommonBackendOwnedFrameInput.load_code_length] at enteredBound
    exact Nat.add_le_add (Nat.add_le_add bounded enteredBound) called.2.2

theorem run_correct_cost (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run width frame params lane state).1.current.control (reference frame params lane physical) ∧
    Cache width (run width frame params lane state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width frame params lane state).1 input ∧ (run width frame params lane state).2≤bound := by
  have prepared:=WordHashCommonBackendOwnedMetadataInput.input_refines width frame params state input physical h cache owned
  exact finish_correct_cost width frame params lane (WordHashCommonBackendOwnedInput.produce width (plan frame params) state)
    input physical prepared.1 prepared.2.1 prepared.2.2.1 prepared.2.2.2.1 174 prepared.2.2.2.2

theorem run_ready (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (ready : Ready width state) : Ready width (run width frame params lane state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width frame params lane state input physical h cache owned
  exact ⟨result.2.1,input,reference frame params lane physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedMetadataBody
