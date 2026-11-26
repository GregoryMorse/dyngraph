module
public import WordHashCommonBackendOwnedStack
public import WordHashCommonBackendOwnedFinishDual
public import WordHashCommonBackendCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRawCaller
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonFamily (Caller callerCode)

def reference {dataWidth : Nat} (entry : Caller)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashPhysicalCaller.raw (callerCode entry) physical.core}

def run (dataWidth : Nat) (entry : Caller) (state : State dataWidth) : State dataWidth×Nat :=
  let called:=WordHashCommonBackendMachine.execute (.callback (.caller entry))
    state.current.control.bank.bank.backend
  (WordHashCommonBackendOwnedInput.withBackend dataWidth state called.1,called.2)

theorem run_correct_cost (dataWidth : Nat) (entry : Caller) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth entry state).1.current.control (reference entry physical) ∧
    Cache dataWidth (run dataWidth entry state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth entry state).1 input ∧
    (run dataWidth entry state).2≤WordHashCommonROMNativeCall.allowance := by
  have called:=WordHashCommonBackendCaller.caller_refines dataWidth entry
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨called.1,h.2⟩,called.2.1,owned,called.2.2⟩

theorem run_ready (dataWidth : Nat) (entry : Caller) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (run dataWidth entry state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost dataWidth entry state input physical h cache owned
  exact ⟨result.2.1,input,reference entry physical,result.1,result.2.2.1⟩

def captured (dataWidth : Nat) (entry : Caller) (state : State dataWidth) : State dataWidth×Nat :=
  let called:=run dataWidth entry state
  let copied:=WordHashCommonBackendOwnedCaller.build dataWidth called.1
  (copied.1,called.2+copied.2)

def outputInput {dataWidth : Nat} (entry : Caller)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendIncomingBuild.input (reference entry physical).core

theorem captured_correct_cost (dataWidth : Nat) (entry : Caller) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (captured dataWidth entry state).1.current.control (reference entry physical) ∧
    Cache dataWidth (captured dataWidth entry state).1.current.control.bank.bank.backend ∧
    OwnedRep (captured dataWidth entry state).1 (outputInput entry physical) ∧
    (captured dataWidth entry state).2≤WordHashCommonROMNativeCall.allowance+203 := by
  have called:=run_correct_cost dataWidth entry state input physical h cache owned
  have copied:=WordHashCommonBackendOwnedFinishDual.capture_correct_cost dataWidth
    (run dataWidth entry state).1 (reference entry physical) called.1 called.2.1
  exact ⟨copied.1,copied.2.1,copied.2.2.1,Nat.add_le_add called.2.2.2 copied.2.2.2⟩

theorem captured_ready (dataWidth : Nat) (entry : Caller) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (captured dataWidth entry state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=captured_correct_cost dataWidth entry state input physical h cache owned
  exact ⟨result.2.1,outputInput entry physical,reference entry physical,result.1,result.2.2.1⟩

theorem output_frame (dataWidth : Nat) (entry : Caller)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (outputInput entry physical).frame=(WordHashFlatABI.view (reference entry physical).core.store).frame := rfl

theorem output_heap (dataWidth : Nat) (entry : Caller)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (outputInput entry physical).heap=(reference entry physical).core.store.heap := rfl

end DynamicLexBFS.WordHashCommonBackendOwnedRawCaller
