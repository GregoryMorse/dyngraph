module
public import WordHashCommonBackendOwnedFrontend
public import WordHashCommonBackendOwnedDispatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativeStep
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge)
open WordHashCallerIngress (Input)

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : (State width×Bool)×Nat :=
  let front:=WordHashCommonBackendOwnedFrontend.run width base limit frame scratch raw state
  let frontReady:=WordHashCommonBackendOwnedFrontend.run_ready width base limit frame scratch raw state ready hword
  addCharge front.2 (WordHashCommonBackendOwnedDispatch.run width base limit scratch edit front.1.2 front.1.1 frontReady hword)

def reference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  let front:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  WordHashCommonBackendOwnedDispatch.reference base limit scratch edit front.2 front.1

def outputInput {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  let front:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  WordHashCommonBackendOwnedDispatch.outputInput base limit scratch edit front.2 front.1

def bound {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  let front:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  WordHashCommonBackendOwnedFrontend.bound+WordHashCommonBackendOwnedDispatch.bound base limit scratch edit front.2 front.1

attribute [local irreducible] WordHashCommonBackendOwnedFrontend.run
  WordHashCommonBackendOwnedFrontend.reference WordHashCommonBackendOwnedDispatch.run
  WordHashCommonBackendOwnedDispatch.reference WordHashCommonBackendOwnedDispatch.outputInput
  WordHashCommonBackendOwnedDispatch.bound

theorem run_correct_cost (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec width (run width base limit frame scratch edit raw state ready hword)
      (reference base limit frame scratch edit raw physical) (outputInput base limit frame scratch edit raw physical)
      (bound base limit frame scratch edit raw physical) := by
  let front:=WordHashCommonBackendOwnedFrontend.run width base limit frame scratch raw state
  let frontReady:=WordHashCommonBackendOwnedFrontend.run_ready width base limit frame scratch raw state ready hword
  let expected:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  have prepared:=WordHashCommonBackendOwnedFrontend.run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  have dispatched:=WordHashCommonBackendOwnedDispatch.run_correct_cost width base limit scratch edit front.1.2 front.1.1 frontReady hword
    (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical) expected.1 prepared.1 prepared.2.1 prepared.2.2.1
  have result:=WordHashCommonBackendOwnedCoreResult.add_charge_correct width front.2
    WordHashCommonBackendOwnedFrontend.bound _ _ _ _ prepared.2.2.2.2 dispatched
  have option : front.1.2=expected.2 := prepared.2.2.2.1
  have expectedResult : WordHashCommonBackendOwnedDispatch.reference base limit scratch edit front.1.2 expected.1=
      reference base limit frame scratch edit raw physical := by rw [option];rfl
  have expectedInput : WordHashCommonBackendOwnedDispatch.outputInput base limit scratch edit front.1.2 expected.1=
      outputInput base limit frame scratch edit raw physical := by rw [option];rfl
  have expectedBound : WordHashCommonBackendOwnedFrontend.bound+
      WordHashCommonBackendOwnedDispatch.bound base limit scratch edit front.1.2 expected.1=
      bound base limit frame scratch edit raw physical := by rw [option];rfl
  rw [expectedResult,expectedInput,expectedBound] at result
  exact result

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit frame scratch edit raw state ready hword).1.1 := by
  let front:=WordHashCommonBackendOwnedFrontend.run width base limit frame scratch raw state
  let frontReady:=WordHashCommonBackendOwnedFrontend.run_ready width base limit frame scratch raw state ready hword
  let dispatched:=WordHashCommonBackendOwnedDispatch.run width base limit scratch edit front.1.2 front.1.1 frontReady hword
  have projected {S : Type} (prior : Nat) (result : (S×Bool)×Nat) :
      (addCharge prior result).1.1=result.1.1 := rfl
  have same : (run width base limit frame scratch edit raw state ready hword).1.1=dispatched.1.1 :=
    projected front.2 dispatched
  rw [same]
  exact WordHashCommonBackendOwnedDispatch.run_ready width base limit scratch edit front.1.2 front.1.1 frontReady hword

end DynamicLexBFS.WordHashCommonBackendOwnedNativeStep
