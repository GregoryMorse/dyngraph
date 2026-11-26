module
public import WordHashCommonBackendRegisterArithmetic
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedArithmetic
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCallerIngress (Input)

def run (width : Nat) (op : Op) (state : State width) : State width×Nat :=
  let result:=WordHashCommonBackendRegisterArithmetic.run width op state.current.control.bank.bank.backend
  (withBackend width state result.1,result.2)

def reference {width : Nat} (op : Op) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width :=
  {physical with core:=WordHashCommonBackendRegisterArithmetic.reference op physical.core}

theorem run_correct_cost (width : Nat) (op : Op) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width op state).1.current.control (reference op physical) ∧
    Cache width (run width op state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width op state).1 input ∧ (run width op state).2≤24 := by
  have result:=WordHashCommonBackendRegisterArithmetic.run_correct_cost width op
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨result.1,h.2⟩,result.2.1,owned,result.2.2⟩

theorem run_ready (width : Nat) (op : Op) (state : State width) (ready : Ready width state) :
    Ready width (run width op state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width op state input physical h cache owned
  exact ⟨result.2.1,input,reference op physical,result.1,result.2.2.1⟩

def profile (width : Nat) : List Op→State width→State width×Nat
  | [],state => (state,0)
  | op::rest,state =>
    let first:=run width op state
    let tail:=profile width rest first.1
    (tail.1,first.2+tail.2)

def referenceList {width : Nat} : List Op→WordHashPhysicalControl.State width→WordHashPhysicalControl.State width
  | [],physical => physical
  | op::rest,physical => referenceList rest (reference op physical)

theorem profile_correct_cost (width : Nat) (code : List Op) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (profile width code state).1.current.control (referenceList code physical) ∧
    Cache width (profile width code state).1.current.control.bank.bank.backend ∧
    OwnedRep (profile width code state).1 input ∧ (profile width code state).2≤24*code.length := by
  induction code generalizing state physical with
  | nil => exact ⟨h,cache,owned,Nat.le_refl 0⟩
  | cons op rest ih =>
    have first:=run_correct_cost width op state input physical h cache owned
    have tail:=ih (run width op state).1 (reference op physical) first.1 first.2.1 first.2.2.1
    refine ⟨tail.1,tail.2.1,tail.2.2.1,?_⟩
    have one:=first.2.2.2;have later:=tail.2.2.2
    change (run width op state).2+(profile width rest (run width op state).1).2≤24*(rest.length+1)
    omega

theorem profile_ready (width : Nat) (code : List Op) (state : State width) (ready : Ready width state) :
    Ready width (profile width code state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=profile_correct_cost width code state input physical h cache owned
  exact ⟨result.2.1,input,referenceList code physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedArithmetic
