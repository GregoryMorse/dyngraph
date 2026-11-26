module
public import WordHashCommonBackendBinaryGuard
public import WordHashCommonBackendOwnedEraseGuards
public import WordHashPhysicalPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationTest
open WordHashLookupPacket (Word)
open WordHashInteriorPreparation (Test)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def dense (width : Nat) (state : State width) : (State width×Bool)×Nat :=
  let result:=WordHashCommonBackendBinaryGuard.profile width false
    (.register (.frame .current .oldCapacity)) (.literal 4) (.frame .current .count) .less
    state.current.control.bank.bank.backend
  ((withBackend width state result.1.1,result.1.2),result.2)

attribute [local irreducible] WordHashCommonBackendBinaryGuard.profile

theorem dense_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (dense width state).1.1.current.control physical ∧
    Cache width (dense width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (dense width state).1.1 input ∧
    (dense width state).1.2=WordHashPhysicalPreparation.test physical.core.store .dense ∧
    (dense width state).2≤25 := by
  have result:=WordHashCommonBackendBinaryGuard.profile_refines width false
    (.register (.frame .current .oldCapacity)) (.literal 4) (.frame .current .count) .less
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨result.1,h.2⟩,result.2.1,owned,result.2.2.1,result.2.2.2⟩

def run (width : Nat) : Test→State width→(State width×Bool)×Nat
  | .full,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.frame .current .count)) (.register (.frame .current .oldCapacity)) .equal state
  | .smallDouble,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.argument .start)) (.literal 4) .less state
  | .low,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.frame .current .oldCapacity)) (.literal 8) .less state
  | .dense,state => dense width state
  | .same,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.argument .capacity)) (.register (.argument .start)) .equal state
  | .positive,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.literal 0) (.register (.argument .capacity)) .less state
  | .exceeds,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.parameter .bits)) (.register (.argument .capacity)) .less state
  | .firstFree,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.frame .current .firstReserved)) (.literal 0) .equal state
  | .secondFree,state => WordHashCommonBackendOwnedEraseGuards.guard width
      (.register (.frame .current .secondReserved)) (.literal 0) .equal state

theorem run_correct_cost (width : Nat) (condition : Test) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width condition state).1.1.current.control physical ∧
    Cache width (run width condition state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width condition state).1.1 input ∧
    (run width condition state).1.2=WordHashPhysicalPreparation.test physical.core.store condition ∧
    (run width condition state).2≤25 := by
  cases condition with
  | dense => exact dense_correct_cost width state input physical h cache owned
  | full =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.frame .current .count)) (.register (.frame .current .oldCapacity)) .equal state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | smallDouble =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.argument .start)) (.literal 4) .less state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | low =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.frame .current .oldCapacity)) (.literal 8) .less state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | same =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.argument .capacity)) (.register (.argument .start)) .equal state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | positive =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.literal 0) (.register (.argument .capacity)) .less state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | exceeds =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.parameter .bits)) (.register (.argument .capacity)) .less state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | firstFree =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.frame .current .firstReserved)) (.literal 0) .equal state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩
  | secondFree =>
    have result:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width
      (.register (.frame .current .secondReserved)) (.literal 0) .equal state input physical h cache owned
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.le_trans result.2.2.2.2 (by decide)⟩

theorem run_ready (width : Nat) (condition : Test) (state : State width) (ready : Ready width state) :
    Ready width (run width condition state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width condition state input physical h cache owned
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationTest
