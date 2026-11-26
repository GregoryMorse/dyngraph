module
public import WordHashCommonBackendOwnedBirthChoiceCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBirthChoice
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def decode {width : Nat} (output : Option (Word width)) : Option Bool :=
  output.map WordHashFlatControl.unflag

def finish {S : Type} {width : Nat} (selected : (S×Option (Word width))×Nat) : (S×Option Bool)×Nat :=
  ((selected.1.1,decode selected.1.2),selected.2+3)

theorem finish_fields {S : Type} {width : Nat} (selected : (S×Option (Word width))×Nat) :
    (finish selected).1.1=selected.1.1 ∧ (finish selected).1.2=decode selected.1.2 ∧
    (finish selected).2=selected.2+3 := ⟨rfl,rfl,rfl⟩

theorem decode_flag (width : Nat) (hw : 0<width) (output : Option Bool) :
    decode (output.map (WordHashFlatControl.flag width))=output := by
  cases output with
  | none => rfl
  | some value => exact congrArg some (WordHashFlatControl.unflag_flag width hw value)

def run (width : Nat) (state : State width) : (State width×Option Bool)×Nat :=
  finish (WordHashCommonBackendOwnedBirthChoiceCode.run width state)

attribute [local irreducible] WordHashCommonBackendOwnedBirthChoiceCode.run

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=WordHashInteriorLifecycle.choose physical.core.store ∧
    (run width state).2≤74 := by
  have selected:=WordHashCommonBackendOwnedBirthChoiceCode.run_correct_cost width state input physical h cache owned hword
  have hw : 0<width := Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (by omega : 1<2^width))
  refine ⟨selected.1,selected.2.1,selected.2.2.1,?_,?_⟩
  · change decode (WordHashCommonBackendOwnedBirthChoiceCode.run width state).1.2=_
    rw [selected.2.2.2.1,decode_flag width hw]
  · change (WordHashCommonBackendOwnedBirthChoiceCode.run width state).2+3≤74
    exact Nat.add_le_add_right selected.2.2.2.2 3

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) : Ready width (run width state).1.1 :=
  WordHashCommonBackendOwnedBirthChoiceCode.run_ready width state ready

end DynamicLexBFS.WordHashCommonBackendOwnedBirthChoice
