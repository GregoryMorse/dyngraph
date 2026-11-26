module
public import WordHashCommonBackendOwnedCandidateCode
public import WordHashPhysicalPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationCode
open WordHashLookupPacket (Word word)
open WordHashInteriorPreparation (Instruction)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def instruction {width : Nat} (destination requested limit : Word width) : Instruction→Op
  | .twice => .binary false (.literal 2) (.frame .current .oldCapacity) (.argument .start)
  | .minimum => .copy (.literal 4) (.argument .start)
  | .half => .shift .right (.register (.frame .current .oldCapacity)) (.literal 1) (.argument .start)
  | .destination => .copy (.literal destination.val) (.argument .start)
  | .requested => .copy (.literal requested.val) (.argument .capacity)
  | .limit => .copy (.literal limit.val) (.parameter .bits)
  | .firstRequested => .copy (.register (.argument .capacity)) (.argument .initialized)
  | .firstExisting => .copy (.register (.frame .current .firstReserved)) (.argument .initialized)
  | .secondRequested => .copy (.register (.argument .capacity)) (.argument .live)
  | .secondExisting => .copy (.register (.frame .current .secondReserved)) (.argument .live)
  | .firstLane => .copy (.literal 0) (.parameter .salt)
  | .secondLane => .copy (.literal 1) (.parameter .salt)

def reference {width : Nat} (destination requested limit : Word width) :
    List Instruction→WordHashPhysicalControl.State width→WordHashPhysicalControl.State width
  | [],physical => physical
  | op::rest,physical => reference destination requested limit rest
      {physical with core:=WordHashPhysicalPreparation.execute destination requested limit op physical.core}

theorem instruction_reference (width : Nat) (destination requested limit : Word width) (op : Instruction)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedArithmetic.reference (instruction destination requested limit op) physical=
      {physical with core:=WordHashPhysicalPreparation.execute destination requested limit op physical.core} := by
  have one:=WordHashLookupPacket.word_value width 1 (by omega : 1<2^width)
  cases op <;> simp only [instruction,WordHashCommonBackendOwnedArithmetic.reference,
    WordHashCommonBackendRegisterArithmetic.reference,WordHashCommonBackendRegisterArithmetic.value,
    WordHashCommonBackendRegisterArithmetic.destination,WordHashCommonBackendPairGuard.meaning,
    WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot,
    WordHashCommonBackendShiftRegister.value,WordHashCommonBackendBinary.calculate,
    WordHashPhysicalPreparation.execute,WordHashPhysicalPreparation.wordExecute,
    WordHashCommonBackendOwnedCandidateCode.word_eta,one,WordHashFlatControl.flag,Bool.false_eq_true,ite_false,ite_true]

theorem list_reference (width : Nat) (destination requested limit : Word width) (code : List Instruction)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedArithmetic.referenceList (code.map (instruction destination requested limit)) physical=
      reference destination requested limit code physical := by
  induction code generalizing physical with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons,WordHashCommonBackendOwnedArithmetic.referenceList,
      instruction_reference width destination requested limit op physical hword,reference]
    exact ih {physical with core:=WordHashPhysicalPreparation.execute destination requested limit op physical.core}

def run (width : Nat) (destination requested limit : Word width) (code : List Instruction) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedArithmetic.profile width (code.map (instruction destination requested limit)) state

theorem run_correct_cost (width : Nat) (destination requested limit : Word width) (code : List Instruction)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width destination requested limit code state).1.current.control (reference destination requested limit code physical) ∧
    Cache width (run width destination requested limit code state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width destination requested limit code state).1 input ∧
    (run width destination requested limit code state).2≤24*code.length := by
  have result:=WordHashCommonBackendOwnedArithmetic.profile_correct_cost width
    (code.map (instruction destination requested limit)) state input physical h cache owned
  rw [list_reference width destination requested limit code physical hword] at result
  simpa only [run,List.length_map] using result

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationCode
