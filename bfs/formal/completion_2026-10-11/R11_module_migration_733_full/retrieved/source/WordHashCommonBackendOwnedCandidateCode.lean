module
public import WordHashCommonBackendOwnedArithmetic
public import WordHashPhysicalProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidateCode
open WordHashLookupPacket (Word word)
open WordHashInteriorCandidate (Instruction)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def instruction {width : Nat} (bits raw : Word width) : Instruction→Op
  | .inputBits => .copy (.literal bits.val) (.argument .start)
  | .inputRaw => .copy (.literal raw.val) (.argument .capacity)
  | .clear => .copy (.literal 0) (.argument .live)
  | .installBits => .copy (.register (.argument .start)) (.parameter .bits)
  | .half => .shift .right (.register (.argument .capacity)) (.literal 1) (.argument .capacity)
  | .twice => .binary false (.literal 2) (.argument .capacity) (.parameter .salt)
  | .odd => .bump true (.register (.parameter .salt)) (.parameter .salt)
  | .capacity => .shift .left (.literal 1) (.register (.argument .start)) (.argument .initialized)
  | .accept => .copy (.literal 1) (.argument .live)

def reference {width : Nat} (bits raw : Word width) (code : List Instruction)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width :=
  {physical with core:={physical.core with store:=WordHashInteriorCandidate.run bits raw code physical.core.store}}

theorem word_eta (width : Nat) (value : Word width) : word width value.val=value :=
  Fin.ext (WordHashLookupPacket.word_value width value.val value.isLt)

theorem instruction_reference (width : Nat) (bits raw : Word width) (op : Instruction)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedArithmetic.reference (instruction bits raw op) physical=
      {physical with core:={physical.core with store:=WordHashInteriorCandidate.execute bits raw op physical.core.store}} := by
  have one:=WordHashLookupPacket.word_value width 1 (by omega : 1<2^width)
  have two:=WordHashLookupPacket.word_value width 2 (by omega : 2<2^width)
  cases op <;> simp only [instruction,WordHashCommonBackendOwnedArithmetic.reference,
    WordHashCommonBackendRegisterArithmetic.reference,WordHashCommonBackendRegisterArithmetic.value,
    WordHashCommonBackendRegisterArithmetic.destination,WordHashCommonBackendPairGuard.meaning,
    WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot,
    WordHashCommonBackendShiftRegister.value,WordHashCommonBackendBinary.calculate,
    WordHashInteriorCandidate.execute,word_eta,one,two,Bool.false_eq_true,ite_false,ite_true]

theorem list_reference (width : Nat) (bits raw : Word width) (code : List Instruction)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedArithmetic.referenceList (code.map (instruction bits raw)) physical=
      reference bits raw code physical := by
  induction code generalizing physical with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons,WordHashCommonBackendOwnedArithmetic.referenceList,instruction_reference width bits raw op physical hword]
    exact ih {physical with core:={physical.core with store:=WordHashInteriorCandidate.execute bits raw op physical.core.store}}

def run (width : Nat) (bits raw : Word width) (code : List Instruction) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedArithmetic.profile width (code.map (instruction bits raw)) state

theorem run_correct_cost (width : Nat) (bits raw : Word width) (code : List Instruction)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width bits raw code state).1.current.control (reference bits raw code physical) ∧
    Cache width (run width bits raw code state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width bits raw code state).1 input ∧ (run width bits raw code state).2≤24*code.length := by
  have result:=WordHashCommonBackendOwnedArithmetic.profile_correct_cost width
    (code.map (instruction bits raw)) state input physical h cache owned
  rw [list_reference width bits raw code physical hword] at result
  simpa only [run,List.length_map] using result

end DynamicLexBFS.WordHashCommonBackendOwnedCandidateCode
