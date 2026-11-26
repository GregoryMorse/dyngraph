module
public import WordHashCommonBackendCPUArithmeticList
public import WordHashCommonBackendOwnedBirthInner

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBirthInner
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

attribute [local irreducible] WordHashCommonBackendCPUArithmeticList.run WordHashCommonBackendCPUDecision.run
def loaded (dataWidth : Nat) (current prepared : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUArithmeticList.run dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid
def run (dataWidth : Nat) (current prepared : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  let chosen:=WordHashCommonBackendCPUDecision.run dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
    (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid)
  (chosen.1,WordHashCommonBackendOwnedBirthChoice.decode chosen.2)
def charge (dataWidth : Nat) (current prepared : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUArithmeticList.charge dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid+
    WordHashCommonBackendCPUDecision.charge dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
      (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid)
def bound : Nat := 192*5+WordHashCommonBackendCPUDecision.bound WordHashCommonBackendOwnedBirthChoiceCode.code


theorem correct_cost (dataWidth : Nat) (current prepared : Frame dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth current prepared state valid).1 (input) (WordHashCommonBackendOwnedBirthInner.reference current prepared physical).1 ∧
      (run dataWidth current prepared state valid).2=(WordHashCommonBackendOwnedBirthInner.reference current prepared physical).2 ∧ charge dataWidth current prepared state valid≤bound := by
  have load:=WordHashCommonBackendCPUArithmeticList.correct_cost dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid view input physical bank control cache owned
  rw [WordHashCommonBackendOwnedBirthLoad.code_reference,WordHashCommonBackendOwnedBirthLoad.code_length] at load
  obtain ⟨middle,b,c,k,o⟩:=load.1
  have choose:=WordHashCommonBackendCPUDecision.correct_cost dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
    (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid)
    middle input (WordHashCommonBackendOwnedBirthLoad.reference current prepared physical) b c k o
  rw [WordHashCommonBackendOwnedBirthChoiceCode.code_reference dataWidth _ hword] at choose
  have hw : 0<dataWidth := Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (by omega : 1<2^dataWidth))
  have value := (congrArg WordHashCommonBackendOwnedBirthChoice.decode choose.2.1).trans
    (WordHashCommonBackendOwnedBirthChoice.decode_flag dataWidth hw _)
  have generic {S T U : Type} (P : S→Prop) (pair : S×T) (f : T→U) (expected : U)
      (a budget : Nat) (hp : P pair.1) (hv : f pair.2=expected) (hc : a≤budget) :
      P (pair.1,f pair.2).1 ∧ (pair.1,f pair.2).2=expected ∧ a≤budget := by
    as_aux_lemma => exact ⟨hp,hv,hc⟩
  exact generic (fun next=>Result dataWidth next input (WordHashCommonBackendOwnedBirthInner.reference current prepared physical).1)
    (WordHashCommonBackendCPUDecision.run dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
      (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid))
    WordHashCommonBackendOwnedBirthChoice.decode _ _ _ choose.1 value (Nat.add_le_add load.2 choose.2.2)

theorem valid_after (dataWidth : Nat) (current prepared : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth current prepared state valid).1 := by
  have generic {S A B : Type} (P : S→Prop) (pair : S×A) (f : A→B) (h : P pair.1) : P (pair.1,f pair.2).1 := by
    as_aux_lemma => exact h
  exact generic (Valid dataWidth)
    (WordHashCommonBackendCPUDecision.run dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
      (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid))
    WordHashCommonBackendOwnedBirthChoice.decode
    (WordHashCommonBackendCPUDecision.valid_after dataWidth WordHashCommonBackendOwnedBirthChoiceCode.code (loaded dataWidth current prepared state valid)
      (WordHashCommonBackendCPUArithmeticList.valid_after dataWidth (WordHashCommonBackendOwnedBirthLoad.code current prepared) state valid))

end DynamicLexBFS.WordHashCommonBackendCPUBirthInner
