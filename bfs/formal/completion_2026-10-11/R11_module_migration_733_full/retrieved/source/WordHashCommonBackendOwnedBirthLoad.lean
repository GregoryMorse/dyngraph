module
public import WordHashCommonBackendOwnedCandidateCode
public import WordHashPhysicalLifecycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBirthLoad
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def code {width : Nat} (current prepared : Frame width) : List Op :=
  [.copy (.literal current.tag.val) (.argument .start),
   .copy (.literal current.source.val) (.argument .capacity),
   .copy (.literal prepared.tag.val) (.parameter .bits),
   .copy (.literal prepared.destination.val) (.parameter .salt),
   .copy (.literal prepared.source.val) (.argument .live)]

def reference {width : Nat} (current prepared : Frame width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width :=
  {physical with core:={physical.core with store:=WordHashInteriorLifecycle.load current prepared physical.core.store}}

theorem code_reference (width : Nat) (current prepared : Frame width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedArithmetic.referenceList (code current prepared) physical=reference current prepared physical := by
  simp only [code,WordHashCommonBackendOwnedArithmetic.referenceList,WordHashCommonBackendOwnedArithmetic.reference,
    WordHashCommonBackendRegisterArithmetic.reference,WordHashCommonBackendRegisterArithmetic.value,
    WordHashCommonBackendRegisterArithmetic.destination,WordHashCommonBackendPairGuard.meaning,
    WordHashInteriorUnlinkCost.read,WordHashCommonBackendOwnedCandidateCode.word_eta,
    reference,WordHashInteriorLifecycle.load]

theorem code_length (width : Nat) (current prepared : Frame width) : (code current prepared).length=5 := rfl

def run (width : Nat) (current prepared : Frame width) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedArithmetic.profile width (code current prepared) state

theorem run_correct_cost (width : Nat) (current prepared : Frame width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width current prepared state).1.current.control (reference current prepared physical) ∧
    Cache width (run width current prepared state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width current prepared state).1 input ∧ (run width current prepared state).2≤120 := by
  have result:=WordHashCommonBackendOwnedArithmetic.profile_correct_cost width (code current prepared) state input physical h cache owned
  rw [code_reference width current prepared physical] at result
  have count : 24*(code current prepared).length=120 := by rfl
  rw [count] at result
  exact result

theorem run_ready (width : Nat) (current prepared : Frame width) (state : State width) (ready : Ready width state) :
    Ready width (run width current prepared state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width current prepared state input physical h cache owned
  exact ⟨result.2.1,input,reference current prepared physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedBirthLoad
