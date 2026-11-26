module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedWordRead
open WordHashLookupPacket (Word word)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def run (width : Nat) (source : Source) (state : State width) : (State width×Word width)×Nat :=
  let loaded:=WordHashCommonBackendOwnedInput.load width (.current source) state
  ((loaded.1,WordHashCommonWord.lower width (loaded.1.current.control.bank.bank.backend.extra .value)),loaded.2+1)

theorem lower_payload {small large : Nat} (fits : small≤large) (value : Word small) :
    WordHashCommonWord.lower small (WordHashCommonWord.embed fits value)=value := by
  apply Fin.ext
  exact WordHashLookupPacket.word_value small value.val value.isLt

theorem lower_data (width : Nat) (value : Word width) :
    WordHashCommonWord.lower width
      (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget) value)=value :=
  lower_payload (WordHashCommonLayout.data_width
    (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget)) value

theorem run_correct_cost (width : Nat) (source : Source) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width source state).1.1.current.control physical ∧
    Cache width (run width source state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width source state).1.1 input ∧
    (run width source state).1.2=WordHashCommonBackendPairGuard.meaning source physical.core ∧
    (run width source state).2≤6 := by
  have result:=WordHashCommonBackendOwnedInput.load_refines width (.current source) state input physical h cache owned
  refine ⟨result.1,result.2.1,?_,?_,?_⟩
  · change OwnedRep (WordHashCommonBackendOwnedInput.load width (.current source) state).1 input
    intro field
    rw [(WordHashCommonBackendOwnedInput.load_preserves width (.current source) state).1]
    exact owned field
  · change WordHashCommonWord.lower width
      ((WordHashCommonBackendOwnedInput.load width (.current source) state).1.current.control.bank.bank.backend.extra .value)=_
    rw [result.2.2.1]
    exact lower_data width _
  · change (WordHashCommonBackendOwnedInput.load width (.current source) state).2+1≤6
    have bounded:=result.2.2.2;omega

theorem run_ready (width : Nat) (source : Source) (state : State width) (ready : Ready width state) :
    Ready width (run width source state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width source state input physical h cache owned
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedWordRead
