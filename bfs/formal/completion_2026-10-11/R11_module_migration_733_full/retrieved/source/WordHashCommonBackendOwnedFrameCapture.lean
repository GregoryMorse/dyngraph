module
public import WordHashCommonBackendOwnedCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrameCapture
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonROMLayout (layout budget)

attribute [local irreducible] WordHashCommonBackendIncomingBuild.profile
  WordHashCommonBackendOwnedCaller.copies

def sources : List Source := WordHashCallerIR.fields.map Source.frame

theorem sources_length : sources.length=15 := rfl

theorem frame_member (field : WordHashFrameReadProgram.Field) : Source.frame field∈sources := by
  cases field <;> decide

theorem packet_not_member (field : WordHashScalarLanguage.Reg) : Source.packet field∉sources := by
  cases field <;> decide

theorem argument_not_member (field : WordHashWordProgram.Meta) : Source.argument field∉sources := by
  cases field <;> decide

def output {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Input dataWidth :=
  {input with frame:=(WordHashCommonBackendIncomingBuild.input physical).frame,heap:=physical.store.heap}

theorem output_preserves (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    (output input physical).packet=input.packet ∧ (output input physical).limit=input.limit ∧
    (output input physical).fuel=input.fuel ∧ (output input physical).value=input.value ∧
    (output input physical).next=input.next ∧ (output input physical).heap=physical.store.heap :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let fetched:=WordHashCommonBackendIncomingBuild.profile dataWidth sources state.current.control.bank.bank
  let staged:=WordHashCommonBackendOwnedCaller.withIngress dataWidth state fetched
  let captured:=WordHashCommonBackendOwnedCaller.copies dataWidth sources staged.1
  (captured.1,staged.2+captured.2)

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    CoreRep dataWidth (run dataWidth state).1.current.control.bank.bank.backend physical ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (output input physical) ∧ (run dataWidth state).2≤105 := by
  let fetched:=WordHashCommonBackendIncomingBuild.profile dataWidth sources state.current.control.bank.bank
  let staged:=WordHashCommonBackendOwnedCaller.withIngress dataWidth state fetched
  have hp:=WordHashCommonBackendIncomingBuild.profile_refines dataWidth sources
    state.current.control.bank.bank physical h cache
  have hc:=WordHashCommonBackendOwnedCaller.copies_current dataWidth sources staged.1
  have backend:=congrArg (fun current : WordHashCommonBackendControlLimit.State dataWidth=>
    current.control.bank.bank.backend) hc
  refine ⟨?_,?_,?_,?_⟩
  · change CoreRep dataWidth (WordHashCommonBackendOwnedCaller.copies dataWidth sources staged.1).1.current.control.bank.bank.backend physical
    rw [backend]
    exact hp.1
  · change Cache dataWidth (WordHashCommonBackendOwnedCaller.copies dataWidth sources staged.1).1.current.control.bank.bank.backend
    rw [backend]
    exact hp.2.1
  · intro source
    have copied:=WordHashCommonBackendOwnedCaller.copies_owned dataWidth sources staged.1 source
    change (WordHashCommonBackendOwnedCaller.copies dataWidth sources staged.1).1.owned source=_
    rw [copied]
    cases source with
    | frame field =>
      rw [ite_eq_left (frame_member field)]
      change fetched.1.incoming (.frame field)=_
      rw [hp.2.2.1 (.frame field),ite_eq_left (frame_member field)]
      exact congrArg (WordHashCommonRAM.data (layout dataWidth budget))
        (WordHashCommonBackendIncomingBuild.read_input physical (.frame field)).symm
    | packet field =>
      rw [ite_eq_right (packet_not_member field)]
      exact owned (.packet field)
    | argument field =>
      rw [ite_eq_right (argument_not_member field)]
      cases field <;> exact owned _
  · change fetched.2+(WordHashCommonBackendOwnedCaller.copies dataWidth sources staged.1).2≤105
    rw [WordHashCommonBackendOwnedCaller.copies_count,sources_length]
    have count : fetched.2≤90 := by
      simpa only [sources_length] using hp.2.2.2
    exact Nat.add_le_add_right count 15

end DynamicLexBFS.WordHashCommonBackendOwnedFrameCapture
