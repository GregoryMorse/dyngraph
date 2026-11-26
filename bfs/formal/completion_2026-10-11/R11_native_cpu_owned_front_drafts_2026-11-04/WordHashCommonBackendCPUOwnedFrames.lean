module
public import WordHashCommonBackendCPUQueryFrame
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFrames
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPULookupRound (Live)

def Result (dataWidth : Nat) (state : Live dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Prop :=
  ∃ logical,WordHashCommonBackendCPUInstructions.Rep dataWidth state.val.core.memory logical ∧
    WordHashCommonBackendControlState.Rep logical.current.control physical ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical) ∧ OwnedRep logical input

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem transport (dataWidth : Nat) (before following : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (next : WordHashPhysicalStack.State dataWidth)
    (control : WordHashCommonBackendControlState.Rep before.current.control physical) (owned : OwnedRep before input)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) next)
    (frame : WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth before) :
    WordHashCommonBackendControlState.Rep following.current.control {physical with core:=next} ∧ OwnedRep following input := by
  have counters:=congrArg Prod.fst (congrArg Prod.snd frame)
  have saved:=congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd frame))
  change following.current.control.counters=before.current.control.counters at counters
  change following.owned=before.owned at saved
  constructor
  · refine ⟨core,?_⟩
    intro counter
    rw [counters]
    cases counter <;> exact control.2 _
  · intro source
    change following.owned source=_
    rw [saved]
    exact owned source

theorem lift (dataWidth : Nat) (state : Live dataWidth) (before following : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (next : WordHashPhysicalStack.State dataWidth)
    (control : WordHashCommonBackendControlState.Rep before.current.control physical) (owned : OwnedRep before input)
    (bank : WordHashCommonBackendCPUInstructions.Rep dataWidth state.val.core.memory following)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) next)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth following))
    (stable : WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth before following) :
    Result dataWidth state input {physical with core:=next} := by
  have actual:=transport dataWidth before following input physical next control owned core
    (WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth before following stable)
  exact ⟨following,bank,actual.1,cache,actual.2⟩

theorem ready (dataWidth : Nat) (state : Live dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (result : Result dataWidth state input physical) :
    ∃ logical,WordHashCommonBackendCPUInstructions.Rep dataWidth state.val.core.memory logical ∧ WordHashCommonBackendOwnedInput.Ready dataWidth logical := by
  obtain ⟨logical,bank,control,cache,owned⟩:=result
  exact ⟨logical,bank,cache,input,physical,control,owned⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFrames
