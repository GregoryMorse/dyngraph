module
public import WordHashCommonBackendRAMNativeInput
public import WordHashCommonBackendCPUSelector
public import WordHashCommonBackendCPUCurrentFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMNativeFrame
open WordHashCommonBackendCPUTarget (Program execute)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendOwnedFrameInput (Action)
open WordHashCommonBackendRAMNativeInput (input caller)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def entered (dataWidth : Nat) : Program dataWidth :=
  WordHashCommonBackendCPUIngress.program dataWidth WordHashInteriorFrame.loadCode

def owned (dataWidth : Nat) (action : Action) : Program dataWidth :=
  .sequence (input dataWidth (WordHashCommonBackendOwnedFrameInput.plan action))
    (.sequence (entered dataWidth) (caller dataWidth (WordHashCommonBackendOwnedFrameInput.caller action)))

def current (dataWidth : Nat) (action : WordHashCommonBackendOwnedCurrentFrameInput.Action) : Program dataWidth :=
  .sequence (input dataWidth (WordHashCommonBackendOwnedCurrentFrameInput.plan action))
    (.sequence (entered dataWidth) (caller dataWidth (WordHashCommonBackendOwnedCurrentFrameInput.caller action)))

theorem owned_run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (owned dataWidth action) state.val=
      (WordHashCommonBackendCPUOwnedFrame.run dataWidth action state valid).val := by
  rfl

theorem owned_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (execute (owned dataWidth action) state.val).2=(WordHashCommonBackendCPUOwnedFrame.profile dataWidth action state valid).2 := by
  have sequence (first second : Program dataWidth)
      (physical : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)) :
      (execute (.sequence first second) physical).2=(execute first physical).2+
        (execute second (WordHashCommonBackendCPUTargetRuntime.run first physical)).2 := by
    simp only [execute,WordHashCommonBackendCPUTargetRuntime.erasure]
  rw [owned,sequence (input dataWidth (WordHashCommonBackendOwnedFrameInput.plan action)),
    WordHashCommonBackendRAMNativeInput.input_run dataWidth _ state valid,
    sequence (entered dataWidth) (caller dataWidth (WordHashCommonBackendOwnedFrameInput.caller action))]
  unfold WordHashCommonBackendCPUOwnedFrame.profile
  exact (Nat.add_assoc _ _ _).symm

theorem current_run (dataWidth : Nat) (action : WordHashCommonBackendOwnedCurrentFrameInput.Action)
    (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (current dataWidth action) state.val=
      (WordHashCommonBackendCPUCurrentFrame.run dataWidth action state valid).val := by
  rfl

theorem current_cost (dataWidth : Nat) (action : WordHashCommonBackendOwnedCurrentFrameInput.Action)
    (state : Live dataWidth) (valid : Valid dataWidth state) :
    (execute (current dataWidth action) state.val).2=WordHashCommonBackendCPUCurrentFrame.charge dataWidth action state valid := by
  have sequence (first second : Program dataWidth)
      (physical : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)) :
      (execute (.sequence first second) physical).2=(execute first physical).2+
        (execute second (WordHashCommonBackendCPUTargetRuntime.run first physical)).2 := by
    simp only [execute,WordHashCommonBackendCPUTargetRuntime.erasure]
  rw [current,sequence (input dataWidth (WordHashCommonBackendOwnedCurrentFrameInput.plan action)),
    WordHashCommonBackendRAMNativeInput.input_run dataWidth _ state valid,
    sequence (entered dataWidth) (caller dataWidth (WordHashCommonBackendOwnedCurrentFrameInput.caller action))]
  unfold WordHashCommonBackendCPUCurrentFrame.charge
  exact (Nat.add_assoc _ _ _).symm

end DynamicLexBFS.WordHashCommonBackendRAMNativeFrame
