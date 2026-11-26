module
public import WordHashCommonPrimitiveRuntime
public import WordHashCommonROMRuntime
public import WordHashCommonBackendCPUCallback

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMNativeRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def selected (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :=
  WordHashCommonMetadataMachine.run
    (WordHashCommonROMDirectoryReader.entry (layout dataWidth budget) (WordHashCommonROMDirectoryIndex.index key)) state

def directory (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :=
  WordHashCommonROMRuntime.run dataWidth budget (selected dataWidth key state)

def invoke (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  let installed:=directory dataWidth key state
  {installed with core:=WordHashCommonPrimitiveRuntime.run (layout dataWidth budget) installed.core}

def callback (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  let restored:=WordHashCommonMetadataMachine.run (WordHashCommonBackendCPURestore.program dataWidth) state
  let called:=invoke dataWidth key restored
  WordHashCommonMetadataMachine.run (WordHashCommonBackendCPUCommit.program dataWidth) called

theorem selected_erasure (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (WordHashCommonROMDirectoryLifetime.selected dataWidth key state).1=selected dataWidth key state :=
  WordHashCommonMetadataMachine.execute_erasure _ _

theorem directory_erasure (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1=directory dataWidth key state := by
  rw [WordHashCommonROMDirectoryCall.invoke_state,WordHashCommonROMRuntime.erasure,selected_erasure]
  rfl

theorem invoke_erasure (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (WordHashCommonROMNativeCall.invoke dataWidth key state).1=invoke dataWidth key state := by
  dsimp only [WordHashCommonROMNativeCall.invoke,WordHashCommonROMNativeCall.finish,invoke]
  rw [WordHashCommonPrimitiveRuntime.erasure,directory_erasure]

theorem callback_erasure (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUCallback.run dataWidth key state).1=callback dataWidth key state := by
  rw [WordHashCommonBackendCPUCallback.run_state,WordHashCommonMetadataMachine.execute_erasure]
  dsimp only [WordHashCommonBackendCPUCallback.called,WordHashCommonBackendCPUCallback.restored,callback]
  rw [invoke_erasure,WordHashCommonMetadataMachine.execute_erasure]

end DynamicLexBFS.WordHashCommonROMNativeRuntime
