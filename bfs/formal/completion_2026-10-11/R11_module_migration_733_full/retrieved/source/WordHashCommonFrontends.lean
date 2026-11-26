module
public import WordHashCommonInvoke
public import WordHashSourcePreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonFrontends
open WordHashCommonLayout (Layout)
open WordHashCommonRAM (Memory Typed Rep)

-- This is an abstraction map used only in theorems. Native invocation retains
-- the encoded memory; it does not traverse or decode a typed store at runtime.
def project (layout : Layout) (memory : Memory layout) : WordHashFlatCaller.Store layout.dataWidth :=
  ⟨fun location=>WordHashCommonWord.lower layout.dataWidth (memory (WordHashCommonLayout.registerAddress layout location)),
   fun address=>WordHashCommonWord.lower layout.dataWidth (memory (WordHashCommonRAM.data layout address))⟩

theorem project_rep {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state) :
    project layout memory=state.core.store := by
  have hr : (fun location=>WordHashCommonWord.lower layout.dataWidth (memory (WordHashCommonLayout.registerAddress layout location)))=
      state.core.store.registers := by
    funext location
    rw [h.registers]
    exact WordHashCommonWord.lower_embed _ _
  have hh : (fun address=>WordHashCommonWord.lower layout.dataWidth (memory (WordHashCommonRAM.data layout address)))=
      state.core.store.heap := by
    funext address
    rw [h.heap]
    exact WordHashCommonWord.lower_embed _ _
  change WordHashFlatCaller.Store.mk _ _=state.core.store
  rw [hr,hh]

theorem invoke_project (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (memory : Memory layout) (state : Typed layout) (h : Rep layout memory state)
    (room : WordHashCodeCompile.size program≤layout.length)
    (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    project layout (WordHashCommonInvoke.invoke layout program memory)=(WordHashCompiledBody.run program state.core).store :=
  project_rep (WordHashCommonInvoke.invoke_correct layout program memory state h room fits)

theorem ABI_source (layout : Layout) (code : WordHashMachineABI.Code) (memory : Memory layout) (state : Typed layout)
    (h : Rep layout memory state) (scratch : WordHashCompiledBody.need code≤layout.slots+1)
    (room : WordHashCodeCompile.size (WordHashCompiledBody.compile layout.dataWidth code)≤layout.length)
    (fits : WordHashCodeCompile.size (WordHashCompiledBody.compile layout.dataWidth code)<2^layout.addressWidth) :
    project layout (WordHashCommonInvoke.invoke layout (WordHashCompiledBody.compile layout.dataWidth code) memory)=
      (WordHashSourcePreparation.ABI code state.core.store).1 :=
  (invoke_project layout _ memory state h room fits).trans
    ((WordHashCompiledBody.compile_correct code state.core scratch).trans
      ((WordHashCompiledDispatch.ABI_erasure code state.core.store).symm.trans
        (WordHashSourcePreparation.ABI_erasure code state.core.store).symm))

theorem caller_source (layout : Layout) (code : WordHashCallerIR.Code) (memory : Memory layout) (state : Typed layout)
    (h : Rep layout memory state) (scratch : 2≤layout.slots+1)
    (room : WordHashCodeCompile.size (WordHashCompiledCaller.compile layout.dataWidth code)≤layout.length)
    (fits : WordHashCodeCompile.size (WordHashCompiledCaller.compile layout.dataWidth code)<2^layout.addressWidth) :
    project layout (WordHashCommonInvoke.invoke layout (WordHashCompiledCaller.compile layout.dataWidth code) memory)=
      (WordHashSourcePreparation.caller code state.core.store).1 :=
  (invoke_project layout _ memory state h room fits).trans
    ((WordHashCompiledCaller.compile_correct code state.core scratch).trans
      ((WordHashCompiledDispatch.caller_erasure code state.core.store).symm.trans
        (WordHashSourcePreparation.caller_erasure code state.core.store).symm))

theorem word_source (layout : Layout) (code : WordHashWordProgram.Code) (memory : Memory layout) (state : Typed layout)
    (h : Rep layout memory state) (scratch : WordHashCompiledBody.need (WordHashInteriorLanguage.program code)≤layout.slots+1)
    (room : WordHashCodeCompile.size (WordHashCompiledBody.compile layout.dataWidth (WordHashInteriorLanguage.program code))≤layout.length)
    (fits : WordHashCodeCompile.size (WordHashCompiledBody.compile layout.dataWidth (WordHashInteriorLanguage.program code))<2^layout.addressWidth) :
    project layout (WordHashCommonInvoke.invoke layout (WordHashCompiledBody.compile layout.dataWidth (WordHashInteriorLanguage.program code)) memory)=
      (WordHashSourcePreparation.wordProgram code state.core.store).1 := by
  have hcall:=ABI_source layout (WordHashInteriorLanguage.program code) memory state h scratch room fits
  rw [WordHashSourcePreparation.ABI_erasure] at hcall
  rw [WordHashSourcePreparation.word_erasure]
  exact hcall

def callerLayout (dataWidth : Nat) (code : WordHashCallerIR.Code) : Layout :=
  let program:=WordHashCompiledCaller.compile dataWidth code
  ⟨dataWidth,WordHashCompiledDispatch.addressWidth program,1,WordHashCodeCompile.size program⟩

theorem ABI_default (dataWidth : Nat) (code : WordHashMachineABI.Code)
    (memory : Memory (WordHashCommonLayout.ABI dataWidth code)) (state : Typed (WordHashCommonLayout.ABI dataWidth code))
    (h : Rep (WordHashCommonLayout.ABI dataWidth code) memory state) :
    project (WordHashCommonLayout.ABI dataWidth code)
      (WordHashCommonInvoke.invoke (WordHashCommonLayout.ABI dataWidth code) (WordHashCompiledBody.compile dataWidth code) memory)=
      (WordHashSourcePreparation.ABI code state.core.store).1 :=
  ABI_source _ code memory state h (Nat.le_succ _) (Nat.le_refl _) (WordHashCompiledDispatch.address_fits _)

theorem caller_default (dataWidth : Nat) (code : WordHashCallerIR.Code)
    (memory : Memory (callerLayout dataWidth code)) (state : Typed (callerLayout dataWidth code))
    (h : Rep (callerLayout dataWidth code) memory state) :
    project (callerLayout dataWidth code)
      (WordHashCommonInvoke.invoke (callerLayout dataWidth code) (WordHashCompiledCaller.compile dataWidth code) memory)=
      (WordHashSourcePreparation.caller code state.core.store).1 :=
  caller_source _ code memory state h (by change 2≤2;exact Nat.le_refl _) (Nat.le_refl _) (WordHashCompiledDispatch.address_fits _)

theorem word_default (dataWidth : Nat) (code : WordHashWordProgram.Code)
    (memory : Memory (WordHashCommonLayout.ABI dataWidth (WordHashInteriorLanguage.program code)))
    (state : Typed (WordHashCommonLayout.ABI dataWidth (WordHashInteriorLanguage.program code)))
    (h : Rep (WordHashCommonLayout.ABI dataWidth (WordHashInteriorLanguage.program code)) memory state) :
    project (WordHashCommonLayout.ABI dataWidth (WordHashInteriorLanguage.program code))
      (WordHashCommonInvoke.invoke (WordHashCommonLayout.ABI dataWidth (WordHashInteriorLanguage.program code))
        (WordHashCompiledBody.compile dataWidth (WordHashInteriorLanguage.program code)) memory)=
      (WordHashSourcePreparation.wordProgram code state.core.store).1 :=
  word_source _ code memory state h (Nat.le_succ _) (Nat.le_refl _) (WordHashCompiledDispatch.address_fits _)

end DynamicLexBFS.WordHashCommonFrontends
