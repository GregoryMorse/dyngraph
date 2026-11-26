module
public import WordHashCommonFrontends
public import WordHashPreparationShape

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonSource
open WordHashCommonLayout (Layout)
open WordHashCommonRAM (Memory Typed Rep)

inductive Source where
  | ABI (code : WordHashMachineABI.Code)
  | caller (code : WordHashCallerIR.Code)

def compile (dataWidth : Nat) : Source → WordHashCompiledBody.Program dataWidth
  | .ABI code => WordHashCompiledBody.compile dataWidth code
  | .caller code => WordHashCompiledCaller.compile dataWidth code

def size : Source → Nat
  | .ABI code => WordHashPreparationShape.size (WordHashPreparationShape.sourceShape code)
  | .caller code => WordHashPreparationShape.size (WordHashPreparationShape.callerShape code)

def scratch : Source → Nat
  | .ABI code => WordHashCompiledBody.need code
  | .caller _ => 1

def reference {dataWidth : Nat} (source : Source) (store : WordHashFlatCaller.Store dataWidth) :=
  match source with
  | .ABI code => WordHashSourcePreparation.ABI code store
  | .caller code => WordHashSourcePreparation.caller code store

theorem compiled_size (dataWidth : Nat) (source : Source) : WordHashCodeCompile.size (compile dataWidth source)=size source := by
  cases source with
  | ABI code =>
    have h:=(WordHashPreparationShape.shape_metrics (WordHashCompiledBody.compile dataWidth code)).1
    rw [WordHashPreparationShape.compile_shape] at h
    exact h
  | caller code =>
    have h:=(WordHashPreparationShape.shape_metrics (WordHashCompiledCaller.compile dataWidth code)).1
    rw [(WordHashPreparationShape.callerCompile_metrics dataWidth code).2] at h
    exact h

theorem native_correct (layout : Layout) (source : Source) (memory : Memory layout) (state : Typed layout)
    (h : Rep layout memory state) (hs : scratch source≤layout.slots)
    (room : size source≤layout.length) (fits : size source<2^layout.addressWidth) :
    WordHashCommonFrontends.project layout (WordHashCommonInvoke.invoke layout (compile layout.dataWidth source) memory)=
      (reference source state.core.store).1 := by
  cases source with
  | ABI code =>
    exact WordHashCommonFrontends.ABI_source layout code memory state h (by change WordHashCompiledBody.need code≤layout.slots at hs;omega)
      (by rw [←compiled_size layout.dataWidth (.ABI code)] at room;exact room)
      (by rw [←compiled_size layout.dataWidth (.ABI code)] at fits;exact fits)
  | caller code =>
    exact WordHashCommonFrontends.caller_source layout code memory state h (by change 1≤layout.slots at hs;omega)
      (by rw [←compiled_size layout.dataWidth (.caller code)] at room;exact room)
      (by rw [←compiled_size layout.dataWidth (.caller code)] at fits;exact fits)

end DynamicLexBFS.WordHashCommonSource
