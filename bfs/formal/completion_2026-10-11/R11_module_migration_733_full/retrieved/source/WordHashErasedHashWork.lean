module
public import WordHashErasedWordProgram
public import WordHashHashWork

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedHashWork
open WordHashLookupPacket WordHashWordProgram WordHashSeedMetadata
def execute {width : Nat} (metadata : Params width) (register : WordHashScalarLanguage.Reg) (state : Machine width) : Word width :=
  let product:=WordHashErasedWordProgram.evaluate (WordHashHashWork.context metadata) state (.multiply (.metadata .start) (.register register))
  let shift:=WordHashErasedWordProgram.evaluate (WordHashHashWork.context metadata) state (.subtract (.literal width) (.metadata .capacity))
  word width (product.val/(2^shift.val))
theorem execute_erasure {width : Nat} (metadata : Params width) (register : WordHashScalarLanguage.Reg) (state : Machine width) :
    execute metadata register state=(WordHashHashWork.execute metadata register state).1 := by
  simp only [execute,WordHashHashWork.execute,WordHashErasedWordProgram.evaluate_erasure,WordHashMultiplyShift.high]
def prepare {width : Nat} (metadata : Params width) (register : WordHashScalarLanguage.Reg) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with query:=execute metadata register state}}
theorem prepare_erasure {width : Nat} (metadata : Params width) (register : WordHashScalarLanguage.Reg) (state : Machine width) :
    prepare metadata register state=(WordHashHashWork.prepare metadata register state).1 := by
  simp only [prepare,WordHashHashWork.prepare,execute_erasure]
end DynamicLexBFS.WordHashErasedHashWork
