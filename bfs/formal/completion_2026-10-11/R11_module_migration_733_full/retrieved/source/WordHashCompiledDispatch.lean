module
public import WordHashWideInvoke

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCompiledDispatch
open WordHashLookupPacket (Word word)
open WordHashFlatCaller (Store)
open WordHashCompiledBody (State Program)

-- Data words keep their original width. Fixed-program control gets enough
-- finite bits by construction; there is no narrow-width reference fallback.
-- Common-word encoding and its constant overhead remain representation work.
def addressWidth {width : Nat} (program : Program width) : Nat := width+WordHashCodeCompile.size program+8

theorem power_room (n : Nat) : n<2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp:=Nat.two_pow_pos (n+1)
    omega

theorem address_fits {width : Nat} (program : Program width) : WordHashCodeCompile.size program<2^(addressWidth program) := by
  have h:=power_room (WordHashCodeCompile.size program)
  have hp : 1≤2^(width+7) := by have hh:=Nat.two_pow_pos (width+7);omega
  have hm:=Nat.mul_le_mul_left (2^(WordHashCodeCompile.size program+1)) hp
  have he : addressWidth program=(WordHashCodeCompile.size program+1)+(width+7) := by unfold addressWidth;omega
  rw [he,Nat.pow_add]
  simp only [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

def ABI {width : Nat} (code : WordHashMachineABI.Code) (store : Store width) : Store width :=
  let program:=WordHashCompiledBody.compile width code
  let initial : State width (WordHashCompiledBody.need code) := ⟨store,fun _=>word width 0⟩
  let prepared:=WordHashWideInvoke.prepare (addressWidth:=addressWidth program) program
  (WordHashWideInvoke.runPrepared prepared initial).core.store

def caller {width : Nat} (code : WordHashCallerIR.Code) (store : Store width) : Store width :=
  let program:=WordHashCompiledCaller.compile width code
  let initial : State width 1 := ⟨store,fun _=>word width 0⟩
  let prepared:=WordHashWideInvoke.prepare (addressWidth:=addressWidth program) program
  (WordHashWideInvoke.runPrepared prepared initial).core.store

def wordProgram {width : Nat} (code : WordHashWordProgram.Code) (store : Store width) : Store width :=
  ABI (WordHashInteriorLanguage.program code) store

theorem ABI_erasure {width : Nat} (code : WordHashMachineABI.Code) (store : Store width) :
    ABI code store=WordHashFlatABI.run code store := by
  have h:=(WordHashWideInvoke.ABI_correct_cost code (⟨store,fun _=>word width 0⟩ : State width (WordHashCompiledBody.need code))
    (address_fits (WordHashCompiledBody.compile width code))).1
  simpa only [ABI,WordHashWideInvoke.invoke_run] using h

theorem caller_erasure {width : Nat} (code : WordHashCallerIR.Code) (store : Store width) :
    caller code store=WordHashFlatCaller.run code store := by
  have h:=(WordHashWideInvoke.caller_correct_cost code (⟨store,fun _=>word width 0⟩ : State width 1)
    (address_fits (WordHashCompiledCaller.compile width code))).1
  simpa only [caller,WordHashWideInvoke.invoke_run] using h

theorem word_erasure {width : Nat} (code : WordHashWordProgram.Code) (store : Store width) :
    wordProgram code store=WordHashInteriorStore.run code store := ABI_erasure _ _

end DynamicLexBFS.WordHashCompiledDispatch
