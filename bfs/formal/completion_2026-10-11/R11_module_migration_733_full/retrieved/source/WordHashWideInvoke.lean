module
public import WordHashWideCompile

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashWideInvoke
open WordHashLookupPacket (Word word word_value)
open WordHashCompiledBody (State Program)
open WordHashWideMachine (Cell ROM Machine Path Inside step)

def cellWork {width addressWidth : Nat} : Cell width addressWidth → Nat
  | .expression instruction _ => (WordHashExpressionRegisters.instructionTrace instruction).length+32
  | _ => 32

theorem cell_bound {width addressWidth : Nat} (cell : Cell width addressWidth) : cellWork cell≤64 := by
  cases cell with
  | expression instruction next =>
    cases instruction with
    | binary operation => cases operation <;> simp only [cellWork,WordHashExpressionRegisters.instructionTrace,List.length_cons,List.length_nil] <;> omega
    | literal | register | load => simp only [cellWork,WordHashExpressionRegisters.instructionTrace,List.length_cons,List.length_nil] <;> omega
  | halt | assign | store | jump | branch => change 32≤64;omega

-- Observer of actual ROM fetches, word-PC steps and finite-word fuel changes.
-- Fixed opcode/control allowances are abstract units, pending word serialization.
def profile {width addressWidth slots : Nat} (rom : ROM width addressWidth) (stop fuel : Word addressWidth) (state : Machine width slots addressWidth) : Machine width slots addressWidth × Nat :=
  if state.pc=stop then (state,1)
  else if fuel.val=0 then (state,1)
  else
    let tail:=profile rom stop (word addressWidth (fuel.val-1)) (step rom state)
    (tail.1,cellWork (rom state.pc)+tail.2)
termination_by fuel.val
decreasing_by
  rw [word_value addressWidth _ (by have h:=fuel.isLt;omega)]
  omega

theorem profile_erasure {width addressWidth slots : Nat} (rom : ROM width addressWidth) (stop fuel : Word addressWidth) (state : Machine width slots addressWidth) :
    (profile rom stop fuel state).1=WordHashWideMachine.run rom stop fuel state := by
  rw [profile,WordHashWideMachine.run]
  split
  · rfl
  · split
    · rfl
    · exact profile_erasure rom stop _ _
termination_by fuel.val
decreasing_by
  rw [word_value addressWidth _ (by have h:=fuel.isLt;omega)]
  omega

theorem profile_path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (allowed : Word addressWidth → Prop) (stop fuel : Word addressWidth)
    {n : Nat} {initial final : Machine width slots addressWidth} (path : Path rom allowed n initial final)
    (outside : ∀ pc,allowed pc → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val) :
    (profile rom stop fuel initial).2≤64*n+1 := by
  induction path generalizing fuel with
  | nil state => rw [profile,ite_eq_left finished];omega
  | @cons n state final here tail ih =>
    have hn:=outside state.pc here
    have hf : fuel.val≠0 := by omega
    have hv : (word addressWidth (fuel.val-1)).val=fuel.val-1 := word_value addressWidth _ (by have h:=fuel.isLt;omega)
    have ht:=ih (word addressWidth (fuel.val-1)) finished (by rw [hv];omega)
    have hc:=cell_bound (rom state.pc)
    rw [profile,ite_eq_right hn,ite_eq_right hf]
    change cellWork (rom state.pc)+(profile rom stop (word addressWidth (fuel.val-1)) (step rom state)).2≤_
    omega

structure Prepared (width addressWidth : Nat) where
  rom : ROM width addressWidth
  stop : Word addressWidth
  fuel : Word addressWidth

-- Construction is separate from invocation. Invoke does not call compile,
-- install, traverse a Program tree, or construct expression instruction lists.
def prepare {width addressWidth : Nat} (program : Program width) : Prepared width addressWidth :=
  let stop:=word addressWidth (WordHashCodeCompile.size program)
  ⟨WordHashWideMachine.image (WordHashWideCompile.compile 0 stop program),stop,stop⟩

def invoke {width addressWidth slots : Nat} (prepared : Prepared width addressWidth) (state : State width slots) : Machine width slots addressWidth × Nat :=
  profile prepared.rom prepared.stop prepared.fuel ⟨state,word addressWidth 0⟩

def runPrepared {width addressWidth slots : Nat} (prepared : Prepared width addressWidth) (state : State width slots) : Machine width slots addressWidth :=
  WordHashWideMachine.run prepared.rom prepared.stop prepared.fuel ⟨state,word addressWidth 0⟩

theorem invoke_run {width addressWidth slots : Nat} (prepared : Prepared width addressWidth) (state : State width slots) :
    (invoke prepared state).1=runPrepared prepared state := profile_erasure _ _ _ _

theorem invoke_erasure {width addressWidth slots : Nat} (program : Program width) (state : State width slots) :
    (invoke (prepare (addressWidth:=addressWidth) program) state).1=WordHashWideCompile.execute program state := profile_erasure _ _ _ _

theorem invoke_correct {width addressWidth slots : Nat} (program : Program width) (state : State width slots)
    (fits : WordHashCodeCompile.size program<2^addressWidth) :
    (invoke (prepare (addressWidth:=addressWidth) program) state).1=⟨WordHashCompiledBody.run program state,word addressWidth (WordHashCodeCompile.size program)⟩ := by
  exact (invoke_erasure _ _).trans (WordHashWideCompile.execute_correct _ _ fits)

theorem invoke_cost {width addressWidth slots : Nat} (program : Program width) (state : State width slots)
    (fits : WordHashCodeCompile.size program<2^addressWidth) :
    (invoke (prepare (addressWidth:=addressWidth) program) state).2≤64*(WordHashCompiledBody.selected program state).2+1 := by
  let stop:=word addressWidth (WordHashCodeCompile.size program)
  let cells:=WordHashWideCompile.compile 0 stop program
  let rom:=WordHashWideMachine.image cells
  have loaded:=WordHashWideMachine.image_loaded cells (by simp only [cells,WordHashWideCompile.compile_length];exact fits)
  have path:=WordHashWideCompile.compile_path rom 0 stop program state loaded (by omega)
  have hs : stop.val=WordHashCodeCompile.size program := word_value addressWidth _ fits
  have hp:=profile_path rom (Inside 0 (WordHashCodeCompile.size program)) stop stop path
    (by intro pc hi he;have hv:=congrArg Fin.val he;rw [hs] at hv;obtain ⟨_,hh⟩:=hi;omega)
    rfl (by rw [hs];exact WordHashCodeCompile.visits_size program state)
  have hv:=WordHashCodeCompile.visits_selected program state
  exact Nat.le_trans hp (by omega)

theorem ABI_correct_cost {width addressWidth : Nat} (code : WordHashMachineABI.Code)
    (state : State width (WordHashCompiledBody.need code))
    (fits : WordHashCodeCompile.size (WordHashCompiledBody.compile width code)<2^addressWidth) :
    (invoke (prepare (addressWidth:=addressWidth) (WordHashCompiledBody.compile width code)) state).1.core.store=WordHashFlatABI.run code state.store ∧
      (invoke (prepare (addressWidth:=addressWidth) (WordHashCompiledBody.compile width code)) state).2≤64*(WordHashFlatABI.charged code state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledBody.compile width code) state fits
  have hc:=invoke_cost (WordHashCompiledBody.compile width code) state fits
  rw [WordHashCompiledBody.compile_selected _ _ (by omega)] at hc
  exact ⟨(congrArg (fun result=>result.core.store) he).trans (WordHashCompiledBody.compile_correct _ _ (by omega)),hc⟩

theorem caller_correct_cost {width addressWidth : Nat} (code : WordHashCallerIR.Code) (state : State width 1)
    (fits : WordHashCodeCompile.size (WordHashCompiledCaller.compile width code)<2^addressWidth) :
    (invoke (prepare (addressWidth:=addressWidth) (WordHashCompiledCaller.compile width code)) state).1.core.store=WordHashFlatCaller.run code state.store ∧
      (invoke (prepare (addressWidth:=addressWidth) (WordHashCompiledCaller.compile width code)) state).2≤64*(WordHashFlatCaller.charged code state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledCaller.compile width code) state fits
  have hc:=invoke_cost (WordHashCompiledCaller.compile width code) state fits
  rw [WordHashCompiledCaller.compile_selected _ _ (by omega)] at hc
  exact ⟨(congrArg (fun result=>result.core.store) he).trans (WordHashCompiledCaller.compile_correct _ _ (by omega)),hc⟩

end DynamicLexBFS.WordHashWideInvoke
