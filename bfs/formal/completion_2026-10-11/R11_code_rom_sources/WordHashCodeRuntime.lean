import WordHashCodeCompile
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCodeRuntime
open WordHashLookupPacket (Word word word_value)
open WordHashCompiledBody (State Program)
open WordHashCodeMachine (Cell ROM Machine Path Inside step)

def cellWork {width : Nat} : Cell width → Nat
  | .expression instruction _ => (WordHashExpressionRegisters.instructionTrace instruction).length+32
  | _ => 32

theorem cell_bound {width : Nat} (cell : Cell width) : cellWork cell≤64 := by
  cases cell with
  | expression instruction next =>
    cases instruction with
    | binary operation => cases operation <;> simp only [cellWork,WordHashExpressionRegisters.instructionTrace,List.length_cons,List.length_nil] <;> omega
    | literal | register | load => simp only [cellWork,WordHashExpressionRegisters.instructionTrace,List.length_cons,List.length_nil] <;> omega
  | halt | assign | store | jump | branch => change 32≤64;omega

-- Observer of actual ROM fetches, word-PC steps and finite-word fuel changes.
-- Fixed opcode/control allowances are abstract units, pending word serialization.
def profile {width slots : Nat} (rom : ROM width) (stop fuel : Word width) (state : Machine width slots) : Machine width slots × Nat :=
  if state.pc=stop then (state,1)
  else if fuel.val=0 then (state,1)
  else
    let tail:=profile rom stop (word width (fuel.val-1)) (step rom state)
    (tail.1,cellWork (rom state.pc)+tail.2)
termination_by fuel.val
decreasing_by
  rw [word_value width _ (by have h:=fuel.isLt;omega)]
  omega

theorem profile_erasure {width slots : Nat} (rom : ROM width) (stop fuel : Word width) (state : Machine width slots) :
    (profile rom stop fuel state).1=WordHashCodeMachine.run rom stop fuel state := by
  rw [profile,WordHashCodeMachine.run]
  split
  · rfl
  · split
    · rfl
    · exact profile_erasure rom stop _ _
termination_by fuel.val
decreasing_by
  rw [word_value width _ (by have h:=fuel.isLt;omega)]
  omega

theorem profile_path {width slots : Nat} (rom : ROM width) (allowed : Word width → Prop) (stop fuel : Word width)
    {n : Nat} {initial final : Machine width slots} (path : Path rom allowed n initial final)
    (outside : ∀ pc,allowed pc → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val) :
    (profile rom stop fuel initial).2≤64*n+1 := by
  induction path generalizing fuel with
  | nil state => rw [profile,ite_eq_left finished];omega
  | @cons n state final here tail ih =>
    have hn:=outside state.pc here
    have hf : fuel.val≠0 := by omega
    have hv : (word width (fuel.val-1)).val=fuel.val-1 := word_value width _ (by have h:=fuel.isLt;omega)
    have ht:=ih (word width (fuel.val-1)) finished (by rw [hv];omega)
    have hc:=cell_bound (rom state.pc)
    rw [profile,ite_eq_right hn,ite_eq_right hf]
    change cellWork (rom state.pc)+(profile rom stop (word width (fuel.val-1)) (step rom state)).2≤_
    omega

structure Prepared (width : Nat) where
  rom : ROM width
  stop : Word width
  fuel : Word width

-- Construction is separate from invocation. Invoke does not call compile,
-- install, traverse a Program tree, or construct expression instruction lists.
def prepare {width : Nat} (program : Program width) : Prepared width :=
  let stop:=word width (WordHashCodeCompile.size program)
  ⟨WordHashCodeMachine.image (WordHashCodeCompile.compile 0 stop program),stop,stop⟩

def invoke {width slots : Nat} (prepared : Prepared width) (state : State width slots) : Machine width slots × Nat :=
  profile prepared.rom prepared.stop prepared.fuel ⟨state,word width 0⟩

theorem invoke_erasure {width slots : Nat} (program : Program width) (state : State width slots) :
    (invoke (prepare program) state).1=WordHashCodeCompile.execute program state := profile_erasure _ _ _ _

theorem invoke_correct {width slots : Nat} (program : Program width) (state : State width slots)
    (fits : WordHashCodeCompile.size program<2^width) :
    (invoke (prepare program) state).1=⟨WordHashCompiledBody.run program state,word width (WordHashCodeCompile.size program)⟩ := by
  exact (invoke_erasure _ _).trans (WordHashCodeCompile.execute_correct _ _ fits)

theorem invoke_cost {width slots : Nat} (program : Program width) (state : State width slots)
    (fits : WordHashCodeCompile.size program<2^width) :
    (invoke (prepare program) state).2≤64*(WordHashCompiledBody.selected program state).2+1 := by
  let stop:=word width (WordHashCodeCompile.size program)
  let cells:=WordHashCodeCompile.compile 0 stop program
  let rom:=WordHashCodeMachine.image cells
  have loaded:=WordHashCodeMachine.image_loaded cells (by simp only [cells,WordHashCodeCompile.compile_length];exact fits)
  have path:=WordHashCodeCompile.compile_path rom 0 stop program state loaded (by omega)
  have hs : stop.val=WordHashCodeCompile.size program := word_value width _ fits
  have hp:=profile_path rom (Inside 0 (WordHashCodeCompile.size program)) stop stop path
    (by intro pc hi he;have hv:=congrArg Fin.val he;rw [hs] at hv;obtain ⟨_,hh⟩:=hi;omega)
    rfl (by rw [hs];exact WordHashCodeCompile.visits_size program state)
  have hv:=WordHashCodeCompile.visits_selected program state
  exact Nat.le_trans hp (by omega)

theorem ABI_correct_cost {width : Nat} (code : WordHashMachineABI.Code)
    (state : State width (WordHashCompiledBody.need code))
    (fits : WordHashCodeCompile.size (WordHashCompiledBody.compile width code)<2^width) :
    (invoke (prepare (WordHashCompiledBody.compile width code)) state).1.core.store=WordHashFlatABI.run code state.store ∧
      (invoke (prepare (WordHashCompiledBody.compile width code)) state).2≤64*(WordHashFlatABI.charged code state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledBody.compile width code) state fits
  have hc:=invoke_cost (WordHashCompiledBody.compile width code) state fits
  rw [WordHashCompiledBody.compile_selected _ _ (by omega)] at hc
  exact ⟨(congrArg (fun result=>result.core.store) he).trans (WordHashCompiledBody.compile_correct _ _ (by omega)),hc⟩

theorem caller_correct_cost {width : Nat} (code : WordHashCallerIR.Code) (state : State width 1)
    (fits : WordHashCodeCompile.size (WordHashCompiledCaller.compile width code)<2^width) :
    (invoke (prepare (WordHashCompiledCaller.compile width code)) state).1.core.store=WordHashFlatCaller.run code state.store ∧
      (invoke (prepare (WordHashCompiledCaller.compile width code)) state).2≤64*(WordHashFlatCaller.charged code state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledCaller.compile width code) state fits
  have hc:=invoke_cost (WordHashCompiledCaller.compile width code) state fits
  rw [WordHashCompiledCaller.compile_selected _ _ (by omega)] at hc
  exact ⟨(congrArg (fun result=>result.core.store) he).trans (WordHashCompiledCaller.compile_correct _ _ (by omega)),hc⟩

theorem kernel_correct_cost {width : Nat} (entry : WordHashBankFootprint.Kernel)
    (state : State width WordHashCompiledCatalog.scratch)
    (fits : WordHashCodeCompile.size (WordHashCompiledCatalog.program width entry)<2^width) :
    (invoke (prepare (WordHashCompiledCatalog.program width entry)) state).1.core.store=WordHashInteriorStore.run (WordHashBankFootprint.code entry) state.store ∧
      (invoke (prepare (WordHashCompiledCatalog.program width entry)) state).2≤64*(WordHashInteriorStore.charged (WordHashBankFootprint.code entry) state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledCatalog.program width entry) state fits
  have hc:=invoke_cost (WordHashCompiledCatalog.program width entry) state fits
  rw [WordHashCompiledCatalog.kernel_selected] at hc
  have hs:=WordHashCompiledBody.compile_correct (WordHashInteriorLanguage.program (WordHashBankFootprint.code entry)) state
    (by have hh:=WordHashCompiledCatalog.kernel_need entry;omega)
  exact ⟨(congrArg (fun result=>result.core.store) he).trans hs,hc⟩

end DynamicLexBFS.WordHashCodeRuntime
