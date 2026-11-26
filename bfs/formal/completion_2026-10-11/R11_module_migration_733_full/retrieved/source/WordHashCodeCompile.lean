module
public import WordHashCodeMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCodeCompile
open WordHashLookupPacket (Word word word_value)
open WordHashCompiledBody (State Program prepare)
open WordHashCodeMachine (Cell ROM Machine Path Loaded Inside step)

def expressions (width start : Nat) : List (WordHashExpressionRegisters.Instruction width) → List (Cell width)
  | [] => []
  | head::rest => .expression head (word width (start+1))::expressions width (start+1) rest

theorem expression_length (width start : Nat) (code : List (WordHashExpressionRegisters.Instruction width)) :
    (expressions width start code).length=code.length := by
  induction code generalizing start with
  | nil => rfl
  | cons head rest ih => simp only [expressions,List.length_cons,ih]

def size {width : Nat} : Program width → Nat
  | .skip => 1
  | .assign _ code | .store code => code.length+1
  | .sequence first second => size first+size second
  | .branch _ code yes no => code.length+1+size yes+size no

theorem size_positive {width : Nat} (program : Program width) : 0<size program := by
  induction program <;> simp only [size] <;> omega

def compile {width : Nat} (start : Nat) (exit : Word width) : Program width → List (Cell width)
  | .skip => [.jump exit]
  | .assign location code => expressions width start code++[.assign location exit]
  | .store code => expressions width start code++[.store exit]
  | .sequence first second =>
    compile start (word width (start+size first)) first++compile (start+size first) exit second
  | .branch comparison code yes no =>
    expressions width start code++
      (.branch comparison (word width (start+code.length+1)) (word width (start+code.length+1+size yes))::
        (compile (start+code.length+1) exit yes++compile (start+code.length+1+size yes) exit no))

theorem compile_length {width : Nat} (start : Nat) (exit : Word width) (program : Program width) :
    (compile start exit program).length=size program := by
  induction program generalizing start exit with
  | skip => rfl
  | assign | store => simp only [compile,List.length_append,expression_length,List.length_cons,List.length_nil,size]
  | sequence first second ihf ihs => simp only [compile,List.length_append,ihf,ihs,size]
  | branch comparison code yes no ihy ihn =>
    simp only [compile,List.length_append,List.length_cons,expression_length,ihy,ihn,size];omega

def visits {width slots : Nat} : Program width → State width slots → Nat
  | .skip,_ => 1
  | .assign _ code,_ | .store code,_ => code.length+1
  | .sequence first second,state => visits first state+visits second (WordHashCompiledBody.run first state)
  | .branch comparison code yes no,state =>
    let ready:=prepare code state
    code.length+1+(if WordHashCompiledBody.checked comparison ready then visits yes ready else visits no ready)

theorem visits_size {width slots : Nat} (program : Program width) (state : State width slots) : visits program state≤size program := by
  induction program generalizing state with
  | skip | assign | store => exact Nat.le_refl _
  | sequence first second ihf ihs =>
    have hf:=ihf state;have hs:=ihs (WordHashCompiledBody.run first state)
    simp only [visits,size];omega
  | branch comparison code yes no ihy ihn =>
    have hy:=ihy (prepare code state);have hn:=ihn (prepare code state)
    simp only [visits,size];split <;> omega

theorem visits_selected {width slots : Nat} (program : Program width) (state : State width slots) :
    visits program state≤(WordHashCompiledBody.selected program state).2 := by
  induction program generalizing state with
  | skip => exact Nat.le_refl _
  | assign location code | store code =>
    have h:=WordHashExpressionRegisters.length_le_work code
    simp only [visits,WordHashCompiledBody.selected];omega
  | sequence first second ihf ihs =>
    have hf:=ihf state;have hs:=ihs (WordHashCompiledBody.run first state)
    rw [←WordHashCompiledBody.selected_erasure] at hs
    simp only [visits,WordHashCompiledBody.selected]
    simp only [←WordHashCompiledBody.selected_erasure]
    omega
  | branch comparison code yes no ihy ihn =>
    have hl:=WordHashExpressionRegisters.length_le_work code
    have hy:=ihy (prepare code state);have hn:=ihn (prepare code state)
    simp only [visits,WordHashCompiledBody.selected];split <;> omega

theorem expression_path {width slots : Nat} (rom : ROM width) (start : Nat)
    (code : List (WordHashExpressionRegisters.Instruction width)) (state : State width slots)
    (loaded : Loaded rom start (expressions width start code)) (fits : start+code.length<2^width) :
    Path rom (Inside start code.length) code.length ⟨state,word width start⟩
      ⟨prepare code state,word width (start+code.length)⟩ := by
  induction code generalizing start state with
  | nil => exact Path.nil _
  | cons head rest ih =>
    let next : State width slots := {state with scratch:=WordHashExpressionRegisters.execute state.store head state.scratch}
    have tail:=ih (start+1) next loaded.2 (by simp only [List.length_cons] at fits;omega)
    have widened:=WordHashCodeMachine.path_mono rom _ (Inside start (rest.length+1))
      (fun pc hp=>WordHashCodeMachine.inside_weaken (start+1) rest.length start (rest.length+1) (by omega) (by omega) pc hp) tail
    have hs : step rom (⟨state,word width start⟩ : Machine width slots)=⟨next,word width (start+1)⟩ := by
      rw [step,loaded.1]
    have hp:=Path.cons (WordHashCodeMachine.inside_start start (rest.length+1) (by omega)
      (by simp only [List.length_cons] at fits;exact fits)) (by rw [hs];exact widened)
    have he : start+1+rest.length=start+(rest.length+1) := by omega
    simpa only [List.length_cons,he,prepare,WordHashExpressionRegisters.run,next] using hp

theorem one_path {width slots : Nat} (rom : ROM width) (start extent : Nat) (initial final : Machine width slots)
    (here : Inside start extent initial.pc) (hs : step rom initial=final) : Path rom (Inside start extent) 1 initial final := by
  exact Path.cons here (by rw [hs];exact Path.nil _)

theorem compile_path {width slots : Nat} (rom : ROM width) (start : Nat) (exit : Word width)
    (program : Program width) (state : State width slots)
    (loaded : Loaded rom start (compile start exit program)) (fits : start+size program<2^width) :
    Path rom (Inside start (size program)) (visits program state) ⟨state,word width start⟩
      ⟨WordHashCompiledBody.run program state,exit⟩ := by
  induction program generalizing start exit state with
  | skip =>
    exact one_path rom start 1 _ _ (WordHashCodeMachine.inside_start start 1 (by omega) fits)
      (by rw [step,loaded.1];rfl)
  | assign location code =>
    have parts:=(WordHashCodeMachine.loaded_append rom start _ _).mp loaded
    have htail : rom (word width (start+code.length))=.assign location exit := by
      simpa only [expression_length] using parts.2.1
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1)<2^width at fits;omega)
    have widened:=WordHashCodeMachine.path_mono rom _ (Inside start (code.length+1))
      (fun pc hp=>WordHashCodeMachine.inside_weaken start code.length start (code.length+1) (by omega) (by omega) pc hp) first
    have last:=one_path rom start (code.length+1) (⟨prepare code state,word width (start+code.length)⟩ : Machine width slots)
      ⟨WordHashCompiledBody.assigned location (prepare code state),exit⟩
      (by unfold Inside;rw [word_value width _ (by change start+(code.length+1)<2^width at fits;omega)];constructor <;> omega)
      (by rw [step,htail])
    exact WordHashCodeMachine.path_trans rom _ widened last
  | store code =>
    have parts:=(WordHashCodeMachine.loaded_append rom start _ _).mp loaded
    have htail : rom (word width (start+code.length))=.store exit := by
      simpa only [expression_length] using parts.2.1
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1)<2^width at fits;omega)
    have widened:=WordHashCodeMachine.path_mono rom _ (Inside start (code.length+1))
      (fun pc hp=>WordHashCodeMachine.inside_weaken start code.length start (code.length+1) (by omega) (by omega) pc hp) first
    have last:=one_path rom start (code.length+1) (⟨prepare code state,word width (start+code.length)⟩ : Machine width slots)
      ⟨WordHashCompiledBody.stored (prepare code state),exit⟩
      (by unfold Inside;rw [word_value width _ (by change start+(code.length+1)<2^width at fits;omega)];constructor <;> omega)
      (by rw [step,htail])
    exact WordHashCodeMachine.path_trans rom _ widened last
  | sequence first second ihf ihs =>
    have parts:=(WordHashCodeMachine.loaded_append rom start _ _).mp loaded
    have hsecond : Loaded rom (start+size first) (compile (start+size first) exit second) := by
      simpa only [compile_length] using parts.2
    have pf:=ihf start (word width (start+size first)) state parts.1 (by change start+(size first+size second)<2^width at fits;omega)
    have ps:=ihs (start+size first) exit (WordHashCompiledBody.run first state) hsecond
      (by change start+(size first+size second)<2^width at fits;omega)
    have wf:=WordHashCodeMachine.path_mono rom _ (Inside start (size first+size second))
      (fun pc hp=>WordHashCodeMachine.inside_weaken start (size first) start (size first+size second) (by omega) (by omega) pc hp) pf
    have ws:=WordHashCodeMachine.path_mono rom _ (Inside start (size first+size second))
      (fun pc hp=>WordHashCodeMachine.inside_weaken (start+size first) (size second) start (size first+size second) (by omega) (by omega) pc hp) ps
    exact WordHashCodeMachine.path_trans rom _ wf ws
  | branch comparison code yes no ihy ihn =>
    have parts:=(WordHashCodeMachine.loaded_append rom start _ _).mp loaded
    have rest : Loaded rom (start+code.length)
        (.branch comparison (word width (start+code.length+1)) (word width (start+code.length+1+size yes))::
          (compile (start+code.length+1) exit yes++compile (start+code.length+1+size yes) exit no)) := by
      simpa only [expression_length] using parts.2
    have branches:=(WordHashCodeMachine.loaded_append rom (start+code.length+1) _ _).mp rest.2
    have hno : Loaded rom (start+code.length+1+size yes) (compile (start+code.length+1+size yes) exit no) := by
      simpa only [compile_length] using branches.2
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1+size yes+size no)<2^width at fits;omega)
    have widened:=WordHashCodeMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
      (fun pc hp=>WordHashCodeMachine.inside_weaken start code.length start (size (.branch comparison code yes no))
        (by omega) (by unfold size;omega) pc hp) first
    have here : Inside start (size (.branch comparison code yes no)) (word width (start+code.length)) := by
      unfold Inside;rw [word_value width _ (by change start+(code.length+1+size yes+size no)<2^width at fits;omega)]
      unfold size;constructor <;> omega
    by_cases hc : WordHashCompiledBody.checked comparison (prepare code state)=true
    · have branchStep:=one_path rom start (size (.branch comparison code yes no))
        (⟨prepare code state,word width (start+code.length)⟩ : Machine width slots)
        ⟨prepare code state,word width (start+code.length+1)⟩ here
        (by simp only [step,rest.1,hc,ite_true])
      have py:=ihy (start+code.length+1) exit (prepare code state) branches.1
        (by change start+(code.length+1+size yes+size no)<2^width at fits;omega)
      have wy:=WordHashCodeMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
        (fun pc hp=>WordHashCodeMachine.inside_weaken (start+code.length+1) (size yes) start (size (.branch comparison code yes no))
          (by omega) (by change start+code.length+1+size yes≤start+(code.length+1+size yes+size no);omega) pc hp) py
      have whole:=WordHashCodeMachine.path_trans rom _ (WordHashCodeMachine.path_trans rom _ widened branchStep) wy
      simpa only [visits,WordHashCompiledBody.run,hc,ite_true] using whole
    · have hf : WordHashCompiledBody.checked comparison (prepare code state)=false := Bool.eq_false_iff.mpr hc
      have branchStep:=one_path rom start (size (.branch comparison code yes no))
        (⟨prepare code state,word width (start+code.length)⟩ : Machine width slots)
        ⟨prepare code state,word width (start+code.length+1+size yes)⟩ here
        (by simp only [step,rest.1,hf,Bool.false_eq_true,ite_false])
      have pn:=ihn (start+code.length+1+size yes) exit (prepare code state) hno
        (by change start+(code.length+1+size yes+size no)<2^width at fits;omega)
      have wn:=WordHashCodeMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
        (fun pc hp=>WordHashCodeMachine.inside_weaken (start+code.length+1+size yes) (size no) start (size (.branch comparison code yes no))
          (by omega) (by change start+code.length+1+size yes+size no≤start+(code.length+1+size yes+size no);omega) pc hp) pn
      have whole:=WordHashCodeMachine.path_trans rom _ (WordHashCodeMachine.path_trans rom _ widened branchStep) wn
      simpa only [visits,WordHashCompiledBody.run,hf,Bool.false_eq_true,ite_false] using whole

def execute {width slots : Nat} (program : Program width) (state : State width slots) : Machine width slots :=
  let stop:=word width (size program)
  let rom:=WordHashCodeMachine.image (compile 0 stop program)
  WordHashCodeMachine.run rom stop (word width (size program)) ⟨state,word width 0⟩

theorem execute_correct {width slots : Nat} (program : Program width) (state : State width slots) (fits : size program<2^width) :
    execute program state=⟨WordHashCompiledBody.run program state,word width (size program)⟩ := by
  let stop:=word width (size program)
  let cells:=compile 0 stop program
  let rom:=WordHashCodeMachine.image cells
  have loaded:=WordHashCodeMachine.image_loaded cells (by simp only [cells,compile_length];exact fits)
  have path:=compile_path rom 0 stop program state loaded (by omega)
  have hs : stop.val=size program := word_value width _ fits
  exact WordHashCodeMachine.run_path rom (Inside 0 (size program)) stop (word width (size program)) path
    (by intro pc hp he;have hv:=congrArg Fin.val he;rw [hs] at hv;obtain ⟨_,hh⟩:=hp;omega)
    rfl (by rw [word_value width _ fits];exact visits_size program state)

end DynamicLexBFS.WordHashCodeCompile
