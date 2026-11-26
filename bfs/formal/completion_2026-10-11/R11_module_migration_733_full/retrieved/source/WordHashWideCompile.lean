module
public import WordHashWideMachine
public import WordHashCodeCompile

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashWideCompile
open WordHashLookupPacket (Word word word_value)
open WordHashCompiledBody (State Program prepare)
open WordHashCodeCompile (size visits visits_size visits_selected)
open WordHashWideMachine (Cell ROM Machine Path Loaded Inside step)

def expressions (width addressWidth start : Nat) : List (WordHashExpressionRegisters.Instruction width) → List (Cell width addressWidth)
  | [] => []
  | head::rest => .expression head (word addressWidth (start+1))::expressions width addressWidth (start+1) rest

theorem expression_length (width addressWidth start : Nat) (code : List (WordHashExpressionRegisters.Instruction width)) :
    (expressions width addressWidth start code).length=code.length := by
  induction code generalizing start with
  | nil => rfl
  | cons head rest ih => simp only [expressions,List.length_cons,ih]

def compile {width addressWidth : Nat} (start : Nat) (exit : Word addressWidth) : Program width → List (Cell width addressWidth)
  | .skip => [.jump exit]
  | .assign location code => expressions width addressWidth start code++[.assign location exit]
  | .store code => expressions width addressWidth start code++[.store exit]
  | .sequence first second =>
    compile start (word addressWidth (start+size first)) first++compile (start+size first) exit second
  | .branch comparison code yes no =>
    expressions width addressWidth start code++
      (.branch comparison (word addressWidth (start+code.length+1)) (word addressWidth (start+code.length+1+size yes))::
        (compile (start+code.length+1) exit yes++compile (start+code.length+1+size yes) exit no))

theorem compile_length {width addressWidth : Nat} (start : Nat) (exit : Word addressWidth) (program : Program width) :
    (compile start exit program).length=size program := by
  induction program generalizing start exit with
  | skip => rfl
  | assign | store => simp only [compile,List.length_append,expression_length,List.length_cons,List.length_nil,size]
  | sequence first second ihf ihs => simp only [compile,List.length_append,ihf,ihs,size]
  | branch comparison code yes no ihy ihn =>
    simp only [compile,List.length_append,List.length_cons,expression_length,ihy,ihn,size];omega

theorem expression_path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (start : Nat)
    (code : List (WordHashExpressionRegisters.Instruction width)) (state : State width slots)
    (loaded : Loaded rom start (expressions width addressWidth start code)) (fits : start+code.length<2^addressWidth) :
    Path rom (Inside start code.length) code.length ⟨state,word addressWidth start⟩
      ⟨prepare code state,word addressWidth (start+code.length)⟩ := by
  induction code generalizing start state with
  | nil => exact Path.nil _
  | cons head rest ih =>
    let next : State width slots := {state with scratch:=WordHashExpressionRegisters.execute state.store head state.scratch}
    have tail:=ih (start+1) next loaded.2 (by simp only [List.length_cons] at fits;omega)
    have widened:=WordHashWideMachine.path_mono rom _ (Inside start (rest.length+1))
      (fun pc hp=>WordHashWideMachine.inside_weaken (start+1) rest.length start (rest.length+1) (by omega) (by omega) pc hp) tail
    have hs : step rom (⟨state,word addressWidth start⟩ : Machine width slots addressWidth)=⟨next,word addressWidth (start+1)⟩ := by
      rw [step,loaded.1]
    have hp:=Path.cons (WordHashWideMachine.inside_start start (rest.length+1) (by omega)
      (by simp only [List.length_cons] at fits;exact fits)) (by rw [hs];exact widened)
    have he : start+1+rest.length=start+(rest.length+1) := by omega
    simpa only [List.length_cons,he,prepare,WordHashExpressionRegisters.run,next] using hp

theorem one_path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (start extent : Nat) (initial final : Machine width slots addressWidth)
    (here : Inside start extent initial.pc) (hs : step rom initial=final) : Path rom (Inside start extent) 1 initial final := by
  exact Path.cons here (by rw [hs];exact Path.nil _)

theorem compile_path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (start : Nat) (exit : Word addressWidth)
    (program : Program width) (state : State width slots)
    (loaded : Loaded rom start (compile start exit program)) (fits : start+size program<2^addressWidth) :
    Path rom (Inside start (size program)) (visits program state) ⟨state,word addressWidth start⟩
      ⟨WordHashCompiledBody.run program state,exit⟩ := by
  induction program generalizing start exit state with
  | skip =>
    exact one_path rom start 1 _ _ (WordHashWideMachine.inside_start start 1 (by omega) fits)
      (by rw [step,loaded.1];rfl)
  | assign location code =>
    have parts:=(WordHashWideMachine.loaded_append rom start _ _).mp loaded
    have htail : rom (word addressWidth (start+code.length))=.assign location exit := by
      simpa only [expression_length] using parts.2.1
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1)<2^addressWidth at fits;omega)
    have widened:=WordHashWideMachine.path_mono rom _ (Inside start (code.length+1))
      (fun pc hp=>WordHashWideMachine.inside_weaken start code.length start (code.length+1) (by omega) (by omega) pc hp) first
    have last:=one_path rom start (code.length+1) (⟨prepare code state,word addressWidth (start+code.length)⟩ : Machine width slots addressWidth)
      ⟨WordHashCompiledBody.assigned location (prepare code state),exit⟩
      (by unfold Inside;rw [word_value addressWidth _ (by change start+(code.length+1)<2^addressWidth at fits;omega)];constructor <;> omega)
      (by rw [step,htail])
    exact WordHashWideMachine.path_trans rom _ widened last
  | store code =>
    have parts:=(WordHashWideMachine.loaded_append rom start _ _).mp loaded
    have htail : rom (word addressWidth (start+code.length))=.store exit := by
      simpa only [expression_length] using parts.2.1
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1)<2^addressWidth at fits;omega)
    have widened:=WordHashWideMachine.path_mono rom _ (Inside start (code.length+1))
      (fun pc hp=>WordHashWideMachine.inside_weaken start code.length start (code.length+1) (by omega) (by omega) pc hp) first
    have last:=one_path rom start (code.length+1) (⟨prepare code state,word addressWidth (start+code.length)⟩ : Machine width slots addressWidth)
      ⟨WordHashCompiledBody.stored (prepare code state),exit⟩
      (by unfold Inside;rw [word_value addressWidth _ (by change start+(code.length+1)<2^addressWidth at fits;omega)];constructor <;> omega)
      (by rw [step,htail])
    exact WordHashWideMachine.path_trans rom _ widened last
  | sequence first second ihf ihs =>
    have parts:=(WordHashWideMachine.loaded_append rom start _ _).mp loaded
    have hsecond : Loaded rom (start+size first) (compile (start+size first) exit second) := by
      simpa only [compile_length] using parts.2
    have pf:=ihf start (word addressWidth (start+size first)) state parts.1 (by change start+(size first+size second)<2^addressWidth at fits;omega)
    have ps:=ihs (start+size first) exit (WordHashCompiledBody.run first state) hsecond
      (by change start+(size first+size second)<2^addressWidth at fits;omega)
    have wf:=WordHashWideMachine.path_mono rom _ (Inside start (size first+size second))
      (fun pc hp=>WordHashWideMachine.inside_weaken start (size first) start (size first+size second) (by omega) (by omega) pc hp) pf
    have ws:=WordHashWideMachine.path_mono rom _ (Inside start (size first+size second))
      (fun pc hp=>WordHashWideMachine.inside_weaken (start+size first) (size second) start (size first+size second) (by omega) (by omega) pc hp) ps
    exact WordHashWideMachine.path_trans rom _ wf ws
  | branch comparison code yes no ihy ihn =>
    have parts:=(WordHashWideMachine.loaded_append rom start _ _).mp loaded
    have rest : Loaded rom (start+code.length)
        (.branch comparison (word addressWidth (start+code.length+1)) (word addressWidth (start+code.length+1+size yes))::
          (compile (start+code.length+1) exit yes++compile (start+code.length+1+size yes) exit no)) := by
      simpa only [expression_length] using parts.2
    have branches:=(WordHashWideMachine.loaded_append rom (start+code.length+1) _ _).mp rest.2
    have hno : Loaded rom (start+code.length+1+size yes) (compile (start+code.length+1+size yes) exit no) := by
      simpa only [compile_length] using branches.2
    have first:=expression_path rom start code state parts.1 (by change start+(code.length+1+size yes+size no)<2^addressWidth at fits;omega)
    have widened:=WordHashWideMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
      (fun pc hp=>WordHashWideMachine.inside_weaken start code.length start (size (.branch comparison code yes no))
        (by omega) (by unfold size;omega) pc hp) first
    have here : Inside start (size (.branch comparison code yes no)) (word addressWidth (start+code.length)) := by
      unfold Inside;rw [word_value addressWidth _ (by change start+(code.length+1+size yes+size no)<2^addressWidth at fits;omega)]
      unfold size;constructor <;> omega
    by_cases hc : WordHashCompiledBody.checked comparison (prepare code state)=true
    · have branchStep:=one_path rom start (size (.branch comparison code yes no))
        (⟨prepare code state,word addressWidth (start+code.length)⟩ : Machine width slots addressWidth)
        ⟨prepare code state,word addressWidth (start+code.length+1)⟩ here
        (by simp only [step,rest.1,hc,ite_true])
      have py:=ihy (start+code.length+1) exit (prepare code state) branches.1
        (by change start+(code.length+1+size yes+size no)<2^addressWidth at fits;omega)
      have wy:=WordHashWideMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
        (fun pc hp=>WordHashWideMachine.inside_weaken (start+code.length+1) (size yes) start (size (.branch comparison code yes no))
          (by omega) (by change start+code.length+1+size yes≤start+(code.length+1+size yes+size no);omega) pc hp) py
      have whole:=WordHashWideMachine.path_trans rom _ (WordHashWideMachine.path_trans rom _ widened branchStep) wy
      simpa only [visits,WordHashCompiledBody.run,hc,ite_true] using whole
    · have hf : WordHashCompiledBody.checked comparison (prepare code state)=false := Bool.eq_false_iff.mpr hc
      have branchStep:=one_path rom start (size (.branch comparison code yes no))
        (⟨prepare code state,word addressWidth (start+code.length)⟩ : Machine width slots addressWidth)
        ⟨prepare code state,word addressWidth (start+code.length+1+size yes)⟩ here
        (by simp only [step,rest.1,hf,Bool.false_eq_true,ite_false])
      have pn:=ihn (start+code.length+1+size yes) exit (prepare code state) hno
        (by change start+(code.length+1+size yes+size no)<2^addressWidth at fits;omega)
      have wn:=WordHashWideMachine.path_mono rom _ (Inside start (size (.branch comparison code yes no)))
        (fun pc hp=>WordHashWideMachine.inside_weaken (start+code.length+1+size yes) (size no) start (size (.branch comparison code yes no))
          (by omega) (by change start+code.length+1+size yes+size no≤start+(code.length+1+size yes+size no);omega) pc hp) pn
      have whole:=WordHashWideMachine.path_trans rom _ (WordHashWideMachine.path_trans rom _ widened branchStep) wn
      simpa only [visits,WordHashCompiledBody.run,hf,Bool.false_eq_true,ite_false] using whole

def execute {width addressWidth slots : Nat} (program : Program width) (state : State width slots) : Machine width slots addressWidth :=
  let stop:=word addressWidth (size program)
  let rom:=WordHashWideMachine.image (compile 0 stop program)
  WordHashWideMachine.run rom stop (word addressWidth (size program)) ⟨state,word addressWidth 0⟩

theorem execute_correct {width addressWidth slots : Nat} (program : Program width) (state : State width slots) (fits : size program<2^addressWidth) :
    execute program state=⟨WordHashCompiledBody.run program state,word addressWidth (size program)⟩ := by
  let stop:=word addressWidth (size program)
  let cells:=compile 0 stop program
  let rom:=WordHashWideMachine.image cells
  have loaded:=WordHashWideMachine.image_loaded cells (by simp only [cells,compile_length];exact fits)
  have path:=compile_path rom 0 stop program state loaded (by omega)
  have hs : stop.val=size program := word_value addressWidth _ fits
  exact WordHashWideMachine.run_path rom (Inside 0 (size program)) stop (word addressWidth (size program)) path
    (by intro pc hp he;have hv:=congrArg Fin.val he;rw [hs] at hv;obtain ⟨_,hh⟩:=hp;omega)
    rfl (by rw [word_value addressWidth _ fits];exact visits_size program state)

end DynamicLexBFS.WordHashWideCompile
