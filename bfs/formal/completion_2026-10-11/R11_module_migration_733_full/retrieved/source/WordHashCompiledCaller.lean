module
public import WordHashCompiledBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCompiledCaller
open WordHashLookupPacket
open WordHashExpressionRegisters (Instruction read)
open WordHashCompiledBody (State Program Comparison prepare checked)

def expression (width base : Nat) : WordHashCallerIR.Expr → List (Instruction width)
  | .literal value => [.literal base (word width value)]
  | .read location => [.register base location]

theorem expression_correct {width slots : Nat} (base : Nat) (expr : WordHashCallerIR.Expr) (state : State width slots) :
    read (prepare (expression width base expr) state).scratch base=WordHashFlatCaller.evaluate state.store expr := by
  cases expr <;> exact WordHashExpressionRegisters.read_write_same _ _ _

theorem expression_preserves {width slots : Nat} (base : Nat) (expr : WordHashCallerIR.Expr)
    (state : State width slots) (hb : base<slots+1) :
    WordHashExpressionRegisters.PreservesBelow base state.scratch (prepare (expression width base expr) state).scratch := by
  cases expr <;> exact WordHashExpressionRegisters.write_preserves _ _ _ hb

theorem expression_work (width base : Nat) (expr : WordHashCallerIR.Expr) :
    WordHashExpressionRegisters.work (expression width base expr)=1 := by cases expr <;> rfl

def pair (width : Nat) (left right : WordHashCallerIR.Expr) : List (Instruction width) :=
  expression width 0 left++expression width 1 right

theorem pair_correct {width slots : Nat} (left right : WordHashCallerIR.Expr) (state : State width slots) (hs : 2≤slots+1) :
    read (prepare (pair width left right) state).scratch 0=WordHashFlatCaller.evaluate state.store left ∧
      read (prepare (pair width left right) state).scratch 1=WordHashFlatCaller.evaluate state.store right := by
  have hl:=expression_correct 0 left state
  have hr:=expression_correct 1 right (prepare (expression width 0 left) state)
  have hk:=expression_preserves 1 right (prepare (expression width 0 left) state) (by omega)
  have hkeep:=hk 0 (by omega)
  simp only [pair,prepare,WordHashExpressionRegisters.run_append] at hl hr hkeep ⊢
  exact ⟨hkeep.trans hl,hr⟩

theorem pair_work (width : Nat) (left right : WordHashCallerIR.Expr) : WordHashExpressionRegisters.work (pair width left right)=2 := by
  simp only [pair,WordHashExpressionRegisters.work_append,expression_work]

def testLeft : WordHashCallerIR.Test → WordHashCallerIR.Expr
  | .equal left _ | .less left _ => left
def testRight : WordHashCallerIR.Test → WordHashCallerIR.Expr
  | .equal _ right | .less _ right => right
def testComparison : WordHashCallerIR.Test → Comparison
  | .equal _ _ => .equal
  | .less _ _ => .less
def testCode (width : Nat) (test : WordHashCallerIR.Test) := pair width (testLeft test) (testRight test)

theorem test_correct {width slots : Nat} (test : WordHashCallerIR.Test) (state : State width slots) (hs : 2≤slots+1) :
    checked (testComparison test) (prepare (testCode width test) state)=WordHashFlatCaller.test state.store test := by
  have hp:=pair_correct (testLeft test) (testRight test) state hs
  cases test <;> simp only [testCode,testLeft,testRight,checked,testComparison,WordHashCompiledBody.compare,WordHashFlatCaller.test] at hp ⊢ <;>
    rw [hp.1,hp.2]

def compile (width : Nat) : WordHashCallerIR.Code → Program width
  | .skip => .skip
  | .assign location expr => .assign location (expression width 0 expr)
  | .sequence first second => .sequence (compile width first) (compile width second)
  | .branch test yes no => .branch (testComparison test) (testCode width test) (compile width yes) (compile width no)

theorem compile_correct {width slots : Nat} (code : WordHashCallerIR.Code) (state : State width slots) (hs : 2≤slots+1) :
    (WordHashCompiledBody.run (compile width code) state).store=WordHashFlatCaller.run code state.store := by
  induction code generalizing state with
  | skip => rfl
  | assign location expr =>
    have he:=expression_correct 0 expr state
    change WordHashFlatCaller.write state.store location (read (prepare (expression width 0 expr) state).scratch 0)=_
    rw [he]
    rfl
  | sequence first second ihf ihs =>
    simp only [compile,WordHashCompiledBody.run,WordHashFlatCaller.run,ihs,ihf]
  | branch test yes no ihy ihn =>
    have hc:=test_correct test state hs
    have hy:=ihy (prepare (testCode width test) state)
    have hn:=ihn (prepare (testCode width test) state)
    simp only [compile,WordHashCompiledBody.run,WordHashFlatCaller.run,hc]
    split <;> first | exact hy | exact hn

theorem compile_selected {width slots : Nat} (code : WordHashCallerIR.Code) (state : State width slots) (hs : 2≤slots+1) :
    (WordHashCompiledBody.selected (compile width code) state).2=(WordHashFlatCaller.charged code state.store).2 := by
  induction code generalizing state with
  | skip => rfl
  | assign location expr => simp only [compile,WordHashCompiledBody.selected,expression_work,WordHashFlatCaller.charged]
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have ht:=ihs (WordHashCompiledBody.selected (compile width first) state).1
    have he:=compile_correct first state hs
    rw [←WordHashCompiledBody.selected_erasure,WordHashFlatCaller.run_erasure] at he
    simp only [compile,WordHashCompiledBody.selected,WordHashFlatCaller.charged,hf]
    rw [ht,he]
  | branch test yes no ihy ihn =>
    have hc:=test_correct test state hs
    have hy:=ihy (prepare (testCode width test) state)
    have hn:=ihn (prepare (testCode width test) state)
    have hw : WordHashExpressionRegisters.work (testCode width test)=2 := pair_work width _ _
    simp only [compile,WordHashCompiledBody.selected,WordHashFlatCaller.charged,hc]
    split
    · rw [hy]
      change WordHashExpressionRegisters.work (testCode width test)+(WordHashFlatCaller.charged yes state.store).2+2=_
      omega
    · rw [hn]
      change WordHashExpressionRegisters.work (testCode width test)+(WordHashFlatCaller.charged no state.store).2+2=_
      omega

theorem compile_cost {width slots : Nat} (code : WordHashCallerIR.Code) (state : State width slots) (hs : 2≤slots+1) :
    (WordHashCompiledBody.profile (compile width code) state).2≤16*(WordHashFlatCaller.charged code state.store).2 := by
  rw [←compile_selected code state hs]
  exact WordHashCompiledBody.profile_bound _ _

theorem expression_fits (width base capacity : Nat) (expr : WordHashCallerIR.Expr) (hb : base<capacity) :
    ∀ instruction,instruction∈expression width base expr → WordHashExpressionRegisters.Fits capacity instruction := by
  cases expr <;> intro instruction hi <;> simp only [expression,List.mem_singleton] at hi <;>
    subst instruction <;> exact hb

theorem pair_fits (width capacity : Nat) (left right : WordHashCallerIR.Expr) (hs : 2≤capacity) :
    ∀ instruction,instruction∈pair width left right → WordHashExpressionRegisters.Fits capacity instruction := by
  intro instruction hi
  rcases List.mem_append.mp hi with hl|hr
  · exact expression_fits width 0 capacity left (by omega) instruction hl
  · exact expression_fits width 1 capacity right (by omega) instruction hr

theorem compile_admitted (width capacity : Nat) (code : WordHashCallerIR.Code) (hs : 2≤capacity) :
    WordHashCompiledBody.Admitted capacity (compile width code) := by
  induction code with
  | skip => trivial
  | assign location expr => exact expression_fits width 0 capacity expr (by omega)
  | sequence first second ihf ihs => exact ⟨ihf,ihs⟩
  | branch test yes no ihy ihn => exact ⟨pair_fits width capacity _ _ hs,ihy,ihn⟩

theorem correct_cost {width slots : Nat} (code : WordHashCallerIR.Code) (state : State width slots) (hs : 2≤slots+1) :
    (WordHashCompiledBody.profile (compile width code) state).1.store=WordHashFlatCaller.run code state.store ∧
      (WordHashCompiledBody.profile (compile width code) state).2≤16*(WordHashFlatCaller.charged code state.store).2 := by
  exact ⟨(congrArg State.store (WordHashCompiledBody.profile_erasure _ _)).trans (compile_correct _ _ hs),compile_cost _ _ hs⟩

end DynamicLexBFS.WordHashCompiledCaller
