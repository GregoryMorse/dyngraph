module
public import WordHashFlatABI
public import WordHashErasedWordProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorLanguage
open WordHashLookupPacket

def expression : WordHashWordProgram.Expr → WordHashMachineABI.Expr
  | .literal n => .literal n
  | .register r => .register r
  | .metadata m => .context m
  | .add l r => .add (expression l) (expression r)
  | .subtract l r => .subtract (expression l) (expression r)
  | .multiply l r => .multiply (expression l) (expression r)
  | .load a => .load (expression a)

def condition : WordHashWordProgram.Test → WordHashMachineABI.Test
  | .equal l r => .equal (expression l) (expression r)
  | .less l r => .less (expression l) (expression r)

def program : WordHashWordProgram.Code → WordHashMachineABI.Code
  | .skip => .skip
  | .assign r e => .assign r (expression e)
  | .store a e => .store (expression a) (expression e)
  | .sequence a b => .sequence (program a) (program b)
  | .branch t y n => .branch (condition t) (program y) (program n)

def machine {width : Nat} (state : WordHashMachineABI.Machine width) : WordHashWordProgram.Machine width :=
  ⟨state.packet,state.heap⟩

def install {width : Nat} (state : WordHashMachineABI.Machine width) (out : WordHashWordProgram.Machine width) : WordHashMachineABI.Machine width :=
  {state with packet:=out.packet,heap:=out.memory}

theorem expression_pair {width : Nat} (state : WordHashMachineABI.Machine width) (expr : WordHashWordProgram.Expr) :
    WordHashMachineABI.evaluate state (expression expr)=WordHashWordProgram.evaluate state.context (machine state) expr := by
  induction expr <;> simp only [expression,WordHashMachineABI.evaluate,WordHashWordProgram.evaluate,machine, *]

theorem condition_pair {width : Nat} (state : WordHashMachineABI.Machine width) (test : WordHashWordProgram.Test) :
    WordHashMachineABI.test state (condition test)=WordHashWordProgram.test state.context (machine state) test := by
  cases test <;> simp only [condition,WordHashMachineABI.test,WordHashWordProgram.test,expression_pair]

theorem expression_work (expr : WordHashWordProgram.Expr) :
    WordHashMachineABI.expressionWork (expression expr)=WordHashWordProgram.expressionWork expr := by
  induction expr <;> simp only [expression,WordHashMachineABI.expressionWork,WordHashWordProgram.expressionWork, *]

theorem condition_work (test : WordHashWordProgram.Test) :
    WordHashMachineABI.testWork (condition test)=WordHashWordProgram.testWork test := by
  cases test <;> simp only [condition,WordHashMachineABI.testWork,WordHashWordProgram.testWork,expression_work]

theorem program_bound (code : WordHashWordProgram.Code) :
    WordHashMachineABI.bound (program code)=WordHashWordProgram.bound code := by
  induction code <;> simp only [program,WordHashMachineABI.bound,WordHashWordProgram.bound,expression_work,condition_work, *]

theorem run_pair {width : Nat} (code : WordHashWordProgram.Code) (state : WordHashMachineABI.Machine width) :
    WordHashMachineABI.run (program code) state=
      let out:=WordHashWordProgram.run state.context code (machine state)
      (install state out.1,out.2) := by
  induction code generalizing state with
  | skip => rfl
  | assign | store => simp only [program,WordHashMachineABI.run,WordHashWordProgram.run,expression_pair,install,machine]
  | sequence first second ihf ihs =>
    simp only [program,WordHashMachineABI.run,ihf,ihs,WordHashWordProgram.run,install,machine]
  | branch test yes no ihy ihn =>
    simp only [program,WordHashMachineABI.run,condition_pair,WordHashWordProgram.run]
    split <;> simp only [ihy,ihn]

theorem pure_run {width : Nat} (code : WordHashWordProgram.Code) (state : WordHashMachineABI.Machine width) :
    WordHashErasedMachineABI.run (program code) state=
      install state (WordHashErasedWordProgram.run state.context code (machine state)) := by
  rw [WordHashErasedMachineABI.run_erasure,run_pair,WordHashErasedWordProgram.run_erasure]
end DynamicLexBFS.WordHashInteriorLanguage
