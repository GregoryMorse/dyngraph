module
public import WordHashInteriorLanguage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorStore
open WordHashLookupPacket
open WordHashFlatCaller (Store)

def context {width : Nat} (state : Store width) := (WordHashFlatABI.view state).context
def machine {width : Nat} (state : Store width) := WordHashInteriorLanguage.machine (WordHashFlatABI.view state)
def evaluate {width : Nat} (expr : WordHashWordProgram.Expr) (state : Store width) : Word width :=
  WordHashFlatABI.evaluate state (WordHashInteriorLanguage.expression expr)
def test {width : Nat} (condition : WordHashWordProgram.Test) (state : Store width) : Bool :=
  WordHashFlatABI.test state (WordHashInteriorLanguage.condition condition)

theorem evaluate_refinement {width : Nat} (expr : WordHashWordProgram.Expr) (state : Store width) :
    evaluate expr state=WordHashErasedWordProgram.evaluate (context state) (machine state) expr := by
  unfold evaluate
  rw [WordHashFlatABI.evaluate_refinement,WordHashErasedMachineABI.evaluate_erasure,
    WordHashInteriorLanguage.expression_pair]
  exact (WordHashErasedWordProgram.evaluate_erasure (context state) (machine state) expr).symm

theorem test_refinement {width : Nat} (condition : WordHashWordProgram.Test) (state : Store width) :
    test condition state=WordHashErasedWordProgram.test (context state) (machine state) condition := by
  unfold test
  rw [WordHashFlatABI.test_refinement,WordHashErasedMachineABI.test_erasure,
    WordHashInteriorLanguage.condition_pair]
  exact (WordHashErasedWordProgram.test_erasure (context state) (machine state) condition).symm

theorem machine_write_argument {width : Nat} (state : Store width) (field : WordHashWordProgram.Meta) (value : Word width) :
    machine (WordHashFlatCaller.write state (.argument field) value)=machine state := by
  simp only [machine,WordHashFlatABI.view,WordHashFlatCaller.decode_write,WordHashCallerIR.put,WordHashInteriorLanguage.machine]

theorem context_write_argument {width : Nat} (state : Store width) (field : WordHashWordProgram.Meta) (value : Word width) :
    context (WordHashFlatCaller.write state (.argument field) value)=context state := by
  simp only [context,WordHashFlatABI.view,WordHashFlatCaller.decode_write,WordHashCallerIR.put]

def run {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) : Store width :=
  WordHashFlatABI.run (WordHashInteriorLanguage.program code) state
def charged {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) : Store width × Nat :=
  WordHashFlatABI.charged (WordHashInteriorLanguage.program code) state

theorem run_erasure {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    run code state=(charged code state).1 :=
  WordHashFlatABI.run_erasure (WordHashInteriorLanguage.program code) state

theorem view_run {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    WordHashFlatABI.view (run code state)=WordHashInteriorLanguage.install (WordHashFlatABI.view state)
      (WordHashErasedWordProgram.run (context state) code (machine state)) := by
  simp only [run,WordHashFlatABI.view_run,WordHashInteriorLanguage.pure_run,context,machine]

theorem decode_run {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    WordHashFlatCaller.decode (run code state)={WordHashFlatCaller.decode state with
      active:=WordHashInteriorLanguage.install (WordHashFlatABI.view state)
        (WordHashErasedWordProgram.run (context state) code (machine state))} := by
  simp only [run,WordHashFlatABI.run_refinement,WordHashInteriorLanguage.pure_run,context,machine]

theorem machine_run {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    machine (run code state)=WordHashErasedWordProgram.run (context state) code (machine state) := by
  simp only [machine,view_run,WordHashInteriorLanguage.install,WordHashInteriorLanguage.machine]

theorem context_run {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    context (run code state)=context state := by
  simp only [context,view_run,WordHashInteriorLanguage.install]

theorem exact_work {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    (charged code state).2=(WordHashWordProgram.run (context state) code (machine state)).2 := by
  simp only [charged,WordHashFlatABI.work_refinement,WordHashInteriorLanguage.run_pair,context,machine]

theorem work_bound {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    (charged code state).2≤WordHashWordProgram.bound code := by
  rw [exact_work]
  exact WordHashWordProgram.work_bound (context state) code (machine state)

theorem other_registers {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) (location : WordHashCallerIR.Location)
    (notPacket : ∀ reg,location≠WordHashCallerIR.Location.packet false reg) :
    (run code state).registers location=state.registers location := by
  rw [←WordHashCallerLayout.get_decode (run code state).registers (run code state).heap location,
    ←WordHashCallerLayout.get_decode state.registers state.heap location]
  change WordHashCallerIR.get (WordHashFlatCaller.decode (run code state)) location=
    WordHashCallerIR.get (WordHashFlatCaller.decode state) location
  rw [decode_run]
  cases location with
  | frame bank field => cases bank <;> rfl
  | packet saved reg => cases saved with
    | false => exact False.elim (notPacket reg rfl)
    | true => rfl
  | argument | input | context | parameter => rfl
end DynamicLexBFS.WordHashInteriorStore
