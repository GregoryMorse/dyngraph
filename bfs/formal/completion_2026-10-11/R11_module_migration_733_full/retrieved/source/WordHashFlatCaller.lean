module
public import WordHashCallerLayout

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashFlatCaller
open WordHashLookupPacket WordHashCallerIR
structure Store (width : Nat) where
  registers : WordHashCallerLayout.Registers width
  heap : Word width → Word width
def decode {width : Nat} (state : Store width) : State width := WordHashCallerLayout.decode state.registers state.heap
def encode {width : Nat} (state : State width) : Store width := ⟨WordHashCallerIR.get state,state.active.heap⟩
theorem decode_encode {width : Nat} (state : State width) : decode (encode state)=state := WordHashCallerLayout.decode_encode state
theorem encode_decode {width : Nat} (state : Store width) : encode (decode state)=state := by
  cases state with
  | mk registers heap =>
    exact congrArg (fun values=>Store.mk values heap) (funext (WordHashCallerLayout.get_decode registers heap))
def write {width : Nat} (state : Store width) (location : Location) (value : Word width) : Store width :=
  {state with registers:=WordHashCallerLayout.write state.registers location value}
theorem decode_write {width : Nat} (state : Store width) (location : Location) (value : Word width) :
    decode (write state location value)=WordHashCallerIR.put (decode state) location value :=
  WordHashCallerLayout.decode_write state.registers state.heap location value
def evaluate {width : Nat} (state : Store width) : Expr → Word width
  | .literal value => word width value
  | .read location => state.registers location
theorem evaluate_refinement {width : Nat} (state : Store width) (expr : Expr) :
    evaluate state expr=WordHashCallerIR.evaluate (decode state) expr := by
  cases expr with
  | literal => rfl
  | read location => exact (WordHashCallerLayout.get_decode state.registers state.heap location).symm
def test {width : Nat} (state : Store width) : Test → Bool
  | .equal left right => decide ((evaluate state left).val=(evaluate state right).val)
  | .less left right => decide ((evaluate state left).val<(evaluate state right).val)
theorem test_refinement {width : Nat} (state : Store width) (condition : Test) :
    test state condition=WordHashCallerIR.test (decode state) condition := by
  cases condition <;> simp only [test,WordHashCallerIR.test,evaluate_refinement]
def run {width : Nat} : Code → Store width → Store width
  | .skip,state => state
  | .assign location expr,state => write state location (evaluate state expr)
  | .sequence first second,state => run second (run first state)
  | .branch condition yes no,state => if test state condition then run yes state else run no state
theorem run_refinement {width : Nat} (code : Code) (state : Store width) :
    decode (run code state)=WordHashCallerIR.run code (decode state) := by
  induction code generalizing state with
  | skip => rfl
  | assign => simp only [run,WordHashCallerIR.run,decode_write,evaluate_refinement]
  | sequence first second ihf ihs => simp only [run,WordHashCallerIR.run,ihs,ihf]
  | branch condition yes no ihy ihn =>
    simp only [run,WordHashCallerIR.run,test_refinement]
    split <;> simp only [ihy,ihn]
def charged {width : Nat} : Code → Store width → Store width × Nat
  | .skip,state => (state,1)
  | .assign location expr,state => (write state location (evaluate state expr),2)
  | .sequence first second,state =>
    let before:=charged first state
    let after:=charged second before.1
    (after.1,before.2+after.2+1)
  | .branch condition yes no,state =>
    let selected:=if test state condition then charged yes state else charged no state
    (selected.1,selected.2+4)
theorem run_erasure {width : Nat} (code : Code) (state : Store width) : run code state=(charged code state).1 := by
  induction code generalizing state with
  | skip | assign => rfl
  | sequence first second ihf ihs => simp only [run,charged,ihf,ihs]
  | branch condition yes no ihy ihn => simp only [run,charged];split <;> simp only [ihy,ihn]
theorem work_refinement {width : Nat} (code : Code) (state : Store width) :
    (charged code state).2=(WordHashCallerIR.charged code (decode state)).2 := by
  induction code generalizing state with
  | skip | assign => rfl
  | sequence first second ihf ihs =>
    have hd:=run_refinement first state
    rw [run_erasure,WordHashCallerIR.run_erasure] at hd
    simp only [charged,WordHashCallerIR.charged,ihf]
    rw [←hd,ihs]
  | branch condition yes no ihy ihn =>
    simp only [charged,WordHashCallerIR.charged,test_refinement]
    split <;> simp only [ihy,ihn]
theorem work_bound {width : Nat} (code : Code) (state : Store width) : (charged code state).2≤WordHashCallerIR.bound code := by
  rw [work_refinement]
  exact WordHashCallerIR.work_bound code (decode state)
end DynamicLexBFS.WordHashFlatCaller
