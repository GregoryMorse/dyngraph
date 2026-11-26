module
public import WordHashFlatCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashFlatABI
open WordHashLookupPacket WordHashMachineABI
open WordHashFlatCaller (Store)
def view {width : Nat} (state : Store width) : Machine width := (WordHashFlatCaller.decode state).active
def evaluate {width : Nat} (state : Store width) : Expr → Word width
  | .literal value => word width value
  | .input field => state.registers (.input field)
  | .context field => state.registers (.context field)
  | .parameter field => state.registers (.parameter field)
  | .register field => state.registers (.packet false field)
  | .frame field => state.registers (.frame .current field)
  | .add left right => word width ((evaluate state left).val+(evaluate state right).val)
  | .subtract left right => word width ((evaluate state left).val-(evaluate state right).val)
  | .multiply left right => word width ((evaluate state left).val*(evaluate state right).val)
  | .load address => state.heap (evaluate state address)
theorem evaluate_refinement {width : Nat} (state : Store width) (expr : Expr) :
    evaluate state expr=WordHashErasedMachineABI.evaluate (view state) expr := by
  induction expr with
  | literal => rfl
  | input field => exact (WordHashCallerLayout.get_decode state.registers state.heap (.input field)).symm
  | context field => exact (WordHashCallerLayout.get_decode state.registers state.heap (.context field)).symm
  | parameter field => exact (WordHashCallerLayout.get_decode state.registers state.heap (.parameter field)).symm
  | register field => exact (WordHashCallerLayout.get_decode state.registers state.heap (.packet false field)).symm
  | frame field => exact (WordHashCallerLayout.get_decode state.registers state.heap (.frame .current field)).symm
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [evaluate,WordHashErasedMachineABI.evaluate,ihl,ihr]
  | load address ih => simp only [evaluate,WordHashErasedMachineABI.evaluate,ih];rfl
def test {width : Nat} (state : Store width) : Test → Bool
  | .equal left right => decide ((evaluate state left).val=(evaluate state right).val)
  | .less left right => decide ((evaluate state left).val<(evaluate state right).val)
theorem test_refinement {width : Nat} (state : Store width) (condition : Test) :
    test state condition=WordHashErasedMachineABI.test (view state) condition := by
  cases condition <;> simp only [test,WordHashErasedMachineABI.test,evaluate_refinement]
def run {width : Nat} : Code → Store width → Store width
  | .skip,state => state
  | .assign field expr,state => WordHashFlatCaller.write state (.packet false field) (evaluate state expr)
  | .setContext field expr,state => WordHashFlatCaller.write state (.context field) (evaluate state expr)
  | .setParameter field expr,state => WordHashFlatCaller.write state (.parameter field) (evaluate state expr)
  | .setFrame field expr,state => WordHashFlatCaller.write state (.frame .current field) (evaluate state expr)
  | .store address expr,state => {state with heap:=WordHashHeapSlices.write state.heap (evaluate state address) (evaluate state expr)}
  | .sequence first second,state => run second (run first state)
  | .branch condition yes no,state => if test state condition then run yes state else run no state
theorem run_refinement {width : Nat} (code : Code) (state : Store width) :
    WordHashFlatCaller.decode (run code state)={WordHashFlatCaller.decode state with active:=WordHashErasedMachineABI.run code (view state)} := by
  induction code generalizing state with
  | skip => rfl
  | assign | setContext | setParameter | setFrame =>
    simp only [run,WordHashFlatCaller.decode_write,evaluate_refinement,WordHashErasedMachineABI.run,WordHashCallerIR.put] <;> rfl
  | store => simp only [run,evaluate_refinement,WordHashErasedMachineABI.run];rfl
  | sequence first second ihf ihs =>
    simp only [run,WordHashErasedMachineABI.run,ihs,view,ihf]
  | branch condition yes no ihy ihn =>
    simp only [run,WordHashErasedMachineABI.run,test_refinement]
    split <;> simp only [ihy,ihn]
theorem view_run {width : Nat} (code : Code) (state : Store width) :
    view (run code state)=WordHashErasedMachineABI.run code (view state) :=
  congrArg WordHashCallerIR.State.active (run_refinement code state)
def charged {width : Nat} : Code → Store width → Store width × Nat
  | .skip,state => (state,1)
  | .assign field expr,state => (WordHashFlatCaller.write state (.packet false field) (evaluate state expr),expressionWork expr+1)
  | .setContext field expr,state => (WordHashFlatCaller.write state (.context field) (evaluate state expr),expressionWork expr+1)
  | .setParameter field expr,state => (WordHashFlatCaller.write state (.parameter field) (evaluate state expr),expressionWork expr+1)
  | .setFrame field expr,state => (WordHashFlatCaller.write state (.frame .current field) (evaluate state expr),expressionWork expr+1)
  | .store address expr,state =>
    ({state with heap:=WordHashHeapSlices.write state.heap (evaluate state address) (evaluate state expr)},expressionWork address+expressionWork expr+1)
  | .sequence first second,state =>
    let before:=charged first state
    let after:=charged second before.1
    (after.1,before.2+after.2+1)
  | .branch condition yes no,state =>
    let selected:=if test state condition then charged yes state else charged no state
    (selected.1,testWork condition+selected.2+1)
theorem run_erasure {width : Nat} (code : Code) (state : Store width) : run code state=(charged code state).1 := by
  induction code generalizing state with
  | skip | assign | setContext | setParameter | setFrame | store => rfl
  | sequence first second ihf ihs => simp only [run,charged,ihf,ihs]
  | branch condition yes no ihy ihn => simp only [run,charged];split <;> simp only [ihy,ihn]
theorem work_refinement {width : Nat} (code : Code) (state : Store width) :
    (charged code state).2=(WordHashMachineABI.run code (view state)).2 := by
  induction code generalizing state with
  | skip => rfl
  | assign | setContext | setParameter | setFrame | store =>
    simp only [charged,WordHashMachineABI.run,WordHashMachineABI.expression_work]
  | sequence first second ihf ihs =>
    have hd:=view_run first state
    rw [run_erasure,WordHashErasedMachineABI.run_erasure] at hd
    simp only [charged,WordHashMachineABI.run,ihf]
    rw [←hd,ihs]
  | branch condition yes no ihy ihn =>
    simp only [charged,WordHashMachineABI.run,WordHashMachineABI.test_work,test_refinement,WordHashErasedMachineABI.test_erasure]
    split <;> simp only [ihy,ihn]
theorem work_bound {width : Nat} (code : Code) (state : Store width) : (charged code state).2≤WordHashMachineABI.bound code := by
  rw [work_refinement]
  exact WordHashMachineABI.work_bound (view state) code
end DynamicLexBFS.WordHashFlatABI
