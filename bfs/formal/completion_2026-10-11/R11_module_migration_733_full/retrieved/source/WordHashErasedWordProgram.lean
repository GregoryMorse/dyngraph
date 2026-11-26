module
public import WordHashWordProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedWordProgram
open WordHashLookupPacket WordHashWordProgram
open WordHashScalarLanguage (get put)

def evaluate {width : Nat} (context : Context width) (state : Machine width) : Expr → Word width
  | .literal value => word width value
  | .register reg => get state.packet reg
  | .metadata field => contextGet context field
  | .add left right => word width ((evaluate context state left).val+(evaluate context state right).val)
  | .subtract left right => word width ((evaluate context state left).val-(evaluate context state right).val)
  | .multiply left right => word width ((evaluate context state left).val*(evaluate context state right).val)
  | .load address => state.memory (evaluate context state address)

theorem evaluate_erasure {width : Nat} (context : Context width) (state : Machine width) (expr : Expr) :
    evaluate context state expr=(WordHashWordProgram.evaluate context state expr).1 := by
  induction expr <;> simp only [evaluate,WordHashWordProgram.evaluate, *]

def test {width : Nat} (context : Context width) (state : Machine width) : Test → Bool
  | .equal left right => decide ((evaluate context state left).val=(evaluate context state right).val)
  | .less left right => decide ((evaluate context state left).val<(evaluate context state right).val)

theorem test_erasure {width : Nat} (context : Context width) (state : Machine width) (condition : Test) :
    test context state condition=(WordHashWordProgram.test context state condition).1 := by
  cases condition <;> simp only [test,WordHashWordProgram.test,evaluate_erasure]

def run {width : Nat} (context : Context width) : Code → Machine width → Machine width
  | .skip,state => state
  | .assign reg expr,state => {state with packet:=put state.packet reg (evaluate context state expr)}
  | .store address expr,state =>
    {state with memory:=WordHashHeapSlices.write state.memory (evaluate context state address) (evaluate context state expr)}
  | .sequence first second,state => run context second (run context first state)
  | .branch condition yes no,state => if test context state condition then run context yes state else run context no state

theorem run_erasure {width : Nat} (context : Context width) (code : Code) (state : Machine width) :
    run context code state=(WordHashWordProgram.run context code state).1 := by
  induction code generalizing state with
  | skip => rfl
  | assign | store => simp only [run,WordHashWordProgram.run,evaluate_erasure]
  | sequence first second ihf ihs => simp only [run,WordHashWordProgram.run,ihf,ihs]
  | branch condition yes no ihy ihn =>
    simp only [run,WordHashWordProgram.run,test_erasure]
    split <;> simp only [ihy,ihn]
end DynamicLexBFS.WordHashErasedWordProgram
