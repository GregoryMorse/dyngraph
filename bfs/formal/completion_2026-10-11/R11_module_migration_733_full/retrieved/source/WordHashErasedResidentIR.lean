module
public import WordHashResidentIR

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedResidentIR
open WordHashLookupPacket WordHashFlatControl WordHashResidentIR
open WordHashFrameReadProgram (get put)
open WordHashWordProgram (Context contextGet)
def evaluate {width : Nat} (context : Context width) (frame : Frame width) : Expr → Word width
  | .literal value => word width value
  | .field name => get frame name
  | .metadata name => contextGet context name
theorem evaluate_erasure {width : Nat} (context : Context width) (frame : Frame width) (expr : Expr) :
    evaluate context frame expr=(WordHashResidentIR.evaluate context frame expr).1 := by cases expr <;> rfl
def test {width : Nat} (context : Context width) (frame : Frame width) : Test → Bool
  | .equal left right => decide ((evaluate context frame left).val=(evaluate context frame right).val)
  | .less left right => decide ((evaluate context frame left).val<(evaluate context frame right).val)
theorem test_erasure {width : Nat} (context : Context width) (frame : Frame width) (condition : Test) :
    test context frame condition=(WordHashResidentIR.test context frame condition).1 := by
  cases condition <;> simp only [test,WordHashResidentIR.test,evaluate_erasure]
def run {width : Nat} (context : Context width) : Code → Frame width → Frame width
  | .skip,frame => frame
  | .assign field expr,frame => put frame field (evaluate context frame expr)
  | .sequence first second,frame => run context second (run context first frame)
  | .branch condition yes no,frame => if test context frame condition then run context yes frame else run context no frame
theorem run_erasure {width : Nat} (context : Context width) (code : Code) (frame : Frame width) :
    run context code frame=(WordHashResidentIR.run context code frame).1 := by
  induction code generalizing frame with
  | skip => rfl
  | assign => simp only [run,WordHashResidentIR.run,evaluate_erasure]
  | sequence first second ihf ihs => simp only [run,WordHashResidentIR.run,ihf,ihs]
  | branch condition yes no ihy ihn =>
    simp only [run,WordHashResidentIR.run,test_erasure]
    split <;> simp only [ihy,ihn]
end DynamicLexBFS.WordHashErasedResidentIR
