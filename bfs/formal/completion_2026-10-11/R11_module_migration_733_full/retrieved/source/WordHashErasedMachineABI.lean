module
public import WordHashMachineABI
public import WordHashErasedResidentIR
public import WordHashErasedWordProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedMachineABI
open WordHashLookupPacket WordHashMachineABI
open WordHashWordProgram (contextGet)
def evaluate {width : Nat} (machine : Machine width) : Expr → Word width
  | .literal value => word width value
  | .input field => contextGet machine.inputs field
  | .context field => contextGet machine.context field
  | .parameter field => parameterGet machine.parameters field
  | .register field => WordHashScalarLanguage.get machine.packet field
  | .frame field => WordHashFrameReadProgram.get machine.frame field
  | .add left right => word width ((evaluate machine left).val+(evaluate machine right).val)
  | .subtract left right => word width ((evaluate machine left).val-(evaluate machine right).val)
  | .multiply left right => word width ((evaluate machine left).val*(evaluate machine right).val)
  | .load address => machine.heap (evaluate machine address)
theorem evaluate_erasure {width : Nat} (machine : Machine width) (expr : Expr) :
    evaluate machine expr=(WordHashMachineABI.evaluate machine expr).1 := by
  induction expr <;> simp only [evaluate,WordHashMachineABI.evaluate, *]
def test {width : Nat} (machine : Machine width) : Test → Bool
  | .equal left right => decide ((evaluate machine left).val=(evaluate machine right).val)
  | .less left right => decide ((evaluate machine left).val<(evaluate machine right).val)
theorem test_erasure {width : Nat} (machine : Machine width) (condition : Test) :
    test machine condition=(WordHashMachineABI.test machine condition).1 := by
  cases condition <;> simp only [test,WordHashMachineABI.test,evaluate_erasure]
def run {width : Nat} : Code → Machine width → Machine width
  | .skip,machine => machine
  | .assign field expr,machine => {machine with packet:=WordHashScalarLanguage.put machine.packet field (evaluate machine expr)}
  | .setContext field expr,machine => {machine with context:=contextPut machine.context field (evaluate machine expr)}
  | .setParameter field expr,machine => {machine with parameters:=parameterPut machine.parameters field (evaluate machine expr)}
  | .setFrame field expr,machine => {machine with frame:=WordHashFrameReadProgram.put machine.frame field (evaluate machine expr)}
  | .store address expr,machine =>
    {machine with heap:=WordHashHeapSlices.write machine.heap (evaluate machine address) (evaluate machine expr)}
  | .sequence first second,machine => run second (run first machine)
  | .branch condition yes no,machine => if test machine condition then run yes machine else run no machine
theorem run_erasure {width : Nat} (code : Code) (machine : Machine width) :
    run code machine=(WordHashMachineABI.run code machine).1 := by
  induction code generalizing machine with
  | skip => rfl
  | assign | setContext | setParameter | setFrame | store => simp only [run,WordHashMachineABI.run,evaluate_erasure]
  | sequence first second ihf ihs => simp only [run,WordHashMachineABI.run,ihf,ihs]
  | branch condition yes no ihy ihn =>
    simp only [run,WordHashMachineABI.run,test_erasure]
    split <;> simp only [ihy,ihn]
end DynamicLexBFS.WordHashErasedMachineABI
