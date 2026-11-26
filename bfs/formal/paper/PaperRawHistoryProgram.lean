module
public import PaperRawEntryMean

@[expose] public section

/-! D3 deliverable 3: the same raw API calls on their actual returned states.
Structural recursion on the action list pays its end test and loop control.
No logical graph/order witness or future record family selects runtime code. -/
namespace DynamicLexBFS.PaperRawHistoryProgram
open PaperVerifierMeter PaperRawEntryProgram

def run {width : Nat} (bits r : Nat) (seed : PaperAffineHash.Seed width) :
    List (PaperGrowingStored.Action Nat) → State → Result State
  | [],old => ⟨old,64,0⟩
  | action::rest,old =>
    let next := step bits r action seed old
    let last := run bits r seed rest next.value
    ⟨last.value,units next+units last+64,0⟩

def initialized {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : PaperHashChain.Table)
    (seed : PaperAffineHash.Seed width) (old : PaperBankProgram.Stores)
    (actions : List (PaperGrowingStored.Action Nat)) : Result State :=
  let first := PaperInitializerMean.execute bits r V outgoing incoming fresh seed old
  let last := run bits r seed actions (fromInitializer first.value)
  ⟨last.value,units first+units last+128,0⟩

end DynamicLexBFS.PaperRawHistoryProgram
