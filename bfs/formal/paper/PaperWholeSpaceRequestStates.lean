module
public import PaperWholeSpaceBank

@[expose] public section

/-! Observer of logical records immediately before and after the actual
dictionary requests. The predicates and records are proof data. The
intermediate storage inside each request is counted by the existing
dictionary operation theorem. -/
namespace DynamicLexBFS.PaperWholeSpaceRequestStates
open PaperHashBuckets PaperHashChain PaperLinearCursor

def Throughout {width : Nat} {α : Type} (ok : List Entry → Prop) :
    PaperRequestProgram.Program width α → Cursor → List Entry → Prop
  | .halt _ _, _, records => ok records
  | .ask action _ next, c, records =>
    let updated := after records action
    ok records ∧ Throughout ok (next (reply records action))
      (PaperLinearPolicy.choose c updated.length) updated

def Across {width : Nat} {α : Type} (ok : PaperBankProgram.Records → Prop) :
    PaperBankProgram.Program width α → PaperBankProgram.Records → PaperBankProgram.Cursors → Prop
  | .halt _ _, records, _ => ok records
  | .call bank client _ next, records, cursors =>
    let out := PaperRequestProgram.meaning client (cursors bank) (records bank)
    Throughout (fun live => ok (PaperBankProgram.put records bank live)) client (cursors bank) (records bank) ∧
      Across ok (next out.answer) (PaperBankProgram.put records bank out.records)
        (PaperBankProgram.put cursors bank out.cursor)

end DynamicLexBFS.PaperWholeSpaceRequestStates
