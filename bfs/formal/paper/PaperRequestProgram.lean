module
public import PaperChildWordCost

@[expose] public section

/-! Mathematical syntax and operational semantics of dictionary clients.
Syntax and logical record lists are proof data, not runtime allocations.
Execution uses actual dictionary replies and has no logical-record argument.
Its accumulator is ghost; every dictionary and fixed word operation is charged. -/
namespace DynamicLexBFS.PaperRequestProgram
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor
open PaperLinearDictionary PaperVerifierMeter

inductive Program (width : Nat) (α : Type) where
  | halt (answer : α) (words : Nat)
  | ask (action : Action width) (words : Nat) (next : Option Nat → Program width α)

structure View (α : Type) where
  answer : α
  records : List Entry
  cursor : Cursor
  words : Nat
  calls : Nat

def meaning {width : Nat} {α : Type} : Program width α → Cursor → List Entry → View α
  | .halt answer words,c,records => ⟨answer,records,c,words,0⟩
  | .ask action words next,c,records =>
    let out := meaning (next (reply records action))
      (PaperLinearPolicy.choose c (after records action).length) (after records action)
    ⟨out.answer,out.records,out.cursor,out.words+words,out.calls+1⟩

def advance {width : Nat} (seed : Seed width) (acc : Result State) (action : Action width) (words : Nat) :
    Result (State × Option Nat) :=
  let out := PaperLinearDictionary.step acc.value.cursor seed acc.value.table acc.value.count action
  ⟨out.value,acc.words+units out+words+128,acc.requests⟩

def loop {width : Nat} {α : Type} (seed : Seed width) : Program width α → Result State → Result (α × State)
  | .halt answer words,acc => ⟨(answer,acc.value),acc.words+words+64,acc.requests⟩
  | .ask action words next,acc =>
    let out := advance seed acc action words
    loop seed (next out.value.2) ⟨out.value.1,out.words,out.requests⟩

def run {width : Nat} {α : Type} (seed : Seed width) (program : Program width α) (old : State) :=
  loop seed program ⟨old,0,0⟩

theorem meaning_wellFormed {width : Nat} {α : Type} (program : Program width α) (c : Cursor) (records : List Entry)
    (hf : PaperHashHistory.WellFormed width records) : PaperHashHistory.WellFormed width (meaning program c records).records := by
  induction program generalizing c records with
  | halt answer words => exact hf
  | ask action words next ih => exact ih (reply records action) _ _ (PaperHashHistory.after_wellFormed records action hf)

end DynamicLexBFS.PaperRequestProgram
