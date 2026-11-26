module
public import PaperRequestMean

@[expose] public section

/-! Sequencing of mathematical request syntax. Construction is proof data;
all scalar annotations are retained and instantiated against source programs. -/
namespace DynamicLexBFS.PaperRequestBind
open PaperHashBuckets PaperLinearCursor PaperRequestProgram

def charge {width : Nat} {α : Type} (extra : Nat) : Program width α → Program width α
  | .halt answer words => .halt answer (words+extra)
  | .ask action words next => .ask action (words+extra) next

def bind {width : Nat} {α β : Type} : Program width α → (α → Program width β) → Program width β
  | .halt answer words,next => charge words (next answer)
  | .ask action words next,cont => .ask action words (fun reply => bind (next reply) cont)

theorem meaning_charge {width : Nat} {α : Type} (extra : Nat) (program : Program width α)
    (c : Cursor) (records : List Entry) :
    meaning (charge extra program) c records=
      let out := meaning program c records
      ⟨out.answer,out.records,out.cursor,out.words+extra,out.calls⟩ := by
  cases program with
  | halt answer words => rfl
  | ask action words next => simp only [charge,meaning];congr 1;omega

theorem meaning_bind {width : Nat} {α β : Type} (program : Program width α) (next : α → Program width β)
    (c : Cursor) (records : List Entry) :
    meaning (bind program next) c records=
      let first := meaning program c records
      let last := meaning (next first.answer) first.cursor first.records
      ⟨last.answer,last.records,last.cursor,first.words+last.words,first.calls+last.calls⟩ := by
  induction program generalizing c records with
  | halt answer words => simp only [bind,meaning_charge,meaning];congr 1 <;> omega
  | ask action words cont ih =>
    simp only [bind,meaning]
    rw [ih (PaperHashChain.reply records action)]
    dsimp only
    congr 1 <;> omega

end DynamicLexBFS.PaperRequestBind
