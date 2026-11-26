module
public import PaperWholeSpaceInitialSearch

@[expose] public section

/-! D4.3 / LEX:complexity:certificate_space. The release-aware search
reads adjacency banks without changing their occupied records. The row
inventory survives the same initialized and resumed program execution. -/
namespace DynamicLexBFS.PaperWholeSpaceRowFrame
open PaperBankProgram PaperWholeSpaceStoredStep

def Agree (left right : Records) : Prop :=
  left .outgoing=right .outgoing ∧ left .incoming=right .incoming

def Preserves {width : Nat} {α : Type} (p : Program width α) : Prop :=
  ∀ records cursors bank, bank=.outgoing ∨ bank=.incoming →
    (meaning p records cursors).records bank=records bank

theorem halt {width : Nat} {α : Type} (a : α) (work : Nat) :
    Preserves (.halt (width:=width) a work) := fun _ _ _ _ => rfl

theorem charge {width : Nat} {α : Type} (p : Program width α) (h : Preserves p) (extra : Nat) :
    Preserves (PaperBankProgram.charge extra p) := by
  intro records cursors bank row
  rw [meaning_charge]
  exact h records cursors bank row

theorem bind {width : Nat} {α β : Type} (p : Program width α) (k : α → Program width β)
    (first : Preserves p) (next : ∀ a,Preserves (k a)) : Preserves (PaperBankProgram.bind p k) := by
  intro records cursors bank row
  rw [meaning_bind]
  let view := meaning p records cursors
  exact (next view.answer view.records view.cursors bank row).trans (first records cursors bank row)

theorem lift_unrelated {width : Nat} {α : Type} (bank : Bank) (p : PaperRequestProgram.Program width α)
    (other : bank=.certificate ∨ bank=.done) : Preserves (lift bank p) := by
  intro records cursors item row
  have disjoint : item≠bank := by
    rcases row with rfl | rfl <;> rcases other with rfl | rfl <;> decide
  rw [meaning_lift]
  simp only [put,ite_eq_right disjoint]

theorem read (width bits v : Nat) (bank : Bank) (side : PaperRowWordModel.Native) :
    Preserves (PaperStoredSearchRead.read width bits v bank side) := by
  intro records cursors item _
  rw [PaperStoredSearchRead.read,meaning_lift]
  have same : (PaperRequestProgram.meaning (PaperRowReadWord.program width bits v side)
      (cursors bank) (records bank)).records=records bank := by
    simp only [PaperRowReadWord.program,PaperRequestBind.meaning_charge,PaperRequestBind.meaning_bind,
      PaperRowWordModel.get,PaperRowWordModel.count,PaperRequestProgram.meaning,PaperHashChain.after]
  simp only [same,put_same]

theorem scan (width bits : Nat) (xs : List Nat) : Preserves (PaperStoredSearchRead.scan width bits xs) := by
  induction xs with
  | nil => exact halt false 64
  | cons p rest ih =>
    rw [PaperStoredSearchRead.scan]
    apply charge _ _ 64
    apply bind _ _ (lift_unrelated .done _ (Or.inr rfl))
    intro found
    split
    · exact halt true 64
    · exact ih

theorem reach (width bits r v : Nat) (side : PaperRowWordModel.Native) :
    Preserves (PaperStoredSearchRead.reach width bits r v side) := by
  rw [PaperStoredSearchRead.reach]
  split
  · exact halt true 64
  · exact charge _ (bind _ _ (read width bits v .incoming side) (scan width bits)) 128

theorem advance (width bits next slot c v time : Nat) (side : PaperRowWordModel.Native) :
    Preserves (PaperWholeSpaceStoredStep.advance width bits next slot c v time side) := by
  have popFrame : Preserves (pop width bits next slot c v time) := by
    unfold pop
    apply charge _ _ 128
    apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl)); intro target
    apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl)); intro regs
    apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl)); intro empty
    exact bind _ _ (lift_unrelated .done _ (Or.inr rfl)) (fun _ => halt regs 64)
  unfold PaperWholeSpaceStoredStep.advance
  exact charge _ (bind _ _ popFrame (fun _ => bind _ _ (read width bits v .outgoing side)
    (fun _ => lift_unrelated .certificate _ (Or.inl rfl)))) 128

theorem finish (width bits r : Nat) (outgoing incoming : PaperRowWordModel.Native) (fuel time next slot : Nat) :
    Preserves (PaperWholeSpaceStoredFinish.finish width bits r outgoing incoming fuel time next slot) := by
  induction fuel generalizing time next slot with
  | zero => exact halt ([],next,slot) 64
  | succ fuel ih =>
    rw [PaperWholeSpaceStoredFinish.finish]
    apply charge _ _ 128
    apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl))
    intro found
    rcases found with _ | ⟨cell,v⟩
    · exact halt ([],next,slot) 64
    apply bind _ _ (reach width bits r v incoming)
    intro reached
    split
    · exact bind _ _ (advance width bits next slot cell v time outgoing) (fun regs =>
        bind _ _ (ih (time+1) regs.1 regs.2) (fun tail => halt (v::tail.1,tail.2) 64))
    · exact halt ([],next,slot) 64

theorem initial_search (width bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native) :
    Preserves (PaperWholeSpaceInitialSearch.program width bits r V outgoing incoming) := by
  unfold PaperWholeSpaceInitialSearch.program
  apply charge
  apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl))
  intro regs
  apply bind _ _ (lift_unrelated .certificate _ (Or.inl rfl))
  intro found
  rcases found with _ | ⟨cell,v⟩
  · exact halt ([],regs) 64
  apply bind _ _ (advance width bits regs.1 regs.2 cell v 1 outgoing)
  intro next
  exact bind _ _ (finish width bits r outgoing incoming _ 2 next.1 next.2)
    (fun tail => halt (v::tail.1,tail.2) 128)

end DynamicLexBFS.PaperWholeSpaceRowFrame
