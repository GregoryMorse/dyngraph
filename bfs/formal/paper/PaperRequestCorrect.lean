module
public import PaperRequestProgram

@[expose] public section

namespace DynamicLexBFS.PaperRequestCorrect
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor PaperLinearDictionary
open PaperRequestProgram PaperVerifierMeter

theorem next_margin {width : Nat} {α : Type} (action : Action width) (words : Nat)
    (next : Option Nat → Program width α) (c : Cursor) (records : List Entry)
    (hf : PaperHashHistory.WellFormed width records)
    (hr : records.length+(meaning (.ask action words next) c records).calls<2^(width-2)) :
    records.length<2^(width-2) ∧
    (after records action).length+
      (meaning (next (reply records action)) (PaperLinearPolicy.choose c (after records action).length)
        (after records action)).calls<2^(width-2) := by
  have ht := PaperRowCounter.after_one records hf.1 action
  simp only [meaning] at hr
  omega

theorem loop_correct {width : Nat} {α : Type} (hw : 2≤width) (seed : Seed width) (program : Program width α)
    (acc : Result State) (records : List Entry) (hm : Model seed acc.value records)
    (hr : records.length+(meaning program acc.value.cursor records).calls<2^(width-2)) :
    Model seed (loop seed program acc).value.2 (meaning program acc.value.cursor records).records ∧
    (loop seed program acc).value.1=(meaning program acc.value.cursor records).answer ∧
    (loop seed program acc).value.2.cursor=(meaning program acc.value.cursor records).cursor := by
  induction program generalizing acc records with
  | halt answer words => exact ⟨hm,rfl,rfl⟩
  | ask action words next ih =>
    have hs := next_margin action words next acc.value.cursor records hm.words hr
    have hb := room_bits seed acc.value records hm hw hs.1
    have ht := step_correct seed acc.value records action hm hb
    let out := advance seed acc action words
    have hn : Model seed out.value.1 (after records action) := ht.1
    have hcur : out.value.1.cursor=PaperLinearPolicy.choose acc.value.cursor (after records action).length := ht.2.1
    have hans : out.value.2=reply records action := ht.2.2.2
    have hmargin : (after records action).length+
        (meaning (next (reply records action)) out.value.1.cursor (after records action)).calls<2^(width-2) := by
      rw [hcur];exact hs.2
    have ht := ih (reply records action) ⟨out.value.1,out.words,out.requests⟩ (after records action) hn hmargin
    simp only [loop,meaning]
    change Model seed (loop seed (next out.value.2) ⟨out.value.1,out.words,out.requests⟩).value.2 _ ∧ _ ∧ _
    rw [hans]
    simpa only [hcur] using ht

theorem replies_and_control_independent {width : Nat} {α : Type} (hw : 2≤width)
    (program : Program width α) (first second : Seed width) (left right : State) (c : Cursor) (records : List Entry)
    (hl : Model first left records) (hr : Model second right records) (hcl : left.cursor=c) (hcr : right.cursor=c)
    (hs : records.length+(meaning program c records).calls<2^(width-2)) :
    (run first program left).value.1=(run second program right).value.1 ∧
    (run first program left).value.2.cursor=(run second program right).value.2.cursor := by
  have hleft := loop_correct hw first program ⟨left,0,0⟩ records hl (by simpa only [hcl] using hs)
  have hright := loop_correct hw second program ⟨right,0,0⟩ records hr (by simpa only [hcr] using hs)
  rw [hcl] at hleft
  rw [hcr] at hright
  exact ⟨hleft.2.1.trans hright.2.1.symm,hleft.2.2.trans hright.2.2.symm⟩

end DynamicLexBFS.PaperRequestCorrect
