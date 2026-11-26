module
public import PaperWholeSpaceDictionaryBounds

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The SAME reply-driven dictionary
client derives every intermediate model, cursor, occupancy change and word
margin. Internal dictionary storage is counted separately from caller data. -/
namespace DynamicLexBFS.PaperWholeSpaceDictionaryProgram
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor
open PaperLinearDictionary PaperRequestProgram PaperWholeSpaceDictionary

theorem program_bound {width : Nat} {α : Type} (hw : 2≤width) (seed : Seed width) (program : Program width α)
    (state : PaperLinearDictionary.State) (records : List Entry) (model : Model seed state records)
    (room : records.length+(meaning program state.cursor records).calls<2^(width-2)) :
    ∀ point,point∈programPoints seed program state →
      point≤128*(records.length+(meaning program state.cursor records).calls+1) := by
  induction program generalizing state records with
  | halt answer words =>
    have oldRoom : records.length<2^(width-2):=by simpa only [meaning,Nat.add_zero] using room
    have bits:=room_bits seed state records model hw oldRoom
    have resident:=(PaperCertificateSpaceDictionary.bound seed state records model (by omega)).1
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    simp only [meaning]
    omega
  | ask action words next ih =>
    have margin:=PaperRequestCorrect.next_margin action words next state.cursor records model.words room
    have bits:=room_bits seed state records model hw margin.1
    let out:=PaperLinearDictionary.step state.cursor seed state.table state.count action
    have checked:=PaperLinearDictionary.step_correct seed state records action model bits
    have postRoom : (after records action).length+
        (meaning (next out.value.2) out.value.1.cursor (after records action)).calls<2^(width-2):=by
      rw [checked.2.1,checked.2.2.2]
      exact margin.2
    have tail:=ih out.value.2 out.value.1 (after records action) checked.1 postRoom
    have changed:=PaperRowCounter.after_one records model.words.1 action
    have calls : (meaning (.ask action words next) state.cursor records).calls=
        (meaning (next out.value.2) out.value.1.cursor (after records action)).calls+1:=by
      rw [checked.2.1,checked.2.2.2]
      rfl
    intro point member
    change point∈stepPoints state seed action++programPoints seed (next out.value.2) out.value.1 at member
    rw [calls]
    rcases List.mem_append.mp member with first | rest
    · have bound:=PaperWholeSpaceDictionaryBounds.step_bound seed state records action model bits point first
      omega
    · have bound:=tail point rest
      omega

theorem correct_space {width : Nat} {α : Type} (hw : 2≤width) (seed : Seed width) (program : Program width α)
    (state : PaperLinearDictionary.State) (records : List Entry) (model : Model seed state records)
    (room : records.length+(meaning program state.cursor records).calls<2^(width-2)) :
    Model seed (run seed program state).value.2 (meaning program state.cursor records).records ∧
      (run seed program state).value.1=(meaning program state.cursor records).answer ∧
      ∀ point,point∈programPoints seed program state →
        point≤128*(records.length+(meaning program state.cursor records).calls+1) := by
  have correct:=PaperRequestCorrect.loop_correct hw seed program ⟨state,0,0⟩ records model room
  exact ⟨correct.1,correct.2.1,program_bound hw seed program state records model room⟩

end DynamicLexBFS.PaperWholeSpaceDictionaryProgram
