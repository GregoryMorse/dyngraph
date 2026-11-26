module
public import PaperLinearHistory

@[expose] public section

/-! Segments use the actual earlier dictionary state and the original seed.
Only the ghost operation meter is reset. Numeric safety is proved from a
record-count/request-length margin; no desired cost is an input contract. -/
namespace DynamicLexBFS.PaperDictionarySegment
open PaperHashBuckets PaperHashChain PaperHashHistory PaperAffineHash
open PaperLinearCursor PaperLinearDictionary PaperLinearHistory PaperVerifierMeter

theorem safe_margin {width : Nat} (records : List Entry) (actions : List (Action width))
    (hf : WellFormed width records) (hr : records.length+actions.length<2^(width-2)) :
    Safe width records actions := by
  induction actions generalizing records with
  | nil => exact hr
  | cons action rest ih =>
    have ht := PaperRowCounter.after_one records hf.1 action
    exact ⟨by simp only [List.length_cons] at hr;omega,
      ih (after records action) (after_wellFormed records action hf) (by
        simp only [List.length_cons] at hr;omega)⟩

theorem final_append {width : Nat} (records : List Entry) (first last : List (Action width)) :
    finalRecords records (first++last)=finalRecords (finalRecords records first) last := by
  induction first generalizing records with
  | nil => rfl
  | cons action rest ih => exact ih (after records action)

theorem safe_append {width : Nat} (records : List Entry) (first last : List (Action width))
    (hs : Safe width records (first++last)) :
    Safe width records first ∧ Safe width (finalRecords records first) last := by
  induction first generalizing records with
  | nil => exact ⟨by cases last with | nil => exact hs | cons a rest => exact hs.1,hs⟩
  | cons action rest ih =>
    have ht := ih (after records action) hs.2
    exact ⟨⟨hs.1,ht.1⟩,ht.2⟩

def segment {width : Nat} (seed : Seed width) (old : State) (actions : List (Action width)) : Result State :=
  loop seed ⟨old,0,0⟩ actions

theorem correct_mean {width : Nat} (hw : 2≤width) (old : Seed width → State) (c : Cursor)
    (records : List Entry) (actions : List (Action width))
    (hm : ∀ seed,Model seed (old seed) records) (hc : ∀ seed,(old seed).cursor=c)
    (hr : records.length+actions.length<2^(width-2)) :
    (∀ seed,Model seed (segment seed (old seed) actions).value (finalRecords records actions)) ∧
      mean (fun seed => units (segment seed (old seed) actions))≤131072*(actions.length+1)*samples width := by
  have hs := safe_margin records actions (hm (sample width 0 0)).words hr
  refine ⟨fun seed => loop_correct seed hw ⟨old seed,0,0⟩ records actions (hm seed) hs,?_⟩
  have ht := loop_mean hw (fun seed => ⟨old seed,0,0⟩) c records actions hm hc hs
  have hz : (fun seed : Seed width => units (⟨old seed,0,0⟩ : Result State))=(fun _ => 0) := by
    funext seed;rfl
  rw [hz,mean_constant] at ht
  simpa only [segment,Nat.mul_zero,Nat.zero_add] using ht

theorem initialized_segment {width : Nat} (hw : 2≤width) (fresh : Table)
    (first last : List (Action width)) (hs : Safe width [] first)
    (hr : (finalRecords [] first).length+last.length<2^(width-2)) :
    (∀ seed,Model seed (segment seed (run seed fresh first).value last).value
      (finalRecords [] (first++last))) ∧
    mean (fun seed => units (segment seed (run seed fresh first).value last))≤
      131072*(last.length+1)*samples width := by
  have ht := (initialized_correct_mean hw fresh first hs).1
  have out := correct_mean hw (fun seed => (run seed fresh first).value) (control ⟨0,0⟩ [] first)
    (finalRecords [] first) last (fun seed => (ht seed).1) (fun seed => (ht seed).2) hr
  rw [final_append]
  exact out

end DynamicLexBFS.PaperDictionarySegment
