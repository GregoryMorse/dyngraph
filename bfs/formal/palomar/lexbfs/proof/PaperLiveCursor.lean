module
public import PaperStoredResumeMean

@[expose] public section

/-! LEX:thm:complexity / S04.expectation: a reply-driven linked cursor.
Only the existing single-read law is parameterized. Traversal length, output
and cost are conclusions of the loop, never primitive contracts. -/
namespace DynamicLexBFS.PaperLiveCursor
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def read {width : Nat} {κ : Type} [DecidableEq κ] (next : κ → Program width κ) (stop : κ) :
    Nat → κ → Program width (List κ)
  | 0,_ => .halt [] 64
  | fuel+1,start => charge 64 (bind (next start) (fun found =>
      if found=stop then .halt [] 64 else
        bind (read next stop fuel found) (fun tail => .halt (found::tail) 64)))

theorem correct {width : Nat} {κ : Type} [DecidableEq κ]
    (next : κ → Program width κ) (link : κ → κ) (stop : κ) (valid : κ → Prop)
    (records : List Entry)
    (primitive : ∀ start c,valid start →
      let out := meaning (next start) c records
      out.answer=link start ∧ out.records=records ∧ out.words≤64 ∧ out.calls≤1)
    (closed : ∀ start,valid start → valid (link start)) (fuel : Nat) (start : κ) (c : Cursor)
    (hs : valid start) :
    let view := meaning (read next stop fuel start) c records
    let source := LinkedRead.read link stop fuel start
    view.answer=source.1 ∧ view.records=records ∧
      view.words≤512*(source.2+1) ∧ view.calls≤source.2 := by
  induction fuel generalizing start c with
  | zero => exact ⟨rfl,rfl,by change 64≤512;decide,Nat.le_refl _⟩
  | succ fuel ih =>
    let first := meaning (next start) c records
    have step := primitive start c hs
    by_cases ended : link start=stop
    · simp only [read,meaning_charge,meaning_bind,step.1,step.2.1,LinkedRead.read,ite_eq_left ended,meaning]
      refine ⟨by trivial,by trivial,?_,?_⟩
      · have words : first.words≤64 := step.2.2.1
        change first.words+64+64≤512*(1+1);omega
      · exact Nat.le_trans step.2.2.2 (Nat.le_refl _)
    · let tail := meaning (read next stop fuel (link start)) first.cursor records
      let rest := LinkedRead.read link stop fuel (link start)
      have continued := ih (link start) first.cursor (closed start hs)
      simp only [read,meaning_charge,meaning_bind,step.1,step.2.1,LinkedRead.read,ite_eq_right ended,meaning]
      refine ⟨congrArg (List.cons (link start)) continued.1,continued.2.1,?_,?_⟩
      · have a : first.words≤64 := step.2.2.1
        have b : tail.words≤512*(rest.2+1) := continued.2.2.1
        change first.words+(tail.words+64)+64≤512*(rest.2+2+1);omega
      · have a : first.calls≤1 := step.2.2.2
        have b : tail.calls≤rest.2 := continued.2.2.2
        change first.calls+(tail.calls+0)≤rest.2+2;omega

end DynamicLexBFS.PaperLiveCursor
