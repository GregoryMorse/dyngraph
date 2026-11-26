module
public import PaperBoundaryProgram

@[expose] public section

/-! D1 / S03.cost: LEX:thm:complexity and LEX:lem:levels. Complete boundary
word/request accounting with the SAME array invariant and execution. The cut
decomposition is an OLD-state proof view, never a runtime prefix traversal. -/
namespace DynamicLexBFS.PaperBoundaryCost
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

theorem step_bound (r : α) (levels : α → Nat) (state : BoundaryArray.State) (prev : α) (time : Nat) (v : α) :
    units (PaperBoundaryProgram.step r levels state prev time v)≤256 ∧
    (PaperBoundaryProgram.step r levels state prev time v).requests=2 := by
  by_cases hc : BoundaryTrace.changeLevel r levels prev v=true
  · by_cases hp : BoundaryArray.peek state=some (time-1)
    · exact ⟨by simp only [PaperBoundaryProgram.step,ite_eq_left hc,ite_eq_left hp,units];decide,
        by simp only [PaperBoundaryProgram.step,ite_eq_left hc,ite_eq_left hp]⟩
    · exact ⟨by simp only [PaperBoundaryProgram.step,ite_eq_left hc,ite_eq_right hp,PaperBoundaryProgram.push,units];decide,
        by simp only [PaperBoundaryProgram.step,ite_eq_left hc,ite_eq_right hp,PaperBoundaryProgram.push]⟩
  · exact ⟨by simp only [PaperBoundaryProgram.step,ite_eq_right hc,units];decide,
      by simp only [PaperBoundaryProgram.step,ite_eq_right hc]⟩

theorem resume_bound (r : α) (levels : α → Nat) (state : BoundaryArray.State) (prev : α) (time : Nat) (xs : List α) :
    units (PaperBoundaryProgram.run r levels state prev time xs)≤512*(xs.length+1) ∧
    (PaperBoundaryProgram.run r levels state prev time xs).requests=2*xs.length := by
  induction xs generalizing state prev time with
  | nil => exact ⟨by change 64≤512;decide,rfl⟩
  | cons v vs ih =>
    have hs := step_bound r levels state prev time v
    have ht := ih (PaperBoundaryProgram.step r levels state prev time v).value v (time+1)
    simp only [PaperBoundaryProgram.run,List.length_cons,units]
    simp only [units] at hs ht;omega

theorem resume_correct (r : α) (levels : α → Nat) (pre suffix : List α) (state : BoundaryArray.State)
    (hr : pre.head?=some r) (hm : BoundaryArray.Model state (BoundaryTrace.build r levels pre)) :
    BoundaryArray.Model (PaperBoundaryProgram.run r levels state (BoundaryTrace.last r pre) (pre.length+1) suffix).value
      (BoundaryTrace.build r levels (pre++suffix)) ∧
    units (PaperBoundaryProgram.run r levels state (BoundaryTrace.last r pre) (pre.length+1) suffix)≤512*(suffix.length+1) := by
  have he := (PaperBoundaryProgram.run_refines r levels state (BoundaryTrace.last r pre) (pre.length+1) suffix).1
  exact ⟨by rw [he];exact (BoundaryResume.run_correct_cost r levels pre suffix state hr hm).1,
    (resume_bound r levels state (BoundaryTrace.last r pre) (pre.length+1) suffix).1⟩

omit [DecidableEq α] in
theorem trim_correct (state : BoundaryArray.State) (T : Nat) (kept dropped : List Nat)
    (hm : BoundaryArray.Model state (kept++dropped)) (hk : ∀ v∈kept,v<T) (hd : ∀ v∈dropped,T≤v) :
    BoundaryArray.Model (PaperBoundaryProgram.trim state T).value (if kept=[] then [1] else kept) ∧
    units (PaperBoundaryProgram.trim state T)≤32768*(dropped.length+1) := by
  have hs := BoundaryTrim.trim_correct_cost state T kept dropped hm hk hd
  have he := PaperBoundaryProgram.trim_refines state T
  exact ⟨by rw [he.1];exact hs.1,by have h:=hs.2;have k:=he.2;omega⟩

end DynamicLexBFS.PaperBoundaryCost
