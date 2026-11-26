module
public import PaperRecordingStep

@[expose] public section

/-! S03.cost, dependency of LEX:thm:complexity: the actual incoming-row
reachability test. Every inspected predecessor pays for its loop work and
indexed visited lookup. The graph-row lookup is charged separately. -/
namespace DynamicLexBFS.PaperLeafReach
open PaperVerifierMeter
variable {α : Type}

def scan (store : α → Bool) : List α → Result Bool
  | [] => ⟨false,64,0⟩
  | p::ps =>
    if store p then ⟨true,64,1⟩ else
      let out := scan store ps
      ⟨out.value,out.words+64,out.requests+1⟩

theorem scan_refines (store : α → Bool) (ps : List α) :
    (scan store ps).value=(IndexedReach.scan store ps).1 ∧
      units (scan store ps) ≤ 128*(IndexedReach.scan store ps).2+64 := by
  induction ps with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons p ps ih =>
    cases hs : store p with
    | true =>
      exact ⟨by simp only [scan,IndexedReach.scan,hs,ite_true],
        by simp only [scan,IndexedReach.scan,hs,ite_true,units]; omega⟩
    | false =>
      refine ⟨?_,?_⟩
      · simp only [scan,IndexedReach.scan,hs,Bool.false_eq_true,ite_false,ih.1]
      · simp only [scan,IndexedReach.scan,hs,Bool.false_eq_true,ite_false,units]
        simp only [units] at ih
        omega

variable [DecidableEq α]

def test (pred : α → List α) (r : α) (store : α → Bool) (v : α) : Result Bool :=
  if v=r then ⟨true,64,0⟩ else
    let out := scan store (pred v)
    ⟨out.value,out.words+64,out.requests+1⟩

theorem test_refines (pred : α → List α) (r : α) (store : α → Bool) (v : α) :
    (test pred r store v).value=(IndexedReach.test pred r store v).1 ∧
      units (test pred r store v) ≤ 128*(IndexedReach.test pred r store v).2 := by
  by_cases hv : v=r
  · exact ⟨by simp only [test,IndexedReach.test,ite_eq_left hv],
      by simp only [test,IndexedReach.test,ite_eq_left hv,units]; omega⟩
  · have h := scan_refines store (pred v)
    refine ⟨?_,?_⟩
    · simp only [test,IndexedReach.test,ite_eq_right hv,h.1]
    · simp only [test,IndexedReach.test,ite_eq_right hv,units]
      simp only [units] at h
      omega

omit [DecidableEq α] in
theorem peek_charge_positive (state : IndexedRefinement.State α) :
    2 ≤ (IndexedFront.peek state).2 := by
  by_cases hc : state.outer.next 0=0
  · simp only [IndexedFront.peek,ite_eq_left hc]; omega
  · cases hm : state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) <;>
      simp only [IndexedFront.peek,ite_eq_right hc,hm] <;> omega

end DynamicLexBFS.PaperLeafReach
