module
public import PaperRecordingCells

@[expose] public section

/-! Complete bounded clients for actual indexed front access, pop and named
focus. The member/outer dictionaries are queried, never enumerated. -/
namespace DynamicLexBFS.PaperRecordingFront
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def peek (state : IndexedRefinement.State α) : Result (Option (Nat × α)) :=
  let c := state.outer.next 0
  if c=0 then ⟨none,64,1⟩ else
    match state.members.links.next (IndexedCells.sentinel c) with
    | .inl _ => ⟨none,64,2⟩
    | .inr v => ⟨some (c,v),64,2⟩

omit [DecidableEq α] in
theorem peek_refines (state : IndexedRefinement.State α) :
    (peek state).value=(IndexedFront.peek state).1 ∧ units (peek state) ≤ 128 := by
  by_cases hc : state.outer.next 0=0
  · exact ⟨by simp only [peek,IndexedFront.peek,ite_eq_left hc],
      by simp only [peek,ite_eq_left hc,units]; omega⟩
  · cases hm : state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) <;>
      exact ⟨by simp only [peek,IndexedFront.peek,ite_eq_right hc,hm],
        by simp only [peek,ite_eq_right hc,hm,units]; omega⟩

def pop (state : IndexedRefinement.State α) : Result (Option α × IndexedRefinement.State α) :=
  let front := peek state
  match front.value with
  | none => ⟨(none,state),front.words+64,front.requests⟩
  | some (c,v) =>
      let erased := PaperRecordingCells.erase state.members v
      let empty := PaperRecordingCells.emptyCell erased.value c
      if empty.value then
        let outer := PaperRecordingLinks.unlink state.outer c
        ⟨(some v,⟨erased.value,outer.value⟩),front.words+erased.words+empty.words+outer.words+64,
          front.requests+erased.requests+empty.requests+outer.requests⟩
      else
        ⟨(some v,⟨erased.value,state.outer⟩),front.words+erased.words+empty.words+64,
          front.requests+erased.requests+empty.requests⟩

theorem pop_refines (state : IndexedRefinement.State α) :
    (pop state).value=((IndexedFront.pop state).1,(IndexedFront.pop state).2.1) ∧
      units (pop state) ≤ 1024 := by
  have hp := peek_refines state
  cases hf : (IndexedFront.peek state).1 with
  | none =>
    refine ⟨?_,?_⟩
    · simp only [pop,hp.1,hf,IndexedFront.pop]
    · simp only [pop,hp.1,hf,units]
      simp only [units] at hp
      omega
  | some pair =>
    rcases pair with ⟨c,v⟩
    have he := PaperRecordingCells.erase_refines state.members v
    have hm := PaperRecordingCells.empty_refines (IndexedCells.erase state.members v).1 c
    have ho := PaperRecordingLinks.unlink_refines state.outer c
    cases hb : IndexedCells.emptyCell (IndexedCells.erase state.members v).1 c with
    | false =>
      refine ⟨?_,?_⟩
      · simp only [pop,hp.1,hf,he.1,hm.1,hb,Bool.false_eq_true,ite_false,IndexedFront.pop]
      · simp only [pop,hp.1,hf,he.1,hm.1,hb,Bool.false_eq_true,ite_false,units]
        simp only [units] at hp he hm
        omega
    | true =>
      refine ⟨?_,?_⟩
      · simp only [pop,hp.1,hf,he.1,hm.1,hb,ite_true,ho.1,IndexedFront.pop]
      · simp only [pop,hp.1,hf,he.1,hm.1,hb,ite_true,units]
        simp only [units] at hp he hm ho
        omega

def focus (state : IndexedRefinement.State α) (v : α) :
    Result (Option Nat × IndexedRefinement.State α) :=
  match state.members.owner v with
  | none => ⟨(none,state),64,1⟩
  | some c =>
      if c=state.outer.next 0 ∧ c≠0 then
        let erased := PaperRecordingCells.erase state.members v
        let filled := PaperRecordingCells.prepend erased.value v c
        ⟨(some c,⟨filled.value,state.outer⟩),erased.words+filled.words+64,
          erased.requests+filled.requests+2⟩
      else ⟨(none,state),64,2⟩

theorem focus_refines (state : IndexedRefinement.State α) (v : α) :
    (focus state v).value=((IndexedFocus.focus state v).1,(IndexedFocus.focus state v).2.1) ∧
      units (focus state v) ≤ 1024 := by
  cases hs : state.members.owner v with
  | none => exact ⟨by simp only [focus,IndexedFocus.focus,hs],by simp only [focus,hs,units]; omega⟩
  | some c =>
    by_cases ht : c=state.outer.next 0 ∧ c≠0
    · have he := PaperRecordingCells.erase_refines state.members v
      have hf := PaperRecordingCells.prepend_refines (IndexedCells.erase state.members v).1 v c
      refine ⟨?_,?_⟩
      · simp only [focus,IndexedFocus.focus,hs,ite_eq_left ht,he.1,hf.1]
      · simp only [focus,hs,ite_eq_left ht,he.1,units]
        simp only [units] at he hf
        omega
    · exact ⟨by simp only [focus,IndexedFocus.focus,hs,ite_eq_right ht],
        by simp only [focus,hs,ite_eq_right ht,units]; omega⟩

end DynamicLexBFS.PaperRecordingFront
