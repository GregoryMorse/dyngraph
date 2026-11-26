module
public import SparseInsertFrame
public import SparseInsertFields
public import SparseRangeLinks

@[expose] public section


set_option autoImplicit false

/-! Actual head insertion is checked against the circular insertion
program, with head presence derived from the maintained full model. -/
namespace DynamicLexBFS.SparseInsertLinks
open SparseIntervalPool SparseIntervalModel

theorem heap (state : State) (live starts : List Nat) (fresh : Nat)
    (hm : Model state live starts) (hf : fresh≠0) :
    lift (insertRange state fresh).1 (IndexedLinks.last 0 (fresh::starts))=
      IndexedLinks.insertBeforeState (lift state (IndexedLinks.last 0 starts)) state.first fresh := by
  have hh : state.first=0 ∨ ∃ range, state.ranges state.first=some range := by
    have hs : state.first∈0::starts := by
      rw [first_eq state starts hm.links]
      exact IndexedLinks.head_member 0 starts
    rcases List.mem_cons.mp hs with hz | hk
    · exact Or.inl hz
    · exact Or.inr (SparseRangeLinks.present state live starts hm state.first hk)
  have hfields := SparseInsertFields.fields state fresh hh
  have ht : IndexedLinks.last 0 (fresh::starts)=
      if state.first=0 then fresh else IndexedLinks.last 0 starts := by
    cases starts with
    | nil =>
      have hzero : state.first=0 := first_eq state [] hm.links
      simp only [hzero,ite_true,IndexedLinks.last]
    | cons key keys =>
      have hfirst : state.first=key := first_eq state (key::keys) hm.links
      obtain ⟨range,_,hp,_,_⟩ := hm.partition.rangeBounds key List.mem_cons_self
      have hnonzero : state.first≠0 := by omega
      simp only [ite_eq_right hnonzero,IndexedLinks.last]
  have hp : (lift state (IndexedLinks.last 0 starts)).prev state.first=0 := by
    rw [first_eq state starts hm.links]
    exact (IndexedLinks.links_gap _ 0 [] starts hm.links).1
  rw [SparseLiftFrames.lift_frame,SparseInsertFields.head,ht,hfields.1,hfields.2,
    SparseLiftFrames.lift_frame]
  rw [SparseLiftFrames.lift_frame] at hp
  exact SparseInsertFrame.equation state.first (IndexedLinks.last 0 starts) fresh
    (SparseLinkViews.next state) (SparseLinkViews.previous state) hf hp

theorem links (state : State) (live starts : List Nat) (fresh : Nat)
    (hm : Model state live starts) (hf : fresh∉0::starts) : Links (insertRange state fresh).1 (fresh::starts) := by
  have hz : fresh≠0 := fun he => hf (List.mem_cons.mpr (Or.inl he))
  change IndexedLinks.Rep (lift (insertRange state fresh).1 (IndexedLinks.last 0 (fresh::starts))) 0 _
  rw [heap state live starts fresh hm hz,first_eq state starts hm.links]
  exact IndexedLinks.insert_rep _ 0 fresh [] starts hm.links hf

end DynamicLexBFS.SparseInsertLinks
