module
public import SparseReleaseInsertModel
public import SparseReleaseLeftModel
public import SparseReleaseRightModel
public import SparseReleaseJoinModel
public import SparseReleaseCapacity

@[expose] public section


set_option autoImplicit false

/-! All release branches compose over the same maintained full model.
Releasing an unreserved address is a checked no-op; a reserved address
is removed exactly once from the represented reservation set. -/
namespace DynamicLexBFS.SparseReleaseModel
open SparseIntervalPool SparseIntervalModel

theorem inactive (state : State) (live starts : List Nat) (handle : Nat)
    (hm : Model state live starts) (hh : state.live handle=false) :
    Model (release state handle).1 live starts ∧ (release state handle).2.length=3 := by
  constructor
  · simpa only [release,hh,Bool.false_eq_true,ite_false] using hm
  · simp only [release,hh,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil]

theorem alive (state : State) (pre post starts : List Nat) (handle : Nat)
    (hm : Model state (pre++handle::post) starts) :
    ∃ nextStarts, Model (release state handle).1 (pre++post) nextStarts := by
  cases hl : state.ends (handle-1) <;> cases hr : state.ranges (handle+1)
  · exact ⟨handle::starts,SparseReleaseInsertModel.release state pre post starts handle hm hl hr⟩
  · rename_i right
    have hs : handle+1∈starts := (hm.partition.rangeFields _).mp (by rw [hr]; rfl)
    obtain ⟨before,after,horder⟩ := IndexedSplit.member_split (handle+1) starts hs
    have hctx : Model state (pre++handle::post) (before++(handle+1)::after) := by
      rw [←horder]
      exact hm
    exact ⟨before++handle::after,SparseReleaseRightModel.release state pre post before after handle right hctx hl hr⟩
  · rename_i start
    exact ⟨starts,SparseReleaseLeftModel.release state pre post starts handle start hm hl hr⟩
  · rename_i start right
    have hs : handle+1∈starts := (hm.partition.rangeFields _).mp (by rw [hr]; rfl)
    obtain ⟨before,after,horder⟩ := IndexedSplit.member_split (handle+1) starts hs
    have hctx : Model state (pre++handle::post) (before++(handle+1)::after) := by
      rw [←horder]
      exact hm
    exact ⟨before++after,SparseReleaseJoinModel.release state pre post before after handle start right hctx hl hr⟩

theorem model (state : State) (live starts : List Nat) (handle : Nat) (hm : Model state live starts) :
    ∃ nextLive nextStarts, Model (release state handle).1 nextLive nextStarts ∧
      (∀ key, key∈nextLive ↔ key∈live ∧ key≠handle) ∧ nextLive.length≤live.length := by
  cases hh : state.live handle with
  | false =>
    have hnot : handle∉live := by
      intro hs
      have ht := (hm.partition.liveFields handle).mpr hs
      rw [hh] at ht
      cases ht
    refine ⟨live,starts,(inactive state live starts handle hm hh).1,?_,Nat.le_refl _⟩
    intro key
    constructor
    · intro hs; exact ⟨hs,fun he => hnot (he ▸ hs)⟩
    · exact fun hs => hs.1
  | true =>
    have hs : handle∈live := (hm.partition.liveFields handle).mp hh
    obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split handle live hs
    have hctx : Model state (pre++handle::post) starts := by
      rw [←horder]
      exact hm
    obtain ⟨nextStarts,hnext⟩ := alive state pre post starts handle hctx
    refine ⟨pre++post,nextStarts,hnext,?_,?_⟩
    · intro key
      rw [horder]
      exact SparseListRemove.member pre post handle key hctx.partition.liveNodup
    · rw [horder]
      simp only [List.length_append,List.length_cons]
      omega

theorem correct_cost (state : State) (live starts : List Nat) (handle : Nat) (hm : Model state live starts) :
    (∃ nextLive nextStarts, Model (release state handle).1 nextLive nextStarts ∧
      (∀ key, key∈nextLive ↔ key∈live ∧ key≠handle) ∧ nextLive.length≤live.length) ∧
      (release state handle).2.length≤23 ∧ (release state handle).1.capacity=state.capacity :=
  ⟨model state live starts handle hm,release_charge state handle,SparseReleaseCapacity.capacity state handle⟩

end DynamicLexBFS.SparseReleaseModel
