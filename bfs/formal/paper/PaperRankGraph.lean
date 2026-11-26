module
public import PaperRankOps
public import PaperLexCore

@[expose] public section

/-! S01.model / S03.maintenance, for LEX:extra:cache and LEX:thm:complexity.
Instantiate the bounded rank loops on the actual composed graph update.
Array ranges follow from the old invariant and the computed new rooted order;
they are not extra contracts requiring the caller to guess the new suffix. -/
namespace DynamicLexBFS.PaperRankGraph
open Completion PaperRankOps
variable {α : Type} [DecidableEq α]

theorem old_closed (ins : Bool) (E : α → α → Bool) (pivot y : α) (V : List α)
    (hy : y ∈ V) (hc : Closed (Dynamic.update ins E pivot y) V) : Closed E V := by
  intro u hu v huv
  by_cases hv : v = y
  · simpa only [hv] using hy
  · apply hc u hu v
    unfold Dynamic.update
    split
    next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
    next => exact huv

theorem rooted_length (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hc : Closed E V) (ho : RootedOrder E r V order) : order.length ≤ V.length := by
  apply ho.2.1.length_le_of_subset
  intro v hv
  exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)

/-- Exact same rank store as the rank replacement inside the stored graph
procedure, not an unrelated cheap computation next to it. -/
theorem update_rank_same (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α) :
    (PaperLexCore.update ins E r pivot y V pre post state hm succ pred).state.base.base.rank =
      (RankStore.replace state.base.base.rank
        ((state.base.base.core.globalOrder.position pivot).getD 0)
        state.base.base.core.globalOrder.count
        (PaperLexCore.update ins E r pivot y V pre post state hm succ pred).suffix).1 := rfl

theorem update_rank_realized (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hc : Closed (Dynamic.update ins E pivot y) V) :
    let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
    let ranked := PaperRankOps.replace state.base.base.rank (pre.length+1)
      (pre.length+1+post.length) out.suffix
    ReplaceRuns V.length state.base.base.rank (pre.length+1)
      (pre.length+1+post.length) out.suffix ranked ∧
      ranked.cells = out.state.base.base.rank ∧
      ranked.words = 12*post.length+16*out.suffix.length+24 ∧
      ranked.words ≤ 28*(remaining V (pre ++ [pivot])).length+24 := by
  let kept := pre ++ [pivot]
  let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
  have hnew := PaperLexCore.update_rooted ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hc
  have hold : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.core.core.rooted
  have hclosed := old_closed ins E pivot y V hy hc
  have hlo := rooted_length E r V _ hr hclosed hold
  have hln := rooted_length (Dynamic.update ins E pivot y) r V _ hr hc hnew
  have hfitold : Fits V.length (pre.length+1+1) post.length := by
    simp only [Fits,List.length_append,List.length_singleton,kept] at hlo ⊢
    omega
  have hfitnew : Fits V.length (pre.length+1+1) out.suffix.length := by
    simp only [Fits,List.length_append,List.length_singleton] at hln ⊢
    change pre.length+1+out.suffix.length ≤ V.length at hln
    omega
  have ht := GlobalOrder.pivot_position state.base.base.core.globalOrder pre post pivot
    hm.core.core.core.core.globalOrder
  have hcount : state.base.base.core.globalOrder.count = pre.length+1+post.length := by
    simpa only [CircularCore.project,List.length_append,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using hm.core.core.core.core.globalOrder.2.2
  have hsame := update_rank_same ins E r pivot y V pre post state hm succ pred
  rw [ht,Option.getD_some,hcount] at hsame
  have he := congrArg Prod.fst (replace_refines state.base.base.rank (pre.length+1)
    (pre.length+1+post.length) out.suffix)
  dsimp only [legacy] at he
  have hwords := replace_words state.base.base.rank (pre.length+1)
    (pre.length+1+post.length) out.suffix
  rw [Nat.add_sub_cancel_left] at hwords
  have hOldLen := OrderCore.suffix_size E r V kept post hr hclosed hold
  have hNewLen := OrderCore.suffix_size (Dynamic.update ins E pivot y) r V kept out.suffix hr hc hnew
  dsimp only
  refine ⟨replace_runs V.length _ _ _ _ ?_ hfitnew,he.trans hsame.symm,hwords,?_⟩
  · simpa only [Nat.add_sub_cancel_left] using hfitold
  · change (PaperRankOps.replace state.base.base.rank (pre.length+1)
      (pre.length+1+post.length) out.suffix).words ≤ _
    rw [hwords]
    change post.length ≤ (remaining V kept).length at hOldLen
    change out.suffix.length ≤ (remaining V kept).length at hNewLen
    change 12*post.length+16*out.suffix.length+24 ≤ 28*(remaining V kept).length+24
    omega

end DynamicLexBFS.PaperRankGraph
