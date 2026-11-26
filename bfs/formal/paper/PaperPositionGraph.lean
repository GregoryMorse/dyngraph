module
public import PaperPositionOps
public import PaperRankGraph

@[expose] public section

/-! S01.model / S03.maintenance, for LEX:extra:cache and LEX:thm:complexity.
The scalar and dictionary-request bounds concern the actual deferred position
writes and emitted-deletion clears in the composed stored graph procedure.
No expected dictionary cost is assumed or concluded by these theorems. -/
namespace DynamicLexBFS.PaperPositionGraph
open Completion PaperPositionOps
variable {α : Type} [DecidableEq α]

theorem update_position_same (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α) :
    let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
    out.state.base.base.core.globalOrder.position =
      (CleanupPositionJoin.finish state.base.base.core.globalOrder.position
        ((state.base.base.core.globalOrder.position pivot).getD 0) out.suffix out.deleted).1 := rfl

theorem update_position_realized (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hc : Closed (Dynamic.update ins E pivot y) V) :
    let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
    let staged := finish state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted
    let s := (remaining V (pre ++ [pivot])).length
    FinishRuns V.length state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted staged ∧
      staged.cells = out.state.base.base.core.globalOrder.position ∧
      staged.words = 16*out.suffix.length+12*out.deleted.length+24 ∧
      staged.sets = out.suffix.length ∧ staged.erases = out.deleted.length ∧
      staged.words ≤ 28*s+24 ∧ staged.sets+staged.erases ≤ 2*s ∧
      Within V.length (write state.base.base.core.globalOrder.position (pre.length+1+1) out.suffix).cells ∧
      Within V.length staged.cells := by
  let kept := pre ++ [pivot]
  let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
  have hcorrect := PaperLexCore.update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hc
  have hnew := hcorrect.1.core.core.core.core.rooted
  have hold : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.core.core.rooted
  have hclosed := PaperRankGraph.old_closed ins E pivot y V hy hc
  have hlo := PaperRankGraph.rooted_length E r V _ hr hclosed hold
  have hln := PaperRankGraph.rooted_length (Dynamic.update ins E pivot y) r V _ hr hc hnew
  have hfit : PaperRankOps.Fits V.length (pre.length+1+1) out.suffix.length := by
    simp only [PaperRankOps.Fits,List.length_append,List.length_singleton] at hln ⊢
    change pre.length+1+out.suffix.length ≤ V.length at hln
    omega
  have hwithin : Within V.length state.base.base.core.globalOrder.position := by
    apply positions_within V.length _ (kept ++ post) _ hlo
    simpa only [kept,List.append_assoc,List.singleton_append,CircularCore.project]
      using hm.core.core.core.core.globalOrder.2.1
  have ht := GlobalOrder.pivot_position state.base.base.core.globalOrder pre post pivot
    hm.core.core.core.core.globalOrder
  have hsame := update_position_same ins E r pivot y V pre post state hm succ pred
  dsimp only at hsame
  rw [ht,Option.getD_some] at hsame
  have he := congrArg Prod.fst (finish_refines state.base.base.core.globalOrder.position
    (pre.length+1) out.suffix out.deleted)
  dsimp only [legacy] at he
  have hmets := finish_metrics state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted
  have hOldLen := OrderCore.suffix_size E r V kept post hr hclosed hold
  have hNewLen := OrderCore.suffix_size (Dynamic.update ins E pivot y) r V kept out.suffix hr hc hnew
  have hDeadLen : out.deleted.length ≤ post.length := by
    have hemit := hcorrect.2.2.1
    change out.deleted = post.reverse.filter (fun v => !out.state.base.base.core.machine.visited v) at hemit
    rw [hemit]
    simpa only [List.length_reverse] using
      List.length_filter_le (fun v => !out.state.base.base.core.machine.visited v) post.reverse
  have hw := finish_within V.length state.base.base.core.globalOrder.position (pre.length+1)
    out.suffix out.deleted hwithin hfit
  dsimp only
  refine ⟨finish_runs V.length _ _ _ _ hfit,he.trans hsame.symm,
    hmets.1,hmets.2.1,hmets.2.2,?_,?_,hw.1,hw.2⟩
  · change (finish state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted).words ≤ _
    rw [hmets.1]
    change post.length ≤ (remaining V kept).length at hOldLen
    change out.suffix.length ≤ (remaining V kept).length at hNewLen
    change 16*out.suffix.length+12*out.deleted.length+24 ≤ 28*(remaining V kept).length+24
    omega
  · change (finish state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted).sets+
      (finish state.base.base.core.globalOrder.position (pre.length+1) out.suffix out.deleted).erases ≤ _
    rw [hmets.2.1,hmets.2.2]
    change post.length ≤ (remaining V kept).length at hOldLen
    change out.suffix.length ≤ (remaining V kept).length at hNewLen
    change out.suffix.length+out.deleted.length ≤ 2*(remaining V kept).length
    omega

end DynamicLexBFS.PaperPositionGraph
