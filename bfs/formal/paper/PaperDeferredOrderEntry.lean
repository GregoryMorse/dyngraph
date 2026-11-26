module
public import PaperDeferredOrderMean
public import PaperRankGraph

@[expose] public section

/-! OLD maintained-state derivation of the exact order/rank/position call
and its numeric domains. The selected suffix and head context are the
existing source update, not supplied desired outputs or loop budgets. -/
namespace DynamicLexBFS.PaperDeferredOrderEntry
open Completion IndexedCost PaperActiveSuffixEntry

theorem derive (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (hclosed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := context state hs ins r x y graph
    ∃ d reference,
      Established (Dynamic.update ins E x y) r V (pre++[x]) ctx d reference ∧
      ctx.position=(PositionStore.writeFrom state.base.core.globalOrder.position (ctx.cutoff+1) ctx.suffix).1 ∧
      PaperRankOps.Fits V.length (ctx.cutoff+1) (state.base.core.globalOrder.count-ctx.cutoff) ∧
      PaperRankOps.Fits V.length (ctx.cutoff+1) ctx.suffix.length ∧
      state.base.core.globalOrder.count-ctx.cutoff=post.length ∧
      ctx.cutoff+ctx.suffix.length≤V.length ∧
      post.length≤(remaining V (pre++[x])).length ∧
      ctx.suffix.length≤(remaining V (pre++[x])).length := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := context state hs ins r x y graph
  obtain ⟨d,reference,established⟩ := PaperActiveSuffixEntry.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha hclosed
  have position := PaperDeferredOrderMean.context_position state hs ins r x y graph
  have oldOrder : RootedOrder E r V ((pre++[x])++post) := by
    simpa only [List.append_assoc,List.singleton_append] using hm.core.core.core.rooted
  have oldLength := PaperRankGraph.rooted_length E r V _ hr
    (PaperActiveSuffixEntry.old_closed ins E x y V hy hclosed) oldOrder
  have newLength := PaperRankGraph.rooted_length (Dynamic.update ins E x y) r V _ hr hclosed established.ready.rooted
  have oldBound : (pre++[x]).length+post.length≤V.length := by
    simpa only [List.length_append] using oldLength
  have newBound : (pre++[x]).length+ctx.suffix.length≤V.length := by
    simpa only [List.length_append] using newLength
  have oldCount : state.base.core.globalOrder.count=(pre++[x]).length+post.length := by
    have count := hm.core.core.core.globalOrder.2.2
    simpa only [CircularCore.project,List.length_append,List.length_cons,List.length_singleton,List.length_nil,Nat.zero_add,Nat.add_zero,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count
  have oldSuffix := OrderCore.suffix_size E r V (pre++[x]) post hr
    (PaperActiveSuffixEntry.old_closed ins E x y V hy hclosed) oldOrder
  have newSuffix := established.ready.rooted.2.1
  have suffixLength := (List.nodup_append.mp newSuffix).2.1.length_le_of_subset established.suffix_subset
  refine ⟨d,reference,established,position,?_,?_,?_,?_,oldSuffix,suffixLength⟩
  · dsimp only [PaperRankOps.Fits]
    rw [oldCount,established.cutoff_eq]
    omega
  · dsimp only [PaperRankOps.Fits]
    rw [established.cutoff_eq]
    change 0<(pre++[x]).length+1 ∧ (pre++[x]).length+1+ctx.suffix.length≤V.length+1
    omega
  · rw [oldCount,established.cutoff_eq];omega
  · rw [established.cutoff_eq]
    exact newBound

end DynamicLexBFS.PaperDeferredOrderEntry
