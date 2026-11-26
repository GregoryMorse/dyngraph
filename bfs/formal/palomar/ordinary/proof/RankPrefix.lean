module
public import PrefixLevels

@[expose] public section

/-! The maintained update preserves the prefix's actual BFS parents and
distances. This connects the mathematical prefix result to its computed
new order; auxiliary level/child stores remain a separate next layer. -/
namespace DynamicLexBFS.RankPrefix
open Completion IndexedCost ActualDistances RankCore
variable {α : Type} [DecidableEq α]

theorem update_retains_prefix (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (succ pred : α → List α) (hm : Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) (oldLevel : α → Nat)
    (hlevel : ShortestOn E r (pre ++ pivot :: post) oldLevel) :
    let kept := pre ++ [pivot]
    let Enew := Dynamic.update ins E pivot y
    let out := RankUpdate.update state hs ins pivot y r succ pred
    ∃ newLevel : α → Nat, ShortestOn Enew r (kept ++ out.suffix) newLevel ∧
      (∀ v ∈ kept, ParentState.first E r (kept ++ post) v =
        ParentState.first Enew r (kept ++ out.suffix) v) ∧
      ∀ v ∈ kept, oldLevel v = newLevel v := by
  let kept := pre ++ [pivot]
  let Enew := Dynamic.update ins E pivot y
  let out := RankUpdate.update state hs ins pivot y r succ pred
  have hc := RankUpdate.update_correct_cost ins E r pivot y V pre post state hs succ pred hm
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ out.suffix) := hc.1.core.rooted
  have hold : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.rooted
  have hlevels : ShortestOn E r (kept ++ post) oldLevel := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hlevel
  obtain ⟨newLevel,_,hshort,_,_⟩ := rooted_distances Enew r V (kept ++ out.suffix) hr hn hnew
  exact ⟨newLevel,hshort,
    PrefixLevels.update_prefix_parents ins E r pivot y V kept post out.suffix hkeep hold hnew,
    PrefixLevels.update_prefix_levels ins E r pivot y V kept post out.suffix hkeep hr hn hold hnew
      oldLevel newLevel hlevels hshort⟩

end DynamicLexBFS.RankPrefix
