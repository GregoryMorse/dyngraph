module
public import ParentState

@[expose] public section

/-! One end-to-end functional update, starting from stored old history and
an old parent map and COMPUTING the new suffix. This consolidates the
separate execution, relabelling, history and parent proofs. The executable
reference uses scans; its runtime and Python heap refinement are not claims
of this module. The finite vertex universe is already registered. -/
namespace DynamicLexBFS.VerifiedUpdate
open History Completion Relabel
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  order : List α
  history : Tree α
  parents : α → Option α

def update (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre : List α)
    (stored : Tree α) (parents : α → Option α) : State α :=
  let Enew := Dynamic.update ins E x y
  let kept := pre ++ [x]
  let t := pre.length + 1
  let corrected := Dynamic.amend ins x y t (cut t stored)
  let suffix := finish Enew r V.length kept (t+1) corrected
  ⟨kept ++ suffix, run Enew (t+1) suffix corrected,
    ParentState.scan Enew r suffix (ParentState.seed Enew r y kept parents)⟩

/-- Functional counterparts of correctness (i), recorded-history (ii), and
parent values in (iii), plus the previously separate four-point/BFS bridge.
No output order, legal suffix, coverage or correct NEW map is hypothesized. -/
theorem update_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (parents : α → Option α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed (Dynamic.update ins E x y) V)
    (ha : E x y = !ins)
    (ho : RootedOrder E r V (pre ++ x :: oldSuffix))
    (hh : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V)))
    (hp : parents = ParentState.first E r (pre ++ x :: oldSuffix)) :
    let result := update ins E r x y V pre stored parents
    let Enew := Dynamic.update ins E x y
    RootedOrder Enew r V result.order ∧
    Equiv result.history (run Enew 1 result.order (Size.initial r V)) ∧
    result.parents = ParentState.first Enew r result.order ∧
    Reachability.ExactReach (graph Enew r result.order) result.order.length ∧
    Reachability.RootedReplay (graph Enew r result.order) result.order.length ∧
    Order.FourPoint (graph Enew r result.order) result.order.length := by
  have hx : x ∉ pre := by
    intro hmem
    have hd := List.nodup_append.mp ho.2.1
    exact hd.2.2 x hmem x (by simp) rfl
  have hvalid : Execution.Valid E r [] 1 (pre ++ [x]) (Size.initial r V) :=
    ((valid_append E r [] (pre ++ [x]) oldSuffix 1 _).mp
      (by simpa only [List.append_assoc, List.singleton_append] using ho.2.2.2)).1
  have hs := stored_history_correct ins E r x y V pre oldSuffix stored hr hn hc hx ha hvalid hh
  have ho' : RootedOrder (Dynamic.update ins E x y) r V (update ins E r x y V pre stored parents).order := by
    simpa only [update, List.append_assoc, List.singleton_append] using hs.1
  refine ⟨ho', ?_, ?_, rooted_order_characterization _ r V _ hr hn ho'⟩
  · simpa only [update, List.append_assoc, List.singleton_append] using hs.2.2
  · exact ParentState.parent_map_correct ins E r x y (pre ++ [x]) oldSuffix _ parents
      (by simpa only [List.append_assoc, List.singleton_append] using hp)

end DynamicLexBFS.VerifiedUpdate
