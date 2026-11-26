module
public import LevelMarkedRecursiveColorBudgets
public import LevelExitChainDegrees

@[expose] public section

/-! Every actual source label is exactly the entry, one independent cone
fiber label, or one residual free. This splits any source predicate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

theorem level_partial_vertex_selection_split (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (selected : V → Prop) :
    selectionSize listing.elements selected =
      (if selected h then 1 else 0) +
      ((levelPartialRootListing listing partition).elements.map (fun c =>
        selectionSize (levelPartialFiberListing listing partition c).elements (fun a => selected a.val))).sum +
      selectionSize (levelPartialFreeListing listing partition).elements (fun f => selected f.val) := by
  let cones := levelPartialRootListing listing partition
  let frees := levelPartialFreeListing listing partition
  let fibers := levelPartialFiberListing listing partition
  let contents := sigmaListing cones fibers
  let target := optionListing (sumListing contents frees)
  let labels := levelPartialGraftLabels partition
  have transported := selection_size_marked_relabel listing target labels selected
    (fun v => selected (levelPartialGraftDecode partition v)) (fun v => by
      change selected (levelPartialGraftDecode partition (levelPartialGraftEncode partition v)) ↔ selected v
      rw [level_partial_graft_decode_encode])
  rw [selection_size_option_split] at transported
  have predicate : (fun v : Sum (Sigma (LevelPartialFiber partition)) (LevelPartialFree partition) =>
      selected (levelPartialGraftDecode partition (some v))) =
    Sum.elim (fun a => selected a.snd.val) (fun f => selected f.val) := by
    funext v
    cases v <;> rfl
  rw [predicate, selection_size_marked_sum, selection_size_sigma] at transported
  exact transported.trans (Nat.add_assoc _ _ _).symm

end ReducibleFlow.Formal

