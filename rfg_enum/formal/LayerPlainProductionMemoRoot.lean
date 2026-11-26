module
public import LayerPlainProductionMemoEvaluate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_memo_root_equals_unmemoized [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionMemoRootTable cones focus physical returnPresent) key =
      weightedTableLookup (layerPlainProductionRootTable cones focus physical returnPresent) key :=
  (layer_plain_memo_root_lookup cones focus acyclic physical returnPresent key).trans
    (layer_plain_root_table_lookup cones focus acyclic physical returnPresent key).symm

theorem layer_plain_memo_root_fixed_focus_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionMemoRootTable cones forest.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome) key =
        fixedFocusAssemblyPlainTable cones frees forest allowed ret key :=
  (layer_plain_memo_root_lookup cones forest.val forest.property _ _ key).trans
    (layer_plain_raw_root_fixed_focus_table cones frees forest allowed ret portals key)

open Classical

/-- The actual cold-memo table entry point can replace every focus
fiber in the complete reference sum, retaining the portal and exit
filters. The optimized orbit-indexed outer loop is a further bridge. -/
theorem layer_plain_memo_root_all_focus_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) :
    ((forestListing cones).elements.map (fun forest =>
      if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
        if (fun c => forest.val c = none) = up then
          weightedTableLookup (layerPlainProductionMemoRootTable cones forest.val
            (frees.elements.length - bitValue ret.isSome) ret.isSome) key
        else 0
      else 0)).sum =
        levelAssemblyExitMaskedTable cones frees allowed ret up (levelPlainDataWeight cones frees ret key) := by
  refine Eq.trans ?_ (layer_plain_raw_root_all_focus_table cones frees allowed ret up key)
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · rw [if_pos portals, if_pos portals]
    by_cases exits : (fun c => forest.val c = none) = up
    · rw [if_pos exits, if_pos exits]
      exact layer_plain_memo_root_lookup cones forest.val forest.property _ _ key
    · rw [if_neg exits, if_neg exits]
  · rw [if_neg portals, if_neg portals]

end ReducibleFlow.Formal


