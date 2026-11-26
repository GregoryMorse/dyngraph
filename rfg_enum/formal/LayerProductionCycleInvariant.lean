module
public import LayerPlainProductionRecursiveTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_cache_reach_placed (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    {first last : C} (path : Reach (fun a b => focus a = some b) first last)
    (placed : cache.previousCones last = true ∨ cache.olderCones last = true) :
    cache.previousCones first = true ∨ cache.olderCones first = true := by
  induction path with
  | refl => exact placed
  | @tail before after path edge ih =>
    exact ih (Or.inr (valid.focusOlder before after edge placed))

/-- A cycle cannot first appear in the newest layer. Its predecessor
condition would already force the same cycle node into an older layer. -/
theorem layer_plain_cache_cycle_previous_false (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false) :
    cache.previousCones first = false := by
  cases previous : cache.previousCones first with
  | false => rfl
  | true =>
    have placed := layer_plain_cache_reach_placed focus cache valid back (Or.inl previous)
    have impossible : false = true := older.symm.trans (valid.focusOlder first next edge placed)
    cases impossible

theorem layer_plain_cache_cycle_next_older_false (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool) :
    (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn).olderCones first = false := by
  change (cache.previousCones first || cache.olderCones first) = false
  rw [layer_plain_cache_cycle_previous_false focus cache valid first next edge back older, older]
  rfl

theorem layer_plain_cache_cycle_nonterminal (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false) :
    ¬ LayerPlainProductionCacheTerminal cache := by
  intro terminal
  rcases terminal.1 first with previous | before
  · have impossible : false = true :=
      (layer_plain_cache_cycle_previous_false focus cache valid first next edge back older).symm.trans previous
    cases impossible
  · have impossible : false = true := older.symm.trans before
    cases impossible

end ReducibleFlow.Formal

