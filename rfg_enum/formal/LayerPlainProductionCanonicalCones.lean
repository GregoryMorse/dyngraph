module
public import LayerPlainProductionCacheValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainProductionCanonicalDepth (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  if layerPlainProductionCacheFirstCheck cones cache then 0 else cones.elements.length + 2

theorem layer_plain_cache_canonical_depth_initial (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCanonicalDepth cones cache = 0 ↔ LayerPlainProductionCacheFirst cache := by
  by_cases first : layerPlainProductionCacheFirstCheck cones cache = true
  · have initial := (layer_plain_cache_first_check_iff cones cache).mp first
    simp [layerPlainProductionCanonicalDepth, first, initial]
  · have notFirst : ¬ LayerPlainProductionCacheFirst cache :=
      fun initial => first ((layer_plain_cache_first_check_iff cones cache).mpr initial)
    simp [layerPlainProductionCanonicalDepth, first, notFirst]

def layerPlainProductionCanonicalCohort (cache : LayerPlainProductionCacheData C) (c : C) :
    LayerPlacementCohort :=
  if cache.olderCones c then .older else if cache.previousCones c then .previous else .unplaced

/-- Older ranks use the fixed focus DAG. Merely putting all older cones
at one rank would violate the required focus precedence. -/
def layerPlainProductionCanonicalConePosition [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (c : C) : Nat :=
  if cache.olderCones c then finiteDAGComputedRank cones (fun a b => focus a = some b) c + 1
  else if cache.previousCones c then layerPlainProductionCanonicalDepth cones cache else 0

theorem layer_plain_cache_initial_cone_position [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (first : LayerPlainProductionCacheFirst cache) (c : C) :
    layerPlainProductionCanonicalConePosition cones focus cache c = 0 := by
  simp [layerPlainProductionCanonicalConePosition, (first.1 c).1, (first.1 c).2]

theorem layer_plain_cache_placed_not_first (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (c : C)
    (placed : cache.previousCones c = true ∨ cache.olderCones c = true) :
    layerPlainProductionCacheFirstCheck cones cache ≠ true := by
  intro first
  have masks := ((layer_plain_cache_first_check_iff cones cache).mp first).1 c
  rcases placed with previous | older
  · have impossible : true = false := previous.symm.trans masks.1
    cases impossible
  · have impossible : true = false := older.symm.trans masks.2
    cases impossible

theorem layer_plain_cache_canonical_cone_bounded [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (c : C) :
    layerPlainProductionCanonicalConePosition cones focus cache c ≤ layerPlainProductionCanonicalDepth cones cache := by
  by_cases first : layerPlainProductionCacheFirstCheck cones cache = true
  · rw [layer_plain_cache_initial_cone_position cones focus cache
      ((layer_plain_cache_first_check_iff cones cache).mp first) c]
    exact Nat.zero_le _
  · by_cases older : cache.olderCones c = true
    · simp only [layerPlainProductionCanonicalConePosition, if_pos older]
      rw [layerPlainProductionCanonicalDepth, if_neg first]
      have bound := finite_dag_computed_rank_bound cones acyclic c
      omega
    · by_cases previous : cache.previousCones c = true
      · simp [layerPlainProductionCanonicalConePosition, older, previous]
      · simp [layerPlainProductionCanonicalConePosition, older, previous]

theorem layer_plain_cache_canonical_cone_earlier [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (a c : C) (edge : focus a = some c)
    (positive : 0 < layerPlainProductionCanonicalConePosition cones focus cache c) :
    0 < layerPlainProductionCanonicalConePosition cones focus cache a ∧
      layerPlainProductionCanonicalConePosition cones focus cache a <
        layerPlainProductionCanonicalConePosition cones focus cache c := by
  by_cases older : cache.olderCones c = true
  · have source := valid.focusOlder a c edge (Or.inr older)
    have rank := finite_dag_computed_rank_edge cones acyclic edge
    simp only [layerPlainProductionCanonicalConePosition, if_pos older, if_pos source]
    omega
  · have previous : cache.previousCones c = true := by
      by_cases previous : cache.previousCones c = true
      · exact previous
      · simp [layerPlainProductionCanonicalConePosition, older, previous] at positive
    have source := valid.focusOlder a c edge (Or.inl previous)
    have nonfirst := layer_plain_cache_placed_not_first cones cache c (Or.inl previous)
    have bound := finite_dag_computed_rank_bound cones acyclic a
    simp only [layerPlainProductionCanonicalConePosition, if_pos source, if_neg older, if_pos previous]
    rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
    omega

/-- The explicit ranks recover exactly the cache's cone cohorts. -/
theorem layer_plain_cache_canonical_cone_cohort [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (c : C) :
    (if layerPlainProductionCanonicalConePosition cones focus cache c = 0 then LayerPlacementCohort.unplaced
      else if layerPlainProductionCanonicalConePosition cones focus cache c = layerPlainProductionCanonicalDepth cones cache
        then LayerPlacementCohort.previous else LayerPlacementCohort.older) =
      layerPlainProductionCanonicalCohort cache c := by
  by_cases older : cache.olderCones c = true
  · have nonfirst := layer_plain_cache_placed_not_first cones cache c (Or.inr older)
    have bound := finite_dag_computed_rank_bound cones acyclic c
    have notDepth : finiteDAGComputedRank cones (fun a b => focus a = some b) c + 1 ≠
        layerPlainProductionCanonicalDepth cones cache := by
      rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
      omega
    simp [layerPlainProductionCanonicalConePosition, layerPlainProductionCanonicalCohort, older, notDepth]
  · by_cases previous : cache.previousCones c = true
    · have nonfirst := layer_plain_cache_placed_not_first cones cache c (Or.inl previous)
      have nonzero : layerPlainProductionCanonicalDepth cones cache ≠ 0 := by
        rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
        omega
      simp [layerPlainProductionCanonicalConePosition, layerPlainProductionCanonicalCohort, older, previous, nonzero]
    · simp [layerPlainProductionCanonicalConePosition, layerPlainProductionCanonicalCohort, older, previous]

theorem layer_plain_cache_canonical_previous (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (c : C) :
    layerPlainProductionCanonicalCohort cache c = .previous ↔ cache.previousCones c = true := by
  by_cases older : cache.olderCones c = true
  · have noPrevious : cache.previousCones c = false := by
      cases previous : cache.previousCones c with
      | false => rfl
      | true =>
        have impossible : true = false := older.symm.trans (valid.disjoint c previous)
        cases impossible
    simp [layerPlainProductionCanonicalCohort, older, noPrevious]
  · cases previous : cache.previousCones c <;> simp [layerPlainProductionCanonicalCohort, older, previous]

theorem layer_plain_cache_canonical_older (cache : LayerPlainProductionCacheData C) (c : C) :
    layerPlainProductionCanonicalCohort cache c = .older ↔ cache.olderCones c = true := by
  cases older : cache.olderCones c <;> cases previous : cache.previousCones c <;>
    simp [layerPlainProductionCanonicalCohort, older, previous]

end ReducibleFlow.Formal

