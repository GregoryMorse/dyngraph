module
public import LayerPlainProductionRootEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The raw initial six-field cache is computed directly from the
number of physical frees and the optional-return flag. -/
def layerPlainProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

theorem layer_plain_raw_root_cache_valid (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheValid focus (layerPlainProductionRootCache C physical returnPresent) := by
  constructor
  · intro c impossible; cases impossible
  · intro a c _ impossible
    rcases impossible with impossible | impossible <;> cases impossible
  · cases returnPresent <;> simp [layerPlainProductionRootCache]
  · apply Or.inl
    constructor
    · intro c; exact ⟨rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, ?_⟩
      cases returnPresent <;> simp [layerPlainProductionRootCache]

def layerPlainProductionRootLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionRecursiveLookup cones focus (layerPlainProductionRootCache C physical returnPresent)
    (layer_plain_raw_root_cache_valid focus physical returnPresent) key

open Classical

/- Return status is transported by its proved literal-status theorem.
Do not expand all symbolic population fibers during equality checking. -/
attribute [local irreducible] layerPlainReturnStatus

theorem layer_plain_return_indicator_count (frees : FiniteListing F) (ret : Option F) :
    selectionSize frees.elements (fun f => ret = some f) = bitValue ret.isSome := by
  rw [selection_size_unique_bit_indicator frees (fun f => ret = some f)
    (fun a b first second => Option.some.inj (first.symm.trans second))]
  cases ret with
  | none => simp [bitValue]
  | some r => simp [bitValue]

theorem layer_plain_physical_free_count (frees : FiniteListing F) (ret : Option F) :
    selectionSize frees.elements (fun f => ret ≠ some f) =
      frees.elements.length - bitValue ret.isSome := by
  have split := selection_size_test_partition frees.elements (fun _ => True) (fun f => ret = some f)
  have all : selectionSize frees.elements (fun _ => True) = frees.elements.length := by
    simp [selectionSize]
  simp only [and_true] at split
  rw [all, layer_plain_return_indicator_count] at split
  change frees.elements.length = selectionSize frees.elements (fun f => ret ≠ some f) +
    bitValue ret.isSome at split
  omega

theorem layer_plain_root_state_physical_count (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret)).unplacedPhysical =
      frees.elements.length - bitValue ret.isSome := by
  have budget := layer_plain_production_unplaced_selection_count frees (layerEmptyPrefixPlan forest ret)
    (layerZeroTrackedValues F) (fun _ _ => ⟨rfl, rfl⟩)
  have allowed : LayerFreshAllowed (layerEmptyPrefixPlan forest ret) = (fun f => ret ≠ some f) := by
    funext f
    apply propext
    exact ⟨fun hit => hit.2, fun hit => ⟨rfl, hit⟩⟩
  rw [allowed, layer_plain_physical_free_count] at budget
  exact budget

theorem layer_plain_cache_data_ext (first second : LayerPlainProductionCacheData C)
    (previous : first.previousCones = second.previousCones)
    (older : first.olderCones = second.olderCones)
    (prevPhysical : first.previousPhysical = second.previousPhysical)
    (oldPhysical : first.olderPhysical = second.olderPhysical)
    (unplaced : first.unplacedPhysical = second.unplacedPhysical)
    (returns : first.returnStatus = second.returnStatus) : first = second := by
  cases first
  cases second
  simp_all

theorem layer_plain_root_state_raw_cache (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret) =
      layerPlainProductionRootCache C (frees.elements.length - bitValue ret.isSome) ret.isSome := by
  have first : LayerPlainProductionCacheFirst
      (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret)) :=
    (layer_plain_actual_cache_first _ (layer_plain_root_state_guard frees forest ret)).mpr
      ((layer_plain_production_first_iff _ (layer_plain_root_state_guard frees forest ret)
        (layer_plain_root_state_occupied frees forest ret)).mpr rfl)
  apply layer_plain_cache_data_ext
  · funext c; exact (first.1 c).1
  · funext c; exact (first.1 c).2
  · exact first.2.1
  · funext bit
    cases bit with
    | false => exact first.2.2.1
    | true => exact first.2.2.2.1
  · exact layer_plain_root_state_physical_count frees forest ret
  · have returns := layer_plain_zero_degree_return_status frees (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) (fun _ => rfl)
    exact returns.trans (by cases ret <;> rfl)

theorem layer_plain_recursive_cache_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first second : LayerPlainProductionCacheData C)
    (firstValid : LayerPlainProductionCacheValid focus first)
    (secondValid : LayerPlainProductionCacheValid focus second)
    (same : first = second) (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus first firstValid key =
      layerPlainProductionRecursiveLookup cones focus second secondValid key := by
  cases same
  rfl

/-- The fully numerical entry point agrees with the independent fixed
focus assembly family. No reconstructed free labels or source
population enumeration are executed to build its initial cache. -/
theorem layer_plain_raw_root_fixed_focus_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    layerPlainProductionRootLookup cones forest.val (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      fixedFocusAssemblyPlainTable cones frees forest allowed ret key := by
  unfold layerPlainProductionRootLookup
  refine (layer_plain_recursive_cache_congr cones forest.val _ _
    (layer_plain_raw_root_cache_valid forest.val _ _)
    (layer_plain_root_state_cache_valid frees forest ret)
    (layer_plain_root_state_raw_cache frees forest ret).symm key).trans ?_
  exact layer_plain_fixed_focus_recursive_table cones frees forest allowed ret portals key

theorem layer_plain_raw_root_future_evaluation [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (ret : Option F) (key : Nat × Nat × Bool) :
    layerPlainProductionRootLookup cones forest.val (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      layerFuturePlainEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key := by
  unfold layerPlainProductionRootLookup
  refine (layer_plain_recursive_cache_congr cones forest.val _ _
    (layer_plain_raw_root_cache_valid forest.val _ _)
    (layer_plain_root_state_cache_valid frees forest ret)
    (layer_plain_root_state_raw_cache frees forest ret).symm key).trans ?_
  exact (layer_plain_root_recursive_evaluation cones frees forest ret key).symm

/-- All-focus plain evaluation with the same raw initial-cache entry
point. Forest enumeration and portal/exit filters are reference-level
outer operations; their optimized orbit program bridge is separate. -/
theorem layer_plain_raw_root_all_focus_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) :
    ((forestListing cones).elements.map (fun forest =>
      if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
        if (fun c => forest.val c = none) = up then
          layerPlainProductionRootLookup cones forest.val
            (frees.elements.length - bitValue ret.isSome) ret.isSome key
        else 0
      else 0)).sum =
        levelAssemblyExitMaskedTable cones frees allowed ret up (levelPlainDataWeight cones frees ret key) := by
  refine Eq.trans ?_ (level_future_plain_root_table_exact cones frees allowed ret up key)
  unfold levelFuturePlainRootTable
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · rw [if_pos portals, if_pos portals]
    by_cases exits : (fun c => forest.val c = none) = up
    · rw [if_pos exits, if_pos exits]
      exact layer_plain_raw_root_future_evaluation cones frees forest ret key
    · rw [if_neg exits, if_neg exits]
  · rw [if_neg portals, if_neg portals]

end ReducibleFlow.Formal

