module
public import LayerAssemblyTrackedKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

theorem bit_value_positive_decide (bit : Bool) : decide (bitValue bit ≠ 0) = bit := by
  cases bit <;> rfl

def layerAssemblyEscapeLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    LabelIso (LayerTrackedEscapeBits (layerAssemblyTrackedValues cones frees data ret))
      (LevelFreeEscapeBits cones frees data ret) where
  forward := fun escape => escape
  backward := fun escape => escape
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_assembly_tracked_free_key (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LayerTrackedEscapeBits (layerAssemblyTrackedValues cones frees data ret)) (f : F) :
    layerTrackedFreeKey (layerAssemblyTrackedValues cones frees data ret) escape f =
      levelFreeRefinedKey cones frees data escape.val ret f := by
  change (levelNonReturnDegree cones frees data ret f + bitValue (escape.val f),
    decide (bitValue (levelReturnShot data ret f) ≠ 0)) = _
  rw [bit_value_positive_decide]
  exact congrArg (fun degree => (degree, levelReturnShot data ret f))
    (level_free_base_degree cones frees data escape.val ret f).symm

noncomputable def levelAssemblyFullHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : (Nat × Bool) → Nat :=
  fun tag => selectionSize frees.elements
    (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag)

theorem layer_assembly_tracked_full_histogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LayerTrackedEscapeBits (layerAssemblyTrackedValues cones frees data ret)) :
    layerTrackedRefinedHistogram frees (layerAssemblyTrackedValues cones frees data ret) escape =
      levelAssemblyFullHistogram cones frees data ret
        ((layerAssemblyEscapeLabels cones frees data ret).forward escape) := by
  funext tag
  have keys : (fun f => layerTrackedFreeKey (layerAssemblyTrackedValues cones frees data ret) escape f = tag) =
      (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag) := by
    funext f
    rw [layer_assembly_tracked_free_key]
  change selectionSize frees.elements _ = selectionSize frees.elements _
  rw [keys]
  rfl

noncomputable def levelAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : Int :=
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyFullHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum

theorem layer_assembly_tracked_refined_terminal (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) :
    layerTrackedRefinedTerminalWeight frees (layerAssemblyTrackedValues cones frees data ret) histogram =
      levelAssemblyFullRefinedWeight cones frees data ret histogram := by
  apply weighted_sum_relabel_integer _ _ (layerAssemblyEscapeLabels cones frees data ret)
  intro escape
  rw [layer_assembly_tracked_full_histogram]

theorem selection_size_test_partition (labels : List V) (test part : V → Prop) :
    selectionSize labels test = selectionSize labels (fun v => ¬ part v ∧ test v) +
      selectionSize labels (fun v => part v ∧ test v) := by
  rw [bipartite_selection_degree_sum, bipartite_selection_degree_sum,
    bipartite_selection_degree_sum, ← sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  by_cases chosen : test v <;> by_cases inside : part v <;> simp [chosen, inside]

/-- The manuscript histogram contains physical frees only. -/
noncomputable def levelAssemblyPhysicalHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : (Nat × Bool) → Nat :=
  fun tag => selectionSize frees.elements
    (fun f => ret ≠ some f ∧ levelFreeRefinedKey cones frees data escape.val ret f = tag)

noncomputable def levelReturnHistogram (ret : Option F) : (Nat × Bool) → Nat :=
  fun tag => match ret with
    | none => 0
    | some _ => if tag = (1, false) then 1 else 0

theorem level_assembly_return_refined_key (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (escape : LevelFreeEscapeBits cones frees assembly.val ret) (r : F) (selected : ret = some r) :
    levelFreeRefinedKey cones frees assembly.val escape.val ret r = (1, false) := by
  cases selected
  have degree := level_return_forced_base_degree cones frees allowed (some r) assembly escape.val
    escape.property r rfl
  have absent := assembly.property.2.2.1 r rfl (.inr r)
  unfold levelFreeRefinedKey
  rw [degree]
  have shot : levelReturnShot assembly.val (some r) r = false := by
    change decide (assembly.val.freeEdges r (.inr r)) = false
    exact decide_eq_false absent
  rw [shot]

theorem level_assembly_full_physical_histogram (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (escape : LevelFreeEscapeBits cones frees assembly.val ret) :
    levelAssemblyFullHistogram cones frees assembly.val ret escape =
      (fun tag => levelAssemblyPhysicalHistogram cones frees assembly.val ret escape tag +
        levelReturnHistogram ret tag) := by
  funext tag
  cases ret with
  | none => simp [levelAssemblyFullHistogram, levelAssemblyPhysicalHistogram, levelReturnHistogram]
  | some r =>
    have split := selection_size_test_partition frees.elements
      (fun f => levelFreeRefinedKey cones frees assembly.val escape.val (some r) f = tag) (fun f => f = r)
    have remainder := selection_size_at_point frees r
      (fun f => levelFreeRefinedKey cones frees assembly.val escape.val (some r) f = tag)
    rw [level_assembly_return_refined_key cones frees allowed (some r) assembly escape r rfl,
      bit_value_decide] at remainder
    have physical : (fun f => ¬ f = r ∧
        levelFreeRefinedKey cones frees assembly.val escape.val (some r) f = tag) =
        (fun f => some r ≠ some f ∧
          levelFreeRefinedKey cones frees assembly.val escape.val (some r) f = tag) := by
      funext f
      simp only [Option.some.injEq, ne_eq]
      exact propext (and_congr (not_congr eq_comm) Iff.rfl)
    rw [physical, remainder] at split
    by_cases same : tag = (1, false) <;>
      simpa [levelAssemblyFullHistogram, levelAssemblyPhysicalHistogram, levelReturnHistogram, same, Ne.symm]
        using split

noncomputable def levelAssemblyPhysicalRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : Int :=
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyPhysicalHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum

theorem level_assembly_refined_weight_return_projection (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (histogram : (Nat × Bool) → Nat) :
    levelAssemblyFullRefinedWeight cones frees assembly.val ret
      (fun tag => histogram tag + levelReturnHistogram ret tag) =
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val ret histogram := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  have equivalent : levelAssemblyFullHistogram cones frees assembly.val ret escape =
      (fun tag => histogram tag + levelReturnHistogram ret tag) ↔
      levelAssemblyPhysicalHistogram cones frees assembly.val ret escape = histogram := by
    rw [level_assembly_full_physical_histogram]
    constructor
    · intro same
      funext tag
      have key := congrFun same tag
      exact Nat.add_right_cancel key
    · intro same
      rw [same]
  rw [propext equivalent]

end ReducibleFlow.Formal

