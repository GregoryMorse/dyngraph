module
public import CompleteFutureAssemblyBijection
public import LayerFuturePopulationState
public import BipartiteColumnPolynomialCoefficients
public import ContainedSubsets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

theorem selection_size_at_point (vertices : FiniteListing V) (point : V) (test : V → Prop) :
    selectionSize vertices.elements (fun v => v = point ∧ test v) = bitValue (decide (test point)) := by
  by_cases hit : test point
  · have upper := layer_unique_selection_bound vertices (fun v => v = point ∧ test v)
      (fun a b first second => first.1.trans second.1.symm)
    have positive := (selection_size_positive_iff_exists vertices
      (fun v => v = point ∧ test v)).mpr ⟨point, rfl, hit⟩
    rw [bit_value_decide, if_pos hit]
    omega
  · rw [bit_value_decide, if_neg hit]
    apply (selection_size_zero_iff_absent vertices _).mpr
    intro v chosen
    exact hit (chosen.1 ▸ chosen.2)

def layerCompletePlacedLabels (plan : LayerPrefixPlan C F)
    (placed : ∀ node, 0 < plan.position node) : LabelIso (LayerPlacedNode plan) (Sum C F) where
  forward := Subtype.val
  backward node := ⟨node, placed node⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_complete_placed_selection (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (placed : ∀ node, 0 < plan.position node)
    (test : LayerPlacedNode plan → Prop) :
    selectionSize (layerPlacedNodeListing cones frees plan).elements test =
      selectionSize (sumListing cones frees).elements (fun node => test ⟨node, placed node⟩) :=
  selection_size_marked_relabel _ _ (layerCompletePlacedLabels plan placed) _ _ (fun _ => Iff.rfl)

/-- Counts read directly from the independent assembly graph. -/
noncomputable def layerAssemblyTrackedValues (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LayerTrackedValues F where
  direct := selectionSize (sumListing cones frees).elements data.direct
  returnDirect := match ret with
    | none => 0
    | some r => bitValue (decide (data.direct (.inr r)))
  degree := levelNonReturnDegree cones frees data ret
  returnShots f := bitValue (levelReturnShot data ret f)

theorem level_nonreturn_degree_full_selection (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelNonReturnDegree cones frees data ret f =
      selectionSize (sumListing cones frees).elements
        (fun node => LevelPhysicalNode ret node ∧ data.freeEdges f node) := by
  have count := contained_selection_size (sumListing cones frees)
    (S := LevelPhysicalNode ret) (P := fun node => LevelPhysicalNode ret node ∧ data.freeEdges f node)
    (fun _ selected => selected.1)
  have restricted : subsetRestriction (LevelPhysicalNode ret)
      (fun node => LevelPhysicalNode ret node ∧ data.freeEdges f node) =
      (fun node : {v : Sum C F // LevelPhysicalNode ret v} => data.freeEdges f node.val) := by
    funext node
    exact propext ⟨fun chosen => chosen.2, fun chosen => ⟨node.property, chosen⟩⟩
  rw [restricted] at count
  exact count

theorem layer_complete_history_assembly_tracked_values (cones : FiniteListing C) (frees : FiniteListing F)
    (completed : LayerCompletedHistory C F) :
    layerPrefixTrackedValues cones frees completed.plan completed.history =
      layerAssemblyTrackedValues cones frees (layerCompletedHistoryData completed) completed.plan.ret := by
  apply layer_tracked_values_ext
  · exact layer_complete_placed_selection cones frees completed.plan completed.placed _
  · change (match completed.plan.ret with
      | none => 0
      | some r => selectionSize (layerPlacedNodeListing cones frees completed.plan).elements
          (fun node => node.val = Sum.inr r ∧ (completed.history.val node).val.direct = true)) = _
    cases ret : completed.plan.ret with
    | none => rfl
    | some r =>
      change selectionSize (layerPlacedNodeListing cones frees completed.plan).elements _ = _
      rw [layer_complete_placed_selection cones frees completed.plan completed.placed]
      exact selection_size_at_point (sumListing cones frees) (.inr r)
        (layerCompletedHistoryData completed).direct
  · funext f
    change selectionSize (layerPlacedNodeListing cones frees completed.plan).elements
      (fun node => LevelPhysicalNode completed.plan.ret node.val ∧
        (completed.history.val node).val.freeSources f) = _
    rw [layer_complete_placed_selection cones frees completed.plan completed.placed]
    exact (level_nonreturn_degree_full_selection cones frees (layerCompletedHistoryData completed)
      completed.plan.ret f).symm
  · funext f
    change (match completed.plan.ret with
      | none => 0
      | some r => layerPrefixReturnShotCount cones frees completed.plan completed.history f r) = _
    cases ret : completed.plan.ret with
    | none => rfl
    | some r =>
      change selectionSize (layerPlacedNodeListing cones frees completed.plan).elements _ = _
      rw [layer_complete_placed_selection cones frees completed.plan completed.placed]
      exact selection_size_at_point (sumListing cones frees) (.inr r)
        ((layerCompletedHistoryData completed).freeEdges f)

theorem layer_future_accumulated_assembly_values (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (path : LayerFuturePath plan layers) :
    layerFutureAccumulate cones frees layers plan (layerPrefixTrackedValues cones frees plan history) path =
      layerAssemblyTrackedValues cones frees
        (layerCompletedHistoryData (layerFutureCompleteHistory layers plan history path))
        (layerFutureCompleteHistory layers plan history path).plan.ret := by
  rw [← layer_future_history_keys_actual]
  exact layer_complete_history_assembly_tracked_values cones frees _

noncomputable def levelAssemblyPlainKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat × Nat × Bool :=
  (selectionSize (sumListing cones frees).elements data.direct,
    match ret with
      | none => 0
      | some r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r)),
    match ret with
      | none => false
      | some r => decide (data.direct (.inr r)))

theorem layer_assembly_tracked_plain_key (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    layerTrackedPlainKey frees (layerAssemblyTrackedValues cones frees data ret) =
      levelAssemblyPlainKey cones frees data ret := by
  cases ret with
  | none =>
    simp only [layerTrackedPlainKey, layerTrackedReturnIndegree, layerAssemblyTrackedValues,
      levelAssemblyPlainKey, levelReturnShot, bitValue]
    rw [sum_map_zero_weights]
    simp
  | some r =>
    have bits : (fun f => bitValue (decide (data.freeEdges f (.inr r)))) =
        (fun f => if data.freeEdges f (.inr r) then 1 else 0) :=
      funext (fun f => bit_value_decide _)
    simp only [layerTrackedPlainKey, layerTrackedReturnIndegree, layerAssemblyTrackedValues,
      levelReturnShot, levelAssemblyPlainKey]
    rw [bits, ← bipartite_selection_degree_sum]
    congr 2
    by_cases hit : data.direct (.inr r) <;> simp [hit, bitValue]

theorem layer_assembly_tracked_plain_terminal (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    layerTrackedPlainTerminalWeight frees (layerAssemblyTrackedValues cones frees data ret) =
      levelPlainTerminalWeight frees data ret := by
  have flags : (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) =
      (fun f => levelFreePlainClass data ret f = true) :=
    funext (fun f => propext (level_free_plain_class_positive cones frees data ret f).symm)
  change 2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) = _
  rw [flags]
  rfl

end ReducibleFlow.Formal

