module
public import LevelForcedExitAssemblyLabels

@[expose] public section

/-! Full plain assembly keys and exact free-escape multiplicities survive
simultaneous root/free relabeling, including the literal optional return. -/
namespace ReducibleFlow.Formal

universe u v w z
variable {C : Type u} {D : Type v} {F : Type w} {G : Type z}
open Classical

theorem level_all_transport_direct_count (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) :
    selectionSize (sumListing targetCones targetFrees).elements (transportAllLevelAssemblyData cones frees data).direct =
      selectionSize (sumListing sourceCones sourceFrees).elements data.direct :=
  (selection_size_marked_relabel (sumListing sourceCones sourceFrees) (sumListing targetCones targetFrees)
    (levelAllNodeLabels cones frees) data.direct (transportAllLevelAssemblyData cones frees data).direct
    (level_all_transport_direct cones frees data)).symm

theorem level_all_transport_return_indegree (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (r : F) :
    selectionSize targetFrees.elements (fun f => (transportAllLevelAssemblyData cones frees data).freeEdges f (.inr (frees.forward r))) =
      selectionSize sourceFrees.elements (fun f => data.freeEdges f (.inr r)) :=
  (selection_size_marked_relabel sourceFrees targetFrees frees _ _
    (fun f => level_all_transport_free_edge cones frees data f (.inr r))).symm

theorem level_all_transport_plain_key (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F) :
    levelAssemblyPlainKey targetCones targetFrees (transportAllLevelAssemblyData cones frees data) (ret.map frees.forward) =
      levelAssemblyPlainKey sourceCones sourceFrees data ret := by
  unfold levelAssemblyPlainKey
  rw [level_all_transport_direct_count sourceCones targetCones sourceFrees targetFrees cones frees data]
  cases ret with
  | none => rfl
  | some r =>
      dsimp only [Option.map_some]
      rw [level_all_transport_return_indegree sourceFrees targetFrees cones frees data r]
      apply congrArg (fun bit =>
        (selectionSize (sumListing sourceCones sourceFrees).elements data.direct,
          selectionSize sourceFrees.elements (fun f => data.freeEdges f (.inr r)), bit))
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact level_all_transport_direct cones frees data (.inr r)

theorem level_all_transport_escape_multiplicity (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F) :
    2 ^ selectionSize targetFrees.elements (fun f =>
      levelNonReturnDegree targetCones targetFrees (transportAllLevelAssemblyData cones frees data) (ret.map frees.forward) f ≠ 0) =
    2 ^ selectionSize sourceFrees.elements (fun f => levelNonReturnDegree sourceCones sourceFrees data ret f ≠ 0) := by
  apply congrArg (fun population => 2 ^ population)
  exact (selection_size_marked_relabel sourceFrees targetFrees frees _ _ (fun f => by
    rw [level_all_transport_nonreturn_degree sourceCones targetCones sourceFrees targetFrees cones frees data ret f])).symm

theorem level_plain_terminal_degree_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    levelPlainTerminalWeight frees data ret =
      2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) := by
  have tests : (fun f => levelFreePlainClass data ret f = true) =
      (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) :=
    funext (fun f => propext (level_free_plain_class_positive cones frees data ret f))
  rw [levelPlainTerminalWeight, tests]

theorem level_all_transport_plain_terminal_weight (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F) :
    levelPlainTerminalWeight targetFrees (transportAllLevelAssemblyData cones frees data) (ret.map frees.forward) =
      levelPlainTerminalWeight sourceFrees data ret := by
  rw [level_plain_terminal_degree_weight targetCones targetFrees,
    level_plain_terminal_degree_weight sourceCones sourceFrees]
  exact level_all_transport_escape_multiplicity sourceCones targetCones sourceFrees targetFrees cones frees data ret

end ReducibleFlow.Formal

