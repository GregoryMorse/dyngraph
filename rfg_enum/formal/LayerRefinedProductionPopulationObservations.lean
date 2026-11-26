module
public import LayerRefinedProductionLiteralCellGrouping
public import FiberPopulationPushforward

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {V : Type u} {I : Type w} {O : Type q}

open Classical

def layerRefinedProductionClassHistogram (classes : LayerRefinedProductionClasses)
    (output : Nat × Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = output then entry.snd else 0)).sum

theorem layer_refined_production_histogram_append
    (first second : LayerRefinedProductionClasses) :
    layerRefinedProductionClassHistogram (first ++ second) =
      (fun output => layerRefinedProductionClassHistogram first output +
        layerRefinedProductionClassHistogram second output) := by
  funext output
  simp only [layerRefinedProductionClassHistogram, List.map_append, List.sum_append]

/-- Population pushforward counts every source once, even when several
old classes or distinct cells land on the same output degree/shot tag. -/
theorem color_population_observation_histogram (vertices : FiniteListing V)
    (classes : FiniteListing I) (tags : V → I) (observation : I → O) (output : O) :
    selectionSize vertices.elements (fun vertex => observation (tags vertex) = output) =
      (classes.elements.map (fun i =>
        if observation i = output then (colorPopulationVector vertices tags i).val else 0)).sum := by
  have indicator := sum_map_indicator_filter vertices.elements
    (fun vertex => observation (tags vertex)) output 1
  rw [Nat.mul_one] at indicator
  have size := selection_size_computable_filter vertices.elements
    (fun vertex => observation (tags vertex) = output)
  refine size.trans (indicator.symm.trans ?_)
  rw [color_population_weighted_sum vertices classes tags
    (fun i => if observation i = output then 1 else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases same : observation i = output
  · simp only [if_pos same, Nat.mul_one]
  · simp only [if_neg same, Nat.mul_zero]

def layerRefinedProductionDegreeVectorClasses (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool)
    (counts : NumericPopulationVector total
      (LayerRefinedProductionDegreeCell targets oldShot eligible)) : LayerRefinedProductionClasses :=
  (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map (fun cell =>
    (layerRefinedProductionDegreeCellClass oldDegree oldShot cell, (counts cell).val))

def layerRefinedProductionDegreeVectorShots (total targets : Nat) (oldShot eligible : Bool)
    (counts : NumericPopulationVector total
      (LayerRefinedProductionDegreeCell targets oldShot eligible)) : Nat :=
  ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map (fun cell =>
    bitValue cell.val.snd * (counts cell).val)).sum

def layerRefinedProductionDegreeVectorKey (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool)
    (counts : NumericPopulationVector total
      (LayerRefinedProductionDegreeCell targets oldShot eligible)) : LayerRefinedProductionClassKey :=
  (layerRefinedProductionDegreeVectorClasses oldDegree total targets oldShot eligible counts,
    layerRefinedProductionDegreeVectorShots total targets oldShot eligible counts)

theorem layer_refined_production_degree_vector_row_key (oldDegree : Nat)
    (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    layerRefinedProductionDegreeVectorKey oldDegree total targets oldShot eligible row.val =
      (layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row,
        layerRefinedProductionDegreeRowShots total targets oldShot eligible row) := rfl

theorem layer_refined_production_degree_vector_histogram (sources : FiniteListing V)
    (oldDegree targets : Nat) (oldShot eligible : Bool)
    (cells : V → LayerRefinedProductionDegreeCell targets oldShot eligible) :
    layerRefinedProductionClassHistogram
      (layerRefinedProductionDegreeVectorClasses oldDegree sources.elements.length targets oldShot eligible
        (colorPopulationVector sources cells)) =
      (fun output => selectionSize sources.elements
        (fun source => layerRefinedProductionDegreeCellClass oldDegree oldShot (cells source) = output)) := by
  funext output
  have counted := color_population_observation_histogram sources
    (layerRefinedProductionDegreeCellListing targets oldShot eligible) cells
    (layerRefinedProductionDegreeCellClass oldDegree oldShot) output
  simp only [layerRefinedProductionClassHistogram, layerRefinedProductionDegreeVectorClasses,
    List.map_map, Function.comp_def]
  refine Eq.trans ?_ counted.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro cell _
  by_cases same : layerRefinedProductionDegreeCellClass oldDegree oldShot cell = output <;>
    simp only [same, if_true, if_false]

theorem layer_refined_production_degree_vector_shots (sources : FiniteListing V)
    (targets : Nat) (oldShot eligible : Bool)
    (cells : V → LayerRefinedProductionDegreeCell targets oldShot eligible) :
    layerRefinedProductionDegreeVectorShots sources.elements.length targets oldShot eligible
      (colorPopulationVector sources cells) =
      (sources.elements.map (fun source => bitValue (cells source).val.snd)).sum := by
  have counted := color_population_weighted_sum sources
    (layerRefinedProductionDegreeCellListing targets oldShot eligible) cells
    (fun cell => bitValue cell.val.snd)
  refine (congrArg List.sum (List.map_congr_left
    (l := (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements)
    (fun cell _ => Nat.mul_comm (bitValue cell.val.snd) (colorPopulationVector sources cells cell).val))).trans counted.symm

/-- Complete weighted cell-assignment bridge to the executable
one-class table. No independence of the output observation is assumed. -/
theorem layer_refined_production_degree_class_assignment_sum [DecidableEq V]
    (sources : FiniteListing V) (oldDegree targets : Nat) (oldShot eligible : Bool)
    (observe : LayerRefinedProductionClassKey → Int) :
    ((generalPiListing sources (fun _ =>
      layerRefinedProductionDegreeCellListing targets oldShot eligible)).elements.map (fun cells =>
      (sources.elements.map (fun source =>
        (layerRefinedProductionDegreeCellWeight (cells source) : Int))).prod *
          observe (layerRefinedProductionDegreeVectorKey oldDegree sources.elements.length targets oldShot eligible
            (colorPopulationVector sources cells)))).sum =
      weightedTableObservation
        (layerRefinedProductionDegreeClassTable oldDegree sources.elements.length targets oldShot eligible) observe := by
  have grouped := numeric_weighted_population_assignments_grouping sources
    (layerRefinedProductionDegreeCellListing targets oldShot eligible)
    layerRefinedProductionDegreeCellWeight
    (fun counts => observe (layerRefinedProductionDegreeVectorKey oldDegree
      sources.elements.length targets oldShot eligible counts))
  refine grouped.trans ?_
  rw [layer_refined_production_degree_class_table_observation]
  rfl

end ReducibleFlow.Formal

