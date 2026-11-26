module
public import LevelReturnKeyWitnessCone

@[expose] public section

/-! Exact source/content counts demonstrating that full return in-degree
cannot be propagated as q_i plus the content-entry return-shot bit. -/
namespace ReducibleFlow.Formal

theorem level_return_key_witness_source_return_in_degree :
    levelActualReturnInDegree levelReturnKeyWitnessListing levelReturnKeyWitnessRelation (some (some true)) = 1 := by
  simp [levelActualReturnInDegree, graphInDegree, selectionSize, levelReturnKeyWitnessListing,
    levelReturnKeyWitnessRelation, hubRelation, levelReturnKeyWitnessArc]

theorem level_return_key_witness_source_root_degree :
    bipartiteOutDegree levelReturnKeyWitnessListing levelReturnKeyWitnessRelation none = 1 := by
  have edges : levelReturnKeyWitnessRelation none = (fun v => v = some false) := by
    funext v
    cases v with
    | none => simp [levelReturnKeyWitnessRelation, hubRelation]
    | some b => cases b <;> simp [levelReturnKeyWitnessRelation, hubRelation]
  rw [bipartiteOutDegree, edges]
  simp [selectionSize, levelReturnKeyWitnessListing]

theorem level_return_key_witness_source_root_return_shot :
    levelActualReturnShot levelReturnKeyWitnessRelation (some (some true)) none = false := by
  simp [levelActualReturnShot, levelReturnKeyWitnessRelation, hubRelation, levelReturnKeyWitnessArc]

theorem level_return_key_witness_content_return_in_degree :
    levelActualReturnInDegree levelReturnKeyWitnessContentListing levelReturnKeyWitnessContentRelation
      (some (levelReturnKeyWitnessContentVertex true)) = 1 := by
  simp [levelActualReturnInDegree, graphInDegree, selectionSize, levelReturnKeyWitnessContentListing,
    level_return_key_witness_content_edges]

theorem level_return_key_witness_content_root_degree :
    bipartiteOutDegree levelReturnKeyWitnessContentListing levelReturnKeyWitnessContentRelation
      (levelReturnKeyWitnessContentVertex false) = 1 := by
  simp [bipartiteOutDegree, selectionSize, levelReturnKeyWitnessContentListing,
    level_return_key_witness_content_edges]

theorem level_return_key_witness_content_root_return_shot :
    levelActualReturnShot levelReturnKeyWitnessContentRelation (some (levelReturnKeyWitnessContentVertex true))
      (levelReturnKeyWitnessContentVertex false) = true := by
  simp [levelActualReturnShot, level_return_key_witness_content_edges]

theorem level_return_key_witness_full_q_plus_entry_mismatch :
    levelActualReturnInDegree levelReturnKeyWitnessListing levelReturnKeyWitnessRelation (some (some true)) ≠
    levelActualReturnInDegree levelReturnKeyWitnessContentListing levelReturnKeyWitnessContentRelation
      (some (levelReturnKeyWitnessContentVertex true)) +
    bitValue (levelActualReturnShot levelReturnKeyWitnessContentRelation (some (levelReturnKeyWitnessContentVertex true))
      (levelReturnKeyWitnessContentVertex false)) := by
  rw [level_return_key_witness_source_return_in_degree, level_return_key_witness_content_return_in_degree,
    level_return_key_witness_content_root_return_shot]
  decide

end ReducibleFlow.Formal

