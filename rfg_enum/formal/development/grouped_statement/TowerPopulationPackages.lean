module
public import TowerPopulationModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
open scoped BigOperators
universe u

theorem tower_depth_from_native {C : Type u} (code : MarkedTowerPhysicalTreeCode C) (fuel : Nat)
    (native : MarkedTowerPhysicalTreeDepthAtMost code fuel) : TowerDepth code fuel := by
  induction code generalizing fuel with
  | node frame sources children ih =>
    rw [MarkedTowerPhysicalTreeDepthAtMost] at native
    cases fuel with
    | zero => exact False.elim ((Nat.lt_irrefl 0) native.1)
    | succ fuel =>
      exact .node frame sources children (fun q fat => ih q fat fuel (by simpa only [Nat.add_sub_cancel] using native.2 q fat))

theorem tower_decode_bijection {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Function.Bijective (markedTowerFiniteIndependentNativeToOriginal (2*vertices.elements.length+1) vertices header marks) := by
  constructor
  · intro first second same
    have recover := congrArg (markedTowerFiniteOriginalToIndependentNative vertices header marks) same
    simpa only [marked_tower_finite_independent_native_ENTIRE_original_code_inverse] using recover
  · intro graph
    exact marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph

theorem tower_population_package : TowerPopulationSpecification.{u} := by
  constructor
  · intro C vertices code header marks body faithful pins
    rw [marked_tower_physical_ENTIRE_joint_core_iff_local_conditions vertices code header marks body faithful pins]
    constructor
    · rintro ⟨levels,cells⟩
      exact ⟨(marked_tower_physical_ENTIRE_local_grammar_iff_actual_native_levels
        vertices code header marks body faithful pins cells).mp levels,cells⟩
    · rintro ⟨native,cells⟩
      exact ⟨marked_tower_physical_ENTIRE_native_levels_imply_local_validity code marks none native,cells⟩
  · intro C vertices header marks
    exact ⟨markedTowerFiniteIndependentNativeToOriginal _ vertices header marks,
      fun _ => rfl,tower_decode_bijection vertices header marks⟩
  · intro C vertices code header marks body faithful pins levels cells
    obtain ⟨depth,tree,graph,_⟩ := marked_tower_manuscript_ENTIRE_arbitrary_tree_canonical_chart
      vertices code header marks body faithful pins levels cells
    exact ⟨tower_depth_from_native code _ depth,tree,graph⟩
  · intro C vertices header marks weight
    letI := tower_trees_finite vertices header marks
    letI := tower_graphs_finite vertices header marks
    letI := Fintype.ofFinite (TowerTrees vertices header marks)
    letI := Fintype.ofFinite (TowerGraphs C header marks)
    let decoder := markedTowerFiniteIndependentNativeToOriginal (2*vertices.elements.length+1) vertices header marks
    let iso : TowerTrees vertices header marks ≃ TowerGraphs C header marks :=
      Equiv.ofBijective decoder (tower_decode_bijection vertices header marks)
    unfold towerTreeMass towerGraphMass populationSum
    exact Fintype.sum_equiv iso _ _ (fun _ => rfl)
  · intro C vertices header marks
    exact Nat.card_congr (Equiv.ofBijective
      (markedTowerFiniteIndependentNativeToOriginal (2*vertices.elements.length+1) vertices header marks)
      (tower_decode_bijection vertices header marks))

end ReducibleFlow.Statement
