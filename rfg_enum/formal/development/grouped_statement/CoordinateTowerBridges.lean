module
public import CoordinateTowerModels
public import TowerPopulationPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

def coordinateTowerOfChart {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (tree : TowerTrees vertices header marks) : CoordinateTowerTrees vertices header marks :=
  Quotient.mk _ ⟨markedTowerFinitePhysicalCodesDecode _ vertices tree.val,tree.property⟩

theorem coordinate_tower_chart_graph {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (tree : TowerTrees vertices header marks) :
    coordinateTowerGraph vertices (coordinateTowerOfChart vertices header marks tree) = towerGraph vertices tree := rfl

theorem coordinate_tower_chart_bijective {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Function.Bijective (coordinateTowerOfChart vertices header marks) := by
  constructor
  · intro first second same
    apply (tower_decode_bijection vertices header marks).1
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (coordinateTowerGraph vertices) same
  · intro target
    refine Quotient.inductionOn target ?_
    intro raw
    obtain ⟨_,tree,graph,_⟩ := marked_tower_manuscript_ENTIRE_arbitrary_tree_canonical_chart
      vertices raw.val header marks raw.property.2.1 raw.property.2.2.1 raw.property.2.2.2.1
        raw.property.1 raw.property.2.2.2.2
    exact ⟨tree,Quotient.sound graph⟩

def coordinateTowerChartLabels {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    TowerTrees vertices header marks ≃ CoordinateTowerTrees vertices header marks :=
  Equiv.ofBijective _ (coordinate_tower_chart_bijective vertices header marks)

theorem coordinate_tower_mass_chart {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) :
    coordinateTowerMass vertices header marks weight = towerTreeMass vertices header marks weight := by
  letI := tower_trees_finite vertices header marks
  letI := coordinate_towers_finite vertices header marks
  letI := Fintype.ofFinite (TowerTrees vertices header marks)
  letI := Fintype.ofFinite (CoordinateTowerTrees vertices header marks)
  unfold coordinateTowerMass towerTreeMass populationSum
  exact (Fintype.sum_equiv (coordinateTowerChartLabels vertices header marks) _ _ (fun _ => rfl)).symm

theorem coordinate_tower_card_chart {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Nat.card (CoordinateTowerTrees vertices header marks) = Nat.card (TowerTrees vertices header marks) :=
  (Nat.card_congr (coordinateTowerChartLabels vertices header marks)).symm

end ReducibleFlow.Statement
