module
public import CoordinateTowerPopulationModels
public import CoordinateTowerBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem coordinate_tower_inverse_graph {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (tree : CoordinateTowerTrees vertices header marks) :
    coordinateTowerGraph vertices tree =
      towerGraph vertices ((coordinateTowerChartLabels vertices header marks).symm tree) := by
  let labels := coordinateTowerChartLabels vertices header marks
  have law := coordinate_tower_chart_graph vertices header marks (labels.symm tree)
  change coordinateTowerGraph vertices (labels (labels.symm tree)) = _ at law
  simpa only [labels.apply_symm_apply] using law

theorem coordinate_tower_population_specification_iff :
    CoordinateTowerPopulationSpecification.{u} ↔ TowerPopulationSpecification.{u} := by
  constructor
  · intro h
    constructor
    · exact h.localGrammar
    · intro C vertices header marks
      let labels := coordinateTowerChartLabels vertices header marks
      obtain ⟨decoder,graph,bijective⟩ := h.decode vertices header marks
      exact ⟨fun tree => decoder (labels tree),
        fun tree => (graph (labels tree)).trans (coordinate_tower_chart_graph vertices header marks tree),
        bijective.comp labels.bijective⟩
    · intro C vertices code header marks body faithful pins levels cells
      obtain ⟨depth,tree,graph⟩ := h.arbitrary vertices code header marks body faithful pins levels cells
      exact ⟨depth,(coordinateTowerChartLabels vertices header marks).symm tree,
        (coordinate_tower_inverse_graph vertices header marks tree).symm.trans graph⟩
    · intro C vertices header marks weight
      exact (coordinate_tower_mass_chart vertices header marks weight).symm.trans (h.weighted vertices header marks weight)
    · intro C vertices header marks
      exact (coordinate_tower_card_chart vertices header marks).symm.trans (h.count vertices header marks)
  · intro h
    constructor
    · exact h.localGrammar
    · intro C vertices header marks
      let labels := coordinateTowerChartLabels vertices header marks
      obtain ⟨decoder,graph,bijective⟩ := h.decode vertices header marks
      exact ⟨fun tree => decoder (labels.symm tree),
        fun tree => (graph (labels.symm tree)).trans (coordinate_tower_inverse_graph vertices header marks tree).symm,
        bijective.comp labels.symm.bijective⟩
    · intro C vertices code header marks body faithful pins levels cells
      obtain ⟨depth,tree,graph⟩ := h.arbitrary vertices code header marks body faithful pins levels cells
      exact ⟨depth,coordinateTowerChartLabels vertices header marks tree,
        (coordinate_tower_chart_graph vertices header marks tree).trans graph⟩
    · intro C vertices header marks weight
      exact (coordinate_tower_mass_chart vertices header marks weight).trans (h.weighted vertices header marks weight)
    · intro C vertices header marks
      exact (coordinate_tower_card_chart vertices header marks).trans (h.count vertices header marks)

end ReducibleFlow.Statement
