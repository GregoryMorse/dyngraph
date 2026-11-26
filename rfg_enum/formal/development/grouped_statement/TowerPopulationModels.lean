module
public import TowerOriginalRawWholeSourceCallerPart05
public import PopulationSums

/-! Finite trees of physical levels, with canonical entry labels.
The local grammar retains original arc sources, returned child graphs and
all mark/core conditions. The depth bound is derived, not supplied as fuel. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Actual joint cores on fixed physical labels and marks. -/
abbrev TowerGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}

/-- Canonical finite entry-labelled trees. Every child receives its actual
cell plus a return placeholder. Both local flat validity and literal
faithful returns are checked at every node. -/
abbrev TowerTrees {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none

/-- Every child path is shorter than this positive depth bound. This
inductive form does not depend on a compiler-generated pattern matcher. -/
inductive TowerDepth : {C : Type u} → MarkedTowerPhysicalTreeCode C → Nat → Prop where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q, MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
      {fuel : Nat} (nested : ∀ q fat, TowerDepth (children q fat) fuel) :
      TowerDepth (.node frame sources children) (fuel+1)

/-- Decode by the displayed recursive internal/cross-cell edge formula. -/
def towerGraph {C : Type u} (vertices : FiniteListing C) {header : C} {marks : C → Prop}
    (tree : TowerTrees vertices header marks) : C → C → Prop :=
  markedTowerPhysicalTreeRelation
    (markedTowerFinitePhysicalCodesDecode (2*vertices.elements.length+1) vertices tree.val)

theorem tower_graphs_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerGraphs C header marks) := by
  let listing := markedTowerFiniteOriginalJointCoreGraphListing vertices header marks
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem tower_trees_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerTrees vertices header marks) := by
  let listing := markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Any integer observation of the actual complete core graph, including
edge, degree, return and minimum-exit statistics. -/
def towerTreeMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_trees_finite vertices header marks
  populationSum (fun tree : TowerTrees vertices header marks => weight (towerGraph vertices tree))

/-- The same observation on the original joint-core population. -/
def towerGraphMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_graphs_finite vertices header marks
  populationSum (fun graph : TowerGraphs C header marks => weight graph.val.val)

/-- The physical bijection and complete weighted census. Decoder existence
is constrained by its literal graph formula, not an unknown count function. -/
structure TowerPopulationSpecification : Prop where
  localGrammar : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks →
    (TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks ↔
      MarkedTowerPhysicalTreeNativeLevels code marks none ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks)
  decode : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    ∃ decoder : TowerTrees vertices header marks → TowerGraphs C header marks,
      (∀ tree, (decoder tree).val.val=towerGraph vertices tree) ∧ Function.Bijective decoder
  arbitrary : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks → MarkedTowerPhysicalTreeNativeLevels code marks none →
    MarkedTowerPhysicalTreeIndependentCoreCells code marks →
      TowerDepth code (2*vertices.elements.length+1) ∧
      ∃ tree : TowerTrees vertices header marks, towerGraph vertices tree=markedTowerPhysicalTreeRelation code
  weighted : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int),
    towerTreeMass vertices header marks weight=towerGraphMass vertices header marks weight
  count : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerTrees vertices header marks)=Nat.card (TowerGraphs C header marks)

end ReducibleFlow.Statement
