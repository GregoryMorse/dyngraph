module
public import CoordinateTowerModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

/-- Complete original five-clause tower contract in coordinate-independent form. -/
structure CoordinateTowerPopulationSpecification : Prop where
  localGrammar : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks →
    (TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks ↔
      MarkedTowerPhysicalTreeNativeLevels code marks none ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks)
  decode : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    ∃ decoder : CoordinateTowerTrees vertices header marks → TowerGraphs C header marks,
      (∀ tree, (decoder tree).val.val=coordinateTowerGraph vertices tree) ∧ Function.Bijective decoder
  arbitrary : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks → MarkedTowerPhysicalTreeNativeLevels code marks none →
    MarkedTowerPhysicalTreeIndependentCoreCells code marks →
      TowerDepth code (2*vertices.elements.length+1) ∧
      ∃ tree : CoordinateTowerTrees vertices header marks, coordinateTowerGraph vertices tree=markedTowerPhysicalTreeRelation code
  weighted : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int),
    coordinateTowerMass vertices header marks weight=towerGraphMass vertices header marks weight
  count : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (CoordinateTowerTrees vertices header marks)=Nat.card (TowerGraphs C header marks)

end ReducibleFlow.Statement
