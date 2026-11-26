module
public import TowerPopulationModels

/-! Physical tower trees modulo equality of their explicitly decoded edge
relations. The finite chart/fuel encoding is absent from this population;
local grammar and the derived physical depth bound remain separate laws.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

abbrev PhysicalTowerTree (C : Type u) (header : C) (marks : C → Prop) :=
  {code : MarkedTowerPhysicalTreeCode C //
    MarkedTowerPhysicalTreeNativeLevels code marks none ∧
      MarkedTowerPhysicalTreeBodyAdmissible code ∧ MarkedTowerPhysicalTreeFaithfulReturns code ∧
        markedTowerPhysicalTreePins code header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks}

def physicalTowerSetoid (C : Type u) (header : C) (marks : C → Prop) :
    Setoid (PhysicalTowerTree C header marks) where
  r first second := markedTowerPhysicalTreeRelation first.val = markedTowerPhysicalTreeRelation second.val
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

abbrev CoordinateTowerTrees {C : Type u} (_vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  Quotient (physicalTowerSetoid C header marks)

/-- Decode by the original literal recursive edge formula, not a chosen graph. -/
def coordinateTowerGraph {C : Type u} (vertices : FiniteListing C) {header : C} {marks : C → Prop}
    (tree : CoordinateTowerTrees vertices header marks) : C → C → Prop :=
  Quotient.lift (fun raw => markedTowerPhysicalTreeRelation raw.val) (fun _ _ same => same) tree

theorem coordinate_tower_graph_injective {C : Type u} (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) :
    Function.Injective (coordinateTowerGraph vertices (header:=header) (marks:=marks)) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro a b same
  exact Quotient.sound same

theorem coordinate_towers_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (CoordinateTowerTrees vertices header marks) := by
  letI : Fintype C := Fintype.ofList vertices.elements vertices.complete
  exact Finite.of_injective (coordinateTowerGraph vertices) (coordinate_tower_graph_injective vertices header marks)

def coordinateTowerMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := coordinate_towers_finite vertices header marks
  populationSum (fun tree : CoordinateTowerTrees vertices header marks => weight (coordinateTowerGraph vertices tree))

end ReducibleFlow.Statement
