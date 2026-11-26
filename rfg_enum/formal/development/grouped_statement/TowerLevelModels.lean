module
public import LevelNativeRootReturnNamedCoefficients
public import MathlibAdapter

/-! Literal full-key level coefficients. These mathematical populations
are not an arbitrary supplied R/M table. The separate layered transition
interface is needed for their optimized computation. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem tower_return_vertex_bound (dimension marks children : Nat) :
    0 < levelNumericInputPopulation dimension marks children true (.inl true) := Nat.zero_lt_succ 0

/-- The optional physical return, by the primitive Boolean eliminator. -/
def towerLevelReturn (dimension marks children : Nat) (returned : Bool) :
    Option (LevelNumericInputVertex dimension marks children returned) :=
  Bool.rec (motive := fun flag => Option (LevelNumericInputVertex dimension marks children flag))
    none (some ⟨.inl true,⟨0,tower_return_vertex_bound dimension marks children⟩⟩) returned

/-- Actual flat marked levels with separate entry, return, marks and children. -/
abbrev TowerLevelGraph (dimension marks children : Nat) (returned : Bool) :=
  LevelMarkedFlatGraph (LevelNumericInputVertex dimension marks children returned)
    (levelNumericInputEntry dimension marks children returned)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (towerLevelReturn dimension marks children returned)

/-- One named child retains its full physical outdegree and return bit;
q is the full return indegree, including all actual sources exactly once. -/
def TowerLevelSelection (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat)
    (edges : LevelNumericInputVertex dimension marks children returned →
      LevelNumericInputVertex dimension marks children returned → Prop) : Prop :=
  (∀ child, (Nat.card {target // edges (levelNumericChildVertex dimension marks children returned child) target},
    decide (∃ r, towerLevelReturn dimension marks children returned=some r ∧
      edges (levelNumericChildVertex dimension marks children returned child) r)) =
      ((word child).1.val,(word child).2)) ∧
  Nat.card {source // ∃ r, towerLevelReturn dimension marks children returned=some r ∧ edges source r}=q

/-- All actual flat levels with the original named-child getters. -/
abbrev TowerLevelFiber (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :=
  {graph : TowerLevelGraph dimension marks children returned //
    TowerLevelSelection dimension marks children returned word q graph.val}

/-- Invalid color budgets are explicitly zero; all valid fibers are actual
finite physical graph populations, with no counter parameter. -/
def towerLevelCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) : Nat :=
  if marks+children+returned.toNat≤dimension then
    Nat.card (TowerLevelFiber dimension marks children returned word q) else 0

/-- Root levels have no return and retain each child's complete degree. -/
def towerRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerLevelCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

end ReducibleFlow.Statement
