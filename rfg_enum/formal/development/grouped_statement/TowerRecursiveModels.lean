module
public import CompactTowerLevel

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- The same nine all-orders level-evaluation assertions using the compact
scalar engine already used by the closed tower producer. This avoids
carrying a second, extensionally equal scalar implementation in a statement. -/
structure TowerRecursiveSpecification : Prop where
  recurrence : ∀ dimension marks children returned target,
    towerLevelValue dimension marks children returned target=
      towerLevelStep towerLevelValue dimension marks children returned target
  smaller : ∀ dimension marks children returned target (first second : RecursiveLevelLookup),
    (∀ size, size<dimension → ∀ a b flag key, first size a b flag key=second size a b flag key) →
    towerLevelStep first dimension marks children returned target=
      towerLevelStep second dimension marks children returned target
  fuel : ∀ fuel dimension, dimension<fuel → ∀ marks children returned target,
    towerLevelFuel fuel dimension marks children returned target=
      towerLevelValue dimension marks children returned target
  invalid : ∀ dimension marks children returned target,
    ¬ marks+children+bitValue returned≤dimension → towerLevelValue dimension marks children returned target=0
  graph : ∀ {V : Type u} (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V},
    LevelSlotColorSpec h marks children ret →
    ∀ target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children),
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val}=
      towerLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target
  named : ∀ dimension marks children returned word returnIn,
    towerNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn
  root : ∀ vertices children marks degrees,
    towerRootLevelCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees
  orbit_positive : ∀ {dimension children : Nat} (word : LevelChildDegreeWord dimension children),
    0<recursiveWordMultiplicity word
  exact_division : ∀ dimension marks children returned word returnIn,
    marks+children+bitValue returned≤dimension → recursiveWordMultiplicity word ∣
      towerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)

end ReducibleFlow.Statement
