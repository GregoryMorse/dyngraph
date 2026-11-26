module
public import RecursiveLevelNamed

/-! Full recursive numerical level producer, arbitrary original input
fibers, named-child coefficients and exact orbit division in one contract. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

structure RecursiveLevelSpecification : Prop where
  recurrence : ∀ dimension marks children returned target,
    recursiveLevelValue dimension marks children returned target=
      recursiveLevelStep recursiveLevelValue dimension marks children returned target
  smaller : ∀ dimension marks children returned target (first second : RecursiveLevelLookup),
    (∀ size, size<dimension → ∀ a b flag key, first size a b flag key=second size a b flag key) →
    recursiveLevelStep first dimension marks children returned target=
      recursiveLevelStep second dimension marks children returned target
  fuel : ∀ fuel dimension, dimension<fuel → ∀ marks children returned target,
    recursiveLevelFuel fuel dimension marks children returned target=
      recursiveLevelValue dimension marks children returned target
  invalid : ∀ dimension marks children returned target,
    ¬ marks+children+bitValue returned≤dimension → recursiveLevelValue dimension marks children returned target=0
  graph : ∀ {V : Type u} (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V},
    LevelSlotColorSpec h marks children ret →
    ∀ target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children),
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val} =
      recursiveLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target
  named : ∀ dimension marks children returned word returnIn,
    recursiveNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn
  root : ∀ vertices children marks degrees,
    recursiveRootCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees
  orbit_positive : ∀ {dimension children : Nat} (word : LevelChildDegreeWord dimension children),
    0<recursiveWordMultiplicity word
  exact_division : ∀ dimension marks children returned word returnIn,
    marks+children+bitValue returned≤dimension → recursiveWordMultiplicity word ∣
      recursiveLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)

theorem recursive_level_package : RecursiveLevelSpecification.{u} := by
  exact ⟨recursive_level_recurrence,recursive_level_step_smaller,recursive_level_fuel_sufficient,
    recursive_level_invalid,recursive_level_input_count,recursive_named_graph_count,recursive_root_graph_count,
    recursive_word_multiplicity_positive,recursive_named_divisible⟩

end ReducibleFlow.Statement
