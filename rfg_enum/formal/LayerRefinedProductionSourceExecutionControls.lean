module
public meta import LayerRefinedProductionActualCacheTerminal

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/- Small data-construction controls, not source-count assumptions.
The bijection and weighted identities are independently kernel proved. -/
#eval do
  let tag (source : Fin 4) : Nat × Bool := match source.val with
    | 0 => (2, true)
    | 1 => (0, false)
    | 2 => (2, true)
    | _ => (1, false)
  let actual := layerRefinedProductionSourceClasses (finListing 4) tag 2
  let expected : LayerRefinedProductionClasses := [((0, false), 1), ((1, false), 1), ((2, true), 2)]
  unless actual = expected do throw (IO.userError "actual source tags were not counted canonically")
  let permuted (source : Fin 4) : Nat × Bool := match source.val with
    | 0 => (1, false)
    | 1 => (2, true)
    | 2 => (0, false)
    | _ => (2, true)
  unless layerRefinedProductionSourceClasses (finListing 4) permuted 2 = expected do
    throw (IO.userError "source construction depends on arbitrary source order")
  unless layerRefinedProductionSourceClasses (finListing 0) (fun _ => (0, false)) 0 = [] do
    throw (IO.userError "empty source data is not empty")
  let dictionary := layerRefinedProductionEscapeDictionary 2 actual
  let exits : FiniteWeightedTable LayerRefinedProductionClasses :=
    [([((1, false), 2), ((2, true), 2)], 1),
      ([((1, false), 2), ((2, true), 1), ((3, true), 1)], 2),
      ([((1, false), 2), ((3, true), 2)], 1),
      ([((1, false), 1), ((2, false), 1), ((2, true), 2)], 1),
      ([((1, false), 1), ((2, false), 1), ((2, true), 1), ((3, true), 1)], 2),
      ([((1, false), 1), ((2, false), 1), ((3, true), 2)], 1)]
  unless dictionary.all (fun entry => decide
      (weightedTableLookup dictionary entry.fst = weightedTableLookup exits entry.fst)) &&
      exits.all (fun entry => decide
        (weightedTableLookup dictionary entry.fst = weightedTableLookup exits entry.fst)) do
    throw (IO.userError "actual-source terminal dictionary differs")
  unless weightedTableObservation dictionary (fun _ => 1) = 8 do
    throw (IO.userError "actual-source terminal total differs")
  IO.println "Four source-construction/terminal controls and the complete eight-choice total passed."

end ReducibleFlow.Formal

