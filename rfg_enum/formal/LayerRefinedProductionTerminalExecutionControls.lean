module
public meta import LayerRefinedProductionCacheKey

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/- Complete keys were independently checked by enumerating literal
per-source Boolean exit choices in Python. These fixtures supplement
the universal escape-family proofs and are not production constants. -/
#eval do
  let check (label : String) (classes : LayerRefinedProductionClasses)
      (expected : FiniteWeightedTable LayerRefinedProductionClasses) : IO Unit := do
    let actual := layerRefinedProductionEscapeDictionary (layerRefinedProductionClassDegreeCap classes) classes
    let passed := actual.all (fun entry => decide
      (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst)) &&
      expected.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst))
    unless passed do throw (IO.userError ("terminal escape control failed: " ++ label))
    unless actual.all (fun entry => entry.fst.all (fun item => item.snd != 0) &&
        decide ((entry.fst.map Prod.fst).Nodup)) do
      throw (IO.userError ("terminal output has a zero or duplicate tag: " ++ label))
    unless (actual.map Prod.fst).Nodup do
      throw (IO.userError ("terminal dictionary has duplicate keys: " ++ label))
  check "empty" [] [([], 1)]
  check "one forced exit" [((0, false), 1)] [([((1, false), 1)], 1)]
  check "three forced exits" [((0, false), 3)] [([((1, false), 3)], 1)]
  check "one optional exit" [((1, false), 1)]
    [([((1, false), 1)], 1), ([((2, false), 1)], 1)]
  check "two stored shots" [((2, true), 2)]
    [([((2, true), 2)], 1), ([((2, true), 1), ((3, true), 1)], 2), ([((3, true), 2)], 1)]
  check "forced and optional collision" [((0, false), 1), ((1, false), 2)]
    [([((1, false), 3)], 1), ([((1, false), 2), ((2, false), 1)], 2),
      ([((1, false), 1), ((2, false), 2)], 1)]
  check "degree seven" [((7, false), 1)]
    [([((7, false), 1)], 1), ([((8, false), 1)], 1)]
  check "zero-mass degree forty-seven" [((47, true), 0)] [([], 1)]
  let cache : LayerRefinedProductionCacheData (Fin 0) := {
    previousCones := fun _ => false
    olderCones := fun _ => false
    previousPhysical := 2
    olderPhysical := [((2, true), 2)]
    unplacedPhysical := 0
    returnStatus := 2 }
  let expected : FiniteWeightedTable LayerRefinedProductionOutputKey :=
    [(((0, 0, false), [((1, false), 2), ((2, true), 2)]), 1),
      (((0, 0, false), [((1, false), 2), ((2, true), 1), ((3, true), 1)]), 2),
      (((0, 0, false), [((1, false), 2), ((3, true), 2)]), 1)]
  let actual := layerRefinedProductionCacheTerminalTable cache
  unless actual.all (fun entry => decide
      (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst)) &&
      expected.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst)) do
    throw (IO.userError "full cache terminal table differs")
  unless weightedTableObservation actual (fun _ => 1) = 4 do
    throw (IO.userError "full cache terminal marginal differs")
  let equal (first second : LayerRefinedProductionCacheData (Fin 0)) : Bool :=
    match layerRefinedProductionCacheDecidableEq (finListing 0) first second with
    | isTrue _ => true
    | isFalse _ => false
  unless equal cache cache do throw (IO.userError "concrete cache equality is not reflexive")
  let other : LayerRefinedProductionCacheData (Fin 0) :=
    {cache with olderPhysical := [((7, true), 2)]}
  unless !(equal cache other) do
    throw (IO.userError "concrete refined cache key loses exact old degrees")
  IO.println "Nine complete terminal tables and two concrete refined-key controls passed."

end ReducibleFlow.Formal

