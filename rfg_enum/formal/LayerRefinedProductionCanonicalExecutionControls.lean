module
public meta import LayerRefinedProductionCanonicalTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/- Runtime controls supplement the universal literal-sum proofs.
They compare complete concrete canonical keys, not truncated signatures. -/
#eval do
  let check (label : String) (classes : LayerRefinedProductionClasses)
      (targets : Nat) (eligible : Bool)
      (expected : FiniteWeightedTable LayerRefinedProductionClassKey) : IO Unit := do
    let actual := layerRefinedProductionCanonicalClassesTable targets eligible classes
    let cap := layerRefinedProductionClassDegreeCap classes + targets
    let expectedKeys := weightedTablePushforward (layerRefinedProductionCanonicalClassKey cap) expected
    let passed := actual.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expectedKeys entry.fst)) &&
      expectedKeys.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expectedKeys entry.fst))
    unless passed do throw (IO.userError ("canonical refined class control failed: " ++ label))
    unless actual.all (fun entry =>
        entry.fst.fst.all (fun item => item.snd != 0) &&
          decide ((entry.fst.fst.map Prod.fst).Nodup)) do
      throw (IO.userError ("canonical class output contains a zero or duplicate tag: " ++ label))
    unless (actual.map Prod.fst).Nodup do
      throw (IO.userError ("canonical output dictionary contains duplicate keys: " ++ label))
  check "empty classes" [] 0 false [(([], 0), 1)]
  check "forced degree-zero class" [((0, false), 2)] 0 false
    [(([((0, false), 2)], 0), 1)]
  check "one physical target" [((0, false), 2)] 1 false
    [(([((1, false), 2)], 0), 1),
     (([((0, false), 1), ((1, false), 1)], 0), 2),
     (([((0, false), 2)], 0), 1)]
  check "new return shots" [((0, false), 2)] 0 true
    [(([((0, true), 2)], 2), 1),
     (([((0, false), 1), ((0, true), 1)], 1), 2),
     (([((0, false), 2)], 0), 1)]
  check "old shots suppress a second return" [((1, true), 1)] 2 true
    [(([((3, true), 1)], 0), 1),
     (([((2, true), 1)], 0), 2),
     (([((1, true), 1)], 0), 1)]
  check "collisions merge counts" [((0, false), 1), ((1, true), 1)] 1 true
    [(([((1, true), 1), ((2, true), 1)], 1), 1),
     (([((0, true), 1), ((2, true), 1)], 1), 1),
     (([((1, false), 1), ((2, true), 1)], 0), 1),
     (([((0, false), 1), ((2, true), 1)], 0), 1),
     (([((1, true), 1), ((1, true), 1)], 1), 1),
     (([((0, true), 1), ((1, true), 1)], 1), 1),
     (([((1, false), 1), ((1, true), 1)], 0), 1),
     (([((0, false), 1), ((1, true), 1)], 0), 1)]
  check "degree beyond previous fixture" [((7, false), 2)] 1 false
    [(([((8, false), 2)], 0), 1),
     (([((7, false), 1), ((8, false), 1)], 0), 2),
     (([((7, false), 2)], 0), 1)]
  check "zero-count high-degree input" [((1, true), 1), ((47, false), 0)] 2 true
    [(([((3, true), 1)], 0), 1),
     (([((2, true), 1)], 0), 2),
     (([((1, true), 1)], 0), 1)]
  IO.println "Eight complete-key canonical refined class controls passed."

end ReducibleFlow.Formal

