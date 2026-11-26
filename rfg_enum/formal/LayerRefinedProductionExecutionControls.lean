module
public meta import LayerRefinedProductionCurrentCellBridge

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/- Local execution controls checked independently against _FFDP._cls.
The finite four-degree signature is only a test fixture, never a
production cutoff; the fixture rejects any out-of-domain output. -/
#eval do
  let signature (key : LayerRefinedProductionClassKey) : List Nat × Nat :=
    ((productListing (finListing 4) boolListing).elements.map (fun tag : Fin 4 × Bool =>
      (key.fst.map (fun entry : (Nat × Bool) × Nat => if entry.fst = (tag.fst.val, tag.snd)
        then entry.snd else 0)).sum), key.snd)
  let check (label : String) (classes : LayerRefinedProductionClasses)
      (targets : Nat) (eligible : Bool)
      (expected : FiniteWeightedTable LayerRefinedProductionClassKey) : IO Unit := do
    let actual := layerRefinedProductionClassesTable targets eligible classes
    unless actual.all (fun entry => entry.fst.fst.all (fun item => item.fst.fst < 4)) do
      throw (IO.userError ("refined cell control exceeded its fixture domain: " ++ label))
    let actualSignatures := weightedTablePushforward signature actual
    let expectedSignatures := weightedTablePushforward signature expected
    let passed := actualSignatures.all (fun entry => decide
        (weightedTableLookup actualSignatures entry.fst =
          weightedTableLookup expectedSignatures entry.fst)) &&
      expectedSignatures.all (fun entry => decide
        (weightedTableLookup actualSignatures entry.fst =
          weightedTableLookup expectedSignatures entry.fst))
    unless passed do throw (IO.userError ("refined class control failed: " ++ label))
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
  check "two old classes and collisions" [((0, false), 1), ((1, true), 1)] 1 true
    [(([((1, true), 1), ((2, true), 1)], 1), 1),
     (([((0, true), 1), ((2, true), 1)], 1), 1),
     (([((1, false), 1), ((2, true), 1)], 0), 1),
     (([((0, false), 1), ((2, true), 1)], 0), 1),
     (([((1, true), 1), ((1, true), 1)], 1), 1),
     (([((0, true), 1), ((1, true), 1)], 1), 1),
     (([((1, false), 1), ((1, true), 1)], 0), 1),
     (([((0, false), 1), ((1, true), 1)], 0), 1)]
  IO.println "Six refined class execution controls passed."

end ReducibleFlow.Formal

