module
public meta import LayerPlainProductionMemoRoot

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/- Executable micro-controls, also checked against _FFDP._dp in core.py.
These are runtime tests, not substitutes for the universal table proofs. -/
#eval do
  let check (label : String) (c : Nat) (focus : Fin c → Option (Fin c))
      (physical : Nat) (returnPresent : Bool)
      (expected : FiniteWeightedTable (Nat × Nat × Bool)) : IO Unit := do
    let actual := layerPlainProductionMemoRootTable (finListing c) focus physical returnPresent
    let passed := actual.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst)) &&
      expected.all (fun entry => decide
        (weightedTableLookup actual entry.fst = weightedTableLookup expected entry.fst))
    unless passed do throw (IO.userError ("plain memo control failed: " ++ label))
  check "empty" 0 (fun _ => none) 0 false [((0, 0, false), 1)]
  check "one physical free" 0 (fun _ => none) 1 false [((1, 0, false), 1)]
  check "two physical frees" 0 (fun _ => none) 2 false [((1, 0, false), 4), ((2, 0, false), 5)]
  check "virtual return only" 0 (fun _ => none) 0 true [((1, 0, true), 1)]
  check "one cone" 1 (fun _ => none) 0 false [((1, 0, false), 1)]
  check "one cone and one free" 1 (fun _ => none) 1 false [((1, 0, false), 2), ((2, 0, false), 3)]
  check "two-cone chain" 2 (fun cone => if cone.val = 1 then some ⟨0, by decide⟩ else none)
    0 false [((2, 0, false), 1)]
  check "two forced predecessors" 3 (fun cone => if cone.val < 2 then some ⟨2, by decide⟩ else none)
    0 false [((2, 0, false), 1), ((3, 0, false), 1)]
  let cones := finListing 0
  let focus : Fin 0 → Option (Fin 0) := fun _ => none
  let cache := layerPlainProductionRootCache (Fin 0) 2 false
  let valid := layer_plain_raw_root_cache_valid focus 2 false
  let cold := layerPlainProductionMemoEvaluate cones focus cache valid []
  let warm := layerPlainProductionMemoEvaluate cones focus cache valid cold.snd
  unless cold.fst = warm.fst ∧ cold.snd.length = warm.snd.length do
    throw (IO.userError "warm memo hit changed the output or extended the memo")
  IO.println "Eight plain execution controls and the warm-memo reuse control passed."

end ReducibleFlow.Formal

