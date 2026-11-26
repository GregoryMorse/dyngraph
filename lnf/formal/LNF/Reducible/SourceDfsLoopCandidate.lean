module

public import LNF.Reducible.SourceDfsLoopClockBranches

public section

/-! Literal pure range helpers and candidate filters, including None/or/and
    short circuits, cached frame mode, and actual visited membership. Current
    views derive graphCandidateAllowed; it is not an accepted guard premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

instance sourceHybridOverlapDecidable (clock : HybridClock N) (node : N) :
    Decidable (hybridOverlap clock node) :=
  inferInstanceAs (Decidable (clock.pre node ≤ clock.windowHigh ∧ clock.windowLow ≤ clock.post node))

instance sourceHybridSubsetDecidable (clock : HybridClock N) (node : N) :
    Decidable (hybridWindowSubset clock node) :=
  inferInstanceAs (Decidable (clock.pre node ≤ clock.windowLow ∧ clock.windowHigh ≤ clock.post node))

instance sourceGraphCandidateDecidable [DecidableEq N] (state : HybridState N) (frame : HybridFrame N) (node : N) :
    Decidable (graphCandidateAllowed state frame node) :=
  inferInstanceAs (Decidable (hybridOverlap state.clock node ∧ node ∉ state.visited ∧
    (frame.graph = true → ¬ hybridWindowSubset state.clock node)))

@[expose] def integerValuesLE (first second : Value) : Option Bool :=
  match first, second with
  | .integer a, .integer b => some (decide (a ≤ b))
  | _, _ => none

@[expose] def sourceRangeOverlap (heap : Heap) (first second : Value) : Option Bool := do
  let high ← readSubscript heap second (.integer 1)
  let initial ← match high with
    | .none => some true
    | _ => do
      let low ← readSubscript heap first (.integer 0)
      let repeatedHigh ← readSubscript heap second (.integer 1)
      integerValuesLE low repeatedHigh
  if initial then
    let low ← readSubscript heap second (.integer 0)
    let high ← readSubscript heap first (.integer 1)
    integerValuesLE low high
  else some false

@[expose] def sourceRangeSubset (heap : Heap) (first second : Value) : Option Bool := do
  let firstLow ← readSubscript heap first (.integer 0)
  let secondLow ← readSubscript heap second (.integer 0)
  let initial ← integerValuesLE secondLow firstLow
  if initial then
    let firstHigh ← readSubscript heap first (.integer 1)
    let secondHigh ← readSubscript heap second (.integer 1)
    integerValuesLE firstHigh secondHigh
  else some false

@[expose] def sourceVisitedContains (heap : Heap) (receiver value : Value) : Option Bool :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.set values) => some (decide (value ∈ values))
    | _ => none
  | _ => none

@[expose] def sourceCandidateFilter (heap : Heap) (env : Environment) : Option Bool := do
  let frame ← env "f"
  let graph ← stringKeyRead heap frame "in_graph_search"
  let intervals ← env "dfs_int"
  let child ← env "v"
  let cell ← readSubscript heap intervals child
  let window ← env "ci"
  let overlap ← sourceRangeOverlap heap cell window
  if overlap then
    let admissible ← match graph with
      | .boolean false => some true
      | .boolean true => do
        let subsetWindow ← env "ci"
        let subsetIntervals ← env "dfs_int"
        let subsetChild ← env "v"
        let subsetCell ← readSubscript heap subsetIntervals subsetChild
        let subset ← sourceRangeSubset heap subsetWindow subsetCell
        pure (!subset)
      | _ => none
    if admissible then
      let visited ← env "visited"
      let visitedChild ← env "v"
      let seen ← sourceVisitedContains heap visited visitedChild
      pure (!seen)
    else some false
  else some false

theorem sourceRangeOverlap_clock {state : OwnedHeap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory state env layout window clock) (node : N) :
    sourceRangeOverlap state.heap (.reference (layout.cell node)) (.reference window) =
      some (decide (hybridOverlap clock node)) := by
  by_cases first : clock.pre node ≤ clock.windowHigh <;>
    simp [sourceRangeOverlap, readSubscript, memory.events.cells node, memory.ci.array, integerValuesLE,
      Int.ofNat_le, hybridOverlap, first]

theorem sourceRangeSubset_clock {state : OwnedHeap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory state env layout window clock) (node : N) :
    sourceRangeSubset state.heap (.reference window) (.reference (layout.cell node)) =
      some (decide (hybridWindowSubset clock node)) := by
  by_cases first : clock.pre node ≤ clock.windowLow <;>
    simp [sourceRangeSubset, readSubscript, memory.events.cells node, memory.ci.array, integerValuesLE,
      Int.ofNat_le, hybridWindowSubset, first]

theorem sourceVisitedContains_membership {state : OwnedHeap} {label : N → Int} {address : Nat} {visited : List N}
    (memory : PrivateVisitedMemory state label address visited) (node : N) [DecidableEq N] :
    sourceVisitedContains state.heap (.reference address) (.integer (label node)) = some (decide (node ∈ visited)) := by
  obtain ⟨values, typed, membership⟩ := memory.representation
  have booleanEqual : decide (Value.integer (label node) ∈ values) = decide (node ∈ visited) :=
    by simp only [membership node]
  simp [sourceVisitedContains, typed, booleanEqual]

theorem sourceCandidateFilter_projection [DecidableEq N] {before : HeapHybridState N} {env : Environment}
    {layout : ClockLayout N} {window stackAddress visitedAddress : Nat} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)} (clock : SourceClockMemory before.storage env layout window before.control.clock)
    (privateMemory : PrivateHybridMemory layout.label stackAddress visitedAddress (top :: rest) before)
    (node : N) (frameRead : env "f" = some (.reference top.address))
    (childRead : env "v" = some (.integer (layout.label node)))
    (visitedRead : env "visited" = some (.reference visitedAddress)) :
    sourceCandidateFilter before.storage.heap env = some (decide (graphCandidateAllowed before.control top.frame node)) := by
  have frameMemory := privateMemory.stack.frames top (by simp)
  have overlap := sourceRangeOverlap_clock clock node
  have subset := sourceRangeSubset_clock clock node
  have member := sourceVisitedContains_membership privateMemory.visited node
  cases graph : top.frame.graph <;>
    by_cases overlaps : hybridOverlap before.control.clock node <;>
    by_cases contained : hybridWindowSubset before.control.clock node <;>
    by_cases seen : node ∈ before.control.visited <;>
    simp [sourceCandidateFilter, frameRead, frameMemory.graphRead, clock.bindings.intervals,
      childRead, clock.events.cellRead node, clock.bindings.ci, overlap, subset,
      graph, overlaps, contained, visitedRead, member, seen, graphCandidateAllowed]

end LNF.Reducible.DfsD3
