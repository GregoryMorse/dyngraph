module

public import LNF.PythonSetIterator
public import LNF.Reducible.SourceCollectRun

public section

/-! Physical predecessor tables expand incomingScan on the SAME keys.
Every legal existing source collector run admits an annotation by the
literal iterator scans; pop order, partial enqueue rows and result remain
identical. Costs depend on allocated slots, without a density assumption.
Heap ownership/frozen-table realization and vendor-binary provenance are
separate obligations, not assumptions of a wanted degree/time bound. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetIncoming (tables : V → List (PythonSetSlot V)) (node : V) : List V :=
  pythonSetKeys (tables node)

@[expose] def sourceSetCapacity (tables : V → List (PythonSetSlot V)) (node : V) : Nat :=
  (tables node).length

@[expose] def SourceIncomingSetTables (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) : Prop :=
  (∀ node, (sourceSetIncoming tables node).Nodup) ∧
  ∀ node source, source ∈ sourceSetIncoming tables node ↔ I.edge source node = true

def sourceIncomingSetCheck (I : CollectInputs V) (node source : V) : Bool :=
  if rawCandidate I source node then I.allowed (I.lift source) else true

def sourceIncomingSetScan (I : CollectInputs V) (tables : V → List (PythonSetSlot V))
    (node : V) : PythonSetScan V :=
  pythonSetCheckedScan (sourceIncomingSetCheck I node) (tables node)

theorem sourceIncomingSetScan_value (I : CollectInputs V) (remaining : List V)
    (node : V) (table : List (PythonSetSlot V)) :
    (pythonSetCheckedScan (sourceIncomingSetCheck I node) table).keys =
      (incomingScan I remaining node (pythonSetKeys table)).1 ∧
    (pythonSetCheckedScan (sourceIncomingSetCheck I node) table).exhausted =
      (incomingScan I remaining node (pythonSetKeys table)).2.2 := by
  induction table with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih =>
    cases slot with
    | empty | dummy =>
      simpa only [pythonSetCheckedScan, pythonSetKeys, List.filterMap_cons, pythonSetSlotKey] using ih
    | active source =>
      by_cases raw : rawCandidate I source node = true
      · by_cases allowed : I.allowed (I.lift source) = true
        · simp [pythonSetCheckedScan, sourceIncomingSetCheck, incomingScan, pythonSetKeys,
            pythonSetSlotKey, raw, allowed, ih.1, ih.2]
        · simp [pythonSetCheckedScan, sourceIncomingSetCheck, incomingScan, pythonSetKeys,
            pythonSetSlotKey, raw, allowed]
      · simp [pythonSetCheckedScan, sourceIncomingSetCheck, incomingScan, pythonSetKeys,
          pythonSetSlotKey, raw, ih.1, ih.2]

theorem sourceIncomingSetScan_bounds (I : CollectInputs V) (remaining : List V)
    (tables : V → List (PythonSetSlot V)) (node : V) :
    (sourceIncomingSetScan I tables node).inspected ≤ sourceSetCapacity tables node ∧
    (sourceIncomingSetScan I tables node).calls ≤
      (incomingScan I remaining node (sourceSetIncoming tables node)).1.length + 1 := by
  refine ⟨pythonSetCheckedScan_work _ _, ?_⟩
  have calls := pythonSetCheckedScan_calls (sourceIncomingSetCheck I node) (tables node)
  rw [(sourceIncomingSetScan_value I remaining node (tables node)).1] at calls
  change (sourceIncomingSetScan I tables node).calls =
    (incomingScan I remaining node (sourceSetIncoming tables node)).1.length +
    (if (sourceIncomingSetScan I tables node).exhausted then 1 else 0) at calls
  split at calls <;> omega

theorem sourceIncomingSetScan_success (I : CollectInputs V) (remaining : List V)
    (tables : V → List (PythonSetSlot V)) (node : V)
    (passed : (incomingScan I remaining node (sourceSetIncoming tables node)).2.2 = true) :
    (sourceIncomingSetScan I tables node).inspected = sourceSetCapacity tables node ∧
    (sourceIncomingSetScan I tables node).keys = sourceSetIncoming tables node := by
  apply pythonSetCheckedScan_success
  exact (sourceIncomingSetScan_value I remaining node (tables node)).2.trans passed

theorem sourceIncomingSetScan_rejected (I : CollectInputs V) (remaining : List V)
    (tables : V → List (PythonSetSlot V)) (node : V)
    (failed : (incomingScan I remaining node (sourceSetIncoming tables node)).2.2 = false) :
    ∃ before source, (sourceIncomingSetScan I tables node).keys = before ++ [source] ∧
      rawCandidate I source node = true ∧ I.allowed (I.lift source) = false ∧
      ∀ earlier, earlier ∈ before → sourceIncomingSetCheck I node earlier = true := by
  have rejected := (sourceIncomingSetScan_value I remaining node (tables node)).2.trans failed
  obtain ⟨before, source, same, guard, prior⟩ := pythonSetCheckedScan_rejected (sourceIncomingSetCheck I node) (tables node) rejected
  have raw : rawCandidate I source node = true := by
    by_cases raw : rawCandidate I source node = true
    · exact raw
    · simp only [sourceIncomingSetCheck, ite_eq_right raw, Bool.true_eq_false] at guard
  have allowed : I.allowed (I.lift source) = false := by
    simpa only [sourceIncomingSetCheck, ite_eq_left raw] using guard
  exact ⟨before, source, same, raw, allowed, prior⟩

@[expose] def sourceSetScanSlots (scans : List (PythonSetScan V)) : Nat :=
  vertexWeightSum PythonSetScan.inspected scans

@[expose] def sourceSetScanCalls (scans : List (PythonSetScan V)) : Nat :=
  vertexWeightSum PythonSetScan.calls scans

inductive SourceSetCollectLoopRun (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) :
    List V → (V → Bool) → List V → List (V × List V × List V) →
      Option (List V) → List (PythonSetScan V) → Prop where
  | stop {remaining : List V} {pending : V → Bool} :
      (∀ key, pending key = false) → SourceSetCollectLoopRun I tables remaining pending [] [] (some []) []
  | reject {remaining : List V} {pending : V → Bool} {node : V} :
      node ∈ remaining → pending node = true →
      (incomingScan I (without remaining node) node (sourceSetIncoming tables node)).2.2 = false →
      SourceSetCollectLoopRun I tables remaining pending [node]
        [sourceScanRow I (sourceSetIncoming tables) remaining node] none [sourceIncomingSetScan I tables node]
  | pop {remaining : List V} {pending : V → Bool} {node : V}
      {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)} :
      node ∈ remaining → pending node = true →
      (incomingScan I (without remaining node) node (sourceSetIncoming tables node)).2.2 = true →
      SourceSetCollectLoopRun I tables (without remaining node)
        (sourceNextPending I (sourceSetIncoming tables) remaining pending node) pops rows result physical →
      SourceSetCollectLoopRun I tables remaining pending (node :: pops)
        (sourceScanRow I (sourceSetIncoming tables) remaining node :: rows) (result.map (List.cons node))
        (sourceIncomingSetScan I tables node :: physical)

theorem sourceCollectLoopRun_setIterator (I : CollectInputs V) (tables : V → List (PythonSetSlot V))
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun I (sourceSetIncoming tables) remaining pending pops rows result) :
    ∃ physical, SourceSetCollectLoopRun I tables remaining pending pops rows result physical := by
  induction run with
  | stop inactive => exact ⟨[], .stop inactive⟩
  | reject member active failed => exact ⟨_, .reject member active failed⟩
  | pop member active passed tail ih =>
    obtain ⟨physical, annotated⟩ := ih
    exact ⟨_, .pop member active passed annotated⟩

theorem sourceSetCollectLoopRun_source (I : CollectInputs V) (tables : V → List (PythonSetSlot V))
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)}
    (run : SourceSetCollectLoopRun I tables remaining pending pops rows result physical) :
    SourceCollectLoopRun I (sourceSetIncoming tables) remaining pending pops rows result := by
  induction run with
  | stop inactive => exact .stop inactive
  | reject member active failed => exact .reject member active failed
  | pop member active passed tail ih => exact .pop member active passed ih

theorem sourceSetCollectLoopRun_keys (I : CollectInputs V) (tables : V → List (PythonSetSlot V))
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)}
    (run : SourceSetCollectLoopRun I tables remaining pending pops rows result physical) :
    physical.map PythonSetScan.keys = rows.map (fun row => row.2.1) := by
  induction run with
  | stop => rfl
  | @reject remaining pending node member active failed =>
    simp only [List.map_cons, List.map_nil, sourceScanRow]
    exact congrArg (fun keys => [keys]) (sourceIncomingSetScan_value I (without remaining node) node (tables node)).1
  | @pop remaining pending node pops rows result physical member active passed tail ih =>
    simp only [List.map_cons, sourceScanRow]
    rw [ih]
    exact congrArg (fun keys => keys :: rows.map (fun row => row.2.1))
      (sourceIncomingSetScan_value I (without remaining node) node (tables node)).1

theorem sourceSetCollectLoopRun_work (I : CollectInputs V) (tables : V → List (PythonSetSlot V))
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)}
    (run : SourceSetCollectLoopRun I tables remaining pending pops rows result physical) :
    sourceSetScanSlots physical ≤ vertexWeightSum (sourceSetCapacity tables) pops ∧
    sourceSetScanCalls physical ≤ sourceScannedSlots rows + pops.length := by
  induction run with
  | stop => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | @reject remaining pending node member active failed =>
    have bound := sourceIncomingSetScan_bounds I (without remaining node) tables node
    simpa only [sourceSetScanSlots, sourceSetScanCalls, sourceScannedSlots, vertexWeightSum_cons,
      vertexWeightSum_nil, Nat.add_zero, List.length_cons, List.length_nil, sourceScanRow] using bound
  | @pop remaining pending node pops rows result physical member active passed tail ih =>
    have bound := sourceIncomingSetScan_bounds I (without remaining node) tables node
    constructor
    · exact Nat.add_le_add bound.1 ih.1
    · simp only [sourceSetScanCalls, sourceScannedSlots, vertexWeightSum_cons, List.length_cons, sourceScanRow]
      change _ + _ ≤ _ + _ + _
      have tailCalls := ih.2
      have currentCalls := bound.2
      dsimp only [sourceSetScanCalls, sourceScannedSlots] at tailCalls
      omega

inductive SourceSetCollectRun (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) (seeds : List V) :
    List V → List (V × List V × List V) → Option (List V) → List (PythonSetScan V) → Prop where
  | rejectSeed : (sourceSeedScan I seeds).2 = false → SourceSetCollectRun I tables seeds [] [] none []
  | start {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)} :
      (sourceSeedScan I seeds).2 = true →
      SourceSetCollectLoopRun I tables I.vertices I.seeds pops rows result physical →
      SourceSetCollectRun I tables seeds pops rows result physical

theorem sourceCollectRun_setIterator (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) (seeds : List V)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I (sourceSetIncoming tables) seeds pops rows result) :
    ∃ physical, SourceSetCollectRun I tables seeds pops rows result physical := by
  cases run with
  | rejectSeed failed => exact ⟨[], .rejectSeed failed⟩
  | start passed loop =>
    obtain ⟨physical, annotated⟩ := sourceCollectLoopRun_setIterator I tables loop
    exact ⟨physical, .start passed annotated⟩

theorem sourceSetCollectRun_source (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) (seeds : List V)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)}
    (run : SourceSetCollectRun I tables seeds pops rows result physical) :
    SourceCollectRun I (sourceSetIncoming tables) seeds pops rows result := by
  cases run with
  | rejectSeed failed => exact .rejectSeed failed
  | start passed loop => exact .start passed (sourceSetCollectLoopRun_source I tables loop)

theorem sourceSetCollectRun_work (I : CollectInputs V) (tables : V → List (PythonSetSlot V)) (seeds : List V)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} {physical : List (PythonSetScan V)}
    (run : SourceSetCollectRun I tables seeds pops rows result physical) :
    sourceSetScanSlots physical ≤ vertexWeightSum (sourceSetCapacity tables) pops ∧
    sourceSetScanCalls physical ≤ sourceScannedSlots rows + pops.length := by
  cases run with
  | rejectSeed => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | start passed loop => exact sourceSetCollectLoopRun_work I tables loop

end LNF.Reducible
