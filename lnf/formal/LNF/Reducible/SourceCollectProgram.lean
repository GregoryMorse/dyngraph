module

public import LNF.Reducible.SourceSeedPrimitive

public section

/-! Literal collector validation and incoming-slot helpers at a frozen
repair query. A visited-set representation preserves the actual source
short circuits. Events count named API/scalar/helper operations, including
calls and the first failing slot; physical hashing/runtime stays separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceCollectEvent (V : Type u) where
  | header : SourceHeaderEvent V → SourceCollectEvent V
  | seedSlot : V → SourceCollectEvent V
  | incomingSlot : V → SourceCollectEvent V
  | comparison : SourceCollectEvent V
  | negate : SourceCollectEvent V
  | continueSlot : SourceCollectEvent V
  | bodyContains : V → SourceCollectEvent V
  | worklistAdd : V → SourceCollectEvent V
  | assignLift : V → SourceCollectEvent V
  | rejectReturn : SourceCollectEvent V
  | seedStop : SourceCollectEvent V
  | incomingStop : SourceCollectEvent V
  | createBody : SourceCollectEvent V
  | copySeeds : SourceCollectEvent V
  | copySeed : V → SourceCollectEvent V
  | worklistLen : SourceCollectEvent V
  | worklistPop : V → SourceCollectEvent V
  | bodyAdd : V → SourceCollectEvent V
  | predRead : V → SourceCollectEvent V
  | bodySlot : V → SourceCollectEvent V
  | writeOverlay : V → SourceCollectEvent V
  | bodyStop : SourceCollectEvent V
  | makeRecord : SourceCollectEvent V
  | recordAppend : SourceCollectEvent V
  | returnBody : SourceCollectEvent V
  | collapseCall : SourceCollectEvent V

/-- Derive the physical body's membership from unvisited keys. This
representation is initialized and preserved by the literal pop relation. -/
@[expose] def SourceVisitedFrame (remaining visited : List V) : Prop :=
  ∀ key, key ∈ remaining ↔ key ∉ visited

omit [DecidableEq V] in
theorem sourceVisitedFrame_initial (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices) :
    SourceVisitedFrame I.vertices [] := by
  intro key
  simp [registered key]

theorem sourceVisitedFrame_pop (remaining visited : List V) (node : V)
    (frame : SourceVisitedFrame remaining visited) :
    SourceVisitedFrame (without remaining node) (node :: visited) := by
  intro key
  simp only [mem_without, List.mem_cons, not_or]
  rw [frame key]
  exact ⟨fun pair => ⟨pair.2, pair.1⟩, fun pair => ⟨pair.2, pair.1⟩⟩

@[expose] def sourceCollectSeedProgram (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) :
    List V → Bool × List (SourceCollectEvent V)
  | [] => (true, [.seedStop])
  | seed :: rest =>
    let ancestor := sourceAncestorProgram I.jungle (some head) seed
    let beforeEvents := [.seedSlot seed] ++ ancestor.2.map .header ++ [.negate]
    if ancestor.1 then
      let tail := sourceCollectSeedProgram I headers overlay proper head rest
      (tail.1, beforeEvents ++ tail.2)
    else (false, beforeEvents ++ [.rejectReturn])

theorem sourceCollectSeedProgram_value (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : List V) :
    (sourceCollectSeedProgram I headers overlay proper head seeds).1 =
      (sourceSeedScan (repairCollection I headers overlay proper head) seeds).2 := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    have value : (sourceAncestorProgram I.jungle (some head) seed).1 =
        (repairCollection I headers overlay proper head).allowed seed := by
      apply Bool.eq_iff_iff.mpr
      simpa only [dynamicCollection, decide_eq_true_eq, rootAwareAncestor] using
        sourceAncestorProgram_value I.jungle (some head) seed
    simp only [sourceCollectSeedProgram, sourceSeedScan, value]
    by_cases passes : (repairCollection I headers overlay proper head).allowed seed = true
    · simpa only [ite_eq_left passes] using ih
    · simp only [ite_eq_right passes]

theorem sourceCollectSeedProgram_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : List V) :
    (sourceCollectSeedProgram I headers overlay proper head seeds).2.length ≤
      1 + 15 * (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1.length := by
  induction seeds with
  | nil => simp [sourceCollectSeedProgram, sourceSeedScan]
  | cons seed rest ih =>
    have ancestor := sourceAncestorProgram_operations I.jungle (some head) seed
    have value : (sourceAncestorProgram I.jungle (some head) seed).1 =
        (repairCollection I headers overlay proper head).allowed seed := by
      apply Bool.eq_iff_iff.mpr
      simpa only [dynamicCollection, decide_eq_true_eq, rootAwareAncestor] using
        sourceAncestorProgram_value I.jungle (some head) seed
    simp only [sourceCollectSeedProgram, value, sourceSeedScan]
    by_cases passes : (repairCollection I headers overlay proper head).allowed seed = true
    · simp only [ite_eq_left passes, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · simp only [ite_eq_right passes, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega

@[expose] def sourceCollectQueueProgram (headers : V → Option V) (overlay : Overlay V) (head : V)
    (visited : List V) (key : V) : Bool × List (SourceCollectEvent V) :=
  if key = head then (false, [.comparison])
  else
    let beforeEvents := [.comparison] ++ (sourceEffTrace headers overlay key).map .header ++ [.comparison]
    if effectiveHeaders headers overlay.heads key = some head then (false, beforeEvents)
    else if key ∈ visited then (false, beforeEvents ++ [.bodyContains key, .negate])
    else (true, beforeEvents ++ [.bodyContains key, .negate, .worklistAdd key])

theorem sourceCollectQueueProgram_value (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (remaining visited : List V) (frame : SourceVisitedFrame remaining visited) (key : V) :
    (sourceCollectQueueProgram headers overlay head visited key).1 =
      enqueueAt (repairCollection I headers overlay proper head) remaining key := by
  apply Bool.eq_iff_iff.mpr
  rw [enqueueAt_iff]
  change _ ↔ key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head ∧ key ∈ remaining
  rw [frame key]
  by_cases same : key = head
  · simp [sourceCollectQueueProgram, same]
  · by_cases assigned : effectiveHeaders headers overlay.heads key = some head
    · simp [sourceCollectQueueProgram, same, assigned]
    · by_cases present : key ∈ visited <;> simp [sourceCollectQueueProgram, same, assigned, present]

theorem sourceCollectQueueProgram_work (headers : V → Option V) (overlay : Overlay V) (head : V)
    (visited : List V) (key : V) :
    (sourceCollectQueueProgram headers overlay head visited key).2.length ≤ 9 := by
  by_cases same : key = head
  · simp [sourceCollectQueueProgram, same]
  · by_cases assigned : effectiveHeaders headers overlay.heads key = some head
    · simp [sourceCollectQueueProgram, same, assigned, sourceEffTrace_operations]
    · by_cases present : key ∈ visited <;>
        simp [sourceCollectQueueProgram, same, assigned, present, sourceEffTrace_operations]

structure SourceIncomingSlot (V : Type u) where
  passed : Bool
  queued : Option V
  events : List (SourceCollectEvent V)

@[expose] def sourceCollectIncomingSlot (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (visited : List V) (source : V) : SourceIncomingSlot V :=
  if source = node then ⟨true, none, [.incomingSlot source, .comparison, .continueSlot]⟩
  else
    let back := sourceBackProgram I source node
    let beforeEvents := [.incomingSlot source, .comparison] ++ back.2.map .header
    if back.1 then ⟨true, none, beforeEvents ++ [.continueSlot]⟩
    else
      let lift := sourceHeaderProgram I.jungle headers overlay
        (properEffective_strict I.jungle headers overlay proper) source head
      let ancestor := sourceAncestorProgram I.jungle (some head) lift.1
      let before := beforeEvents ++ lift.2.map .header ++ [.assignLift lift.1] ++ ancestor.2.map .header ++ [.negate]
      if ancestor.1 then
        let queue := sourceCollectQueueProgram headers overlay head visited lift.1
        ⟨true, if queue.1 then some lift.1 else none, before ++ queue.2⟩
      else ⟨false, none, before ++ [.rejectReturn]⟩

theorem sourceCollectIncomingSlot_value (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (remaining visited : List V) (frame : SourceVisitedFrame remaining visited)
    (source : V) (edge : I.edge source node = true) :
    let collection := repairCollection I headers overlay proper head
    let slot := sourceCollectIncomingSlot I headers overlay proper head node visited source
    (slot.passed, slot.queued) =
      if rawCandidate collection source node then
        if collection.allowed (collection.lift source) then
          (true, if enqueueAt collection remaining (collection.lift source) then some (collection.lift source) else none)
        else (false, none)
      else (true, none) := by
  dsimp only
  by_cases same : source = node
  · simp [sourceCollectIncomingSlot, rawCandidate, same]
  · have back := sourceBackProgram_nonself I source node same
    have lift : (sourceHeaderProgram I.jungle headers overlay
        (properEffective_strict I.jungle headers overlay proper) source head).1 =
          repairQuery I headers overlay proper head source :=
      sourceHeaderProgram_value I.jungle headers overlay (properEffective_strict I.jungle headers overlay proper) source head
    have ancestor : (sourceAncestorProgram I.jungle (some head) (repairQuery I headers overlay proper head source)).1 =
        (repairCollection I headers overlay proper head).allowed (repairQuery I headers overlay proper head source) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [dynamicCollection, decide_eq_true_eq, rootAwareAncestor] using
        sourceAncestorProgram_value I.jungle (some head) (repairQuery I headers overlay proper head source)
    have queue := sourceCollectQueueProgram_value I headers overlay proper head remaining visited frame
      (repairQuery I headers overlay proper head source)
    simp only [sourceCollectIncomingSlot, ite_eq_right same, back, lift, ancestor, queue, rawCandidate,
      dynamicCollection, edge, Bool.true_and, decide_eq_true same]
    cases current : staticBack I source node with
    | true => simp
    | false =>
      by_cases allowed : intervalAncestor I.jungle head (repairQuery I headers overlay proper head source) <;>
        simp [allowed]

@[expose] def sourceCollectIncomingProgram (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (visited : List V) : List V → (List V × List V × Bool) × List (SourceCollectEvent V)
  | [] => (([], [], true), [.incomingStop])
  | source :: rest =>
    let slot := sourceCollectIncomingSlot I headers overlay proper head node visited source
    if slot.passed then
      let tail := sourceCollectIncomingProgram I headers overlay proper head node visited rest
      ((source :: tail.1.1, slot.queued.toList ++ tail.1.2.1, tail.1.2.2), slot.events ++ tail.2)
    else (([source], [], false), slot.events)

theorem sourceCollectIncomingProgram_value (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (remaining visited : List V) (frame : SourceVisitedFrame remaining visited)
    (sources : List V) (sound : ∀ source, source ∈ sources → I.edge source node = true) :
    (sourceCollectIncomingProgram I headers overlay proper head node visited sources).1 =
      incomingScan (repairCollection I headers overlay proper head) remaining node sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have slot := sourceCollectIncomingSlot_value I headers overlay proper head node remaining visited frame source
      (sound source List.mem_cons_self)
    have tail := ih (fun key present => sound key (List.mem_cons_of_mem source present))
    by_cases raw : rawCandidate (repairCollection I headers overlay proper head) source node = true
    · by_cases allowed : (repairCollection I headers overlay proper head).allowed ((repairCollection I headers overlay proper head).lift source) = true
      · simp only [ite_eq_left raw, ite_eq_left allowed] at slot
        have passed := congrArg Prod.fst slot
        dsimp only at passed
        have queued := congrArg Prod.snd slot
        dsimp only at queued
        simp only [sourceCollectIncomingProgram, passed, ite_true, tail,
          incomingScan, ite_eq_left raw, ite_eq_left allowed, queued]
        by_cases enqueue : enqueueAt (repairCollection I headers overlay proper head) remaining ((repairCollection I headers overlay proper head).lift source) = true <;>
          simp [enqueue]
      · simp only [ite_eq_left raw, ite_eq_right allowed] at slot
        have passed := congrArg Prod.fst slot
        dsimp only at passed
        simp only [sourceCollectIncomingProgram, passed, Bool.false_eq_true, ite_false,
          incomingScan, ite_eq_left raw, ite_eq_right allowed]
    · simp only [ite_eq_right raw] at slot
      have passed := congrArg Prod.fst slot
      dsimp only at passed
      have queued := congrArg Prod.snd slot
      dsimp only at queued
      simp only [sourceCollectIncomingProgram, passed, ite_true, queued, Option.toList_none,
        List.nil_append, tail, incomingScan, ite_eq_right raw]

omit [DecidableEq V] in
theorem sourceLiteralQueryWork_depth (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) : sourceLiteralQueryWork I headers overlay proper head source ≤
      25 * jungleDepth I.jungle I.vertices := by
  obtain ⟨steps, run, bound⟩ := overlay_findLoopHead_depth_bound I registered headers overlay proper source head
  have work := sourceHeaderProgram_operations I headers overlay proper source head
  rw [sourceQueryInspections_walk I headers overlay proper head source run] at work
  change sourceLiteralQueryWork I headers overlay proper head source ≤ _ at work
  exact Nat.le_trans work (Nat.mul_le_mul_left 25 bound)

theorem sourceCollectIncomingSlot_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (visited : List V) (source : V) :
    (sourceCollectIncomingSlot I headers overlay proper head node visited source).events.length ≤
      44 + 25 * jungleDepth I.jungle I.vertices := by
  have back := sourceBackProgram_operations I source node
  have lift := sourceLiteralQueryWork_depth I registered headers overlay proper head source
  have ancestor := sourceAncestorProgram_operations I.jungle (some head)
    (sourceHeaderProgram I.jungle headers overlay (properEffective_strict I.jungle headers overlay proper) source head).1
  have queue := sourceCollectQueueProgram_work headers overlay head visited
    (sourceHeaderProgram I.jungle headers overlay (properEffective_strict I.jungle headers overlay proper) source head).1
  by_cases same : source = node
  · simp only [sourceCollectIncomingSlot, ite_eq_left same, List.length_cons, List.length_nil]
    omega
  · simp only [sourceCollectIncomingSlot, ite_eq_right same]
    by_cases skipped : (sourceBackProgram I source node).1 = true
    · simp only [ite_eq_left skipped, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · simp only [ite_eq_right skipped]
      by_cases allowed : (sourceAncestorProgram I.jungle (some head)
          (sourceHeaderProgram I.jungle headers overlay (properEffective_strict I.jungle headers overlay proper) source head).1).1 = true
      · simp only [ite_eq_left allowed, List.length_append, List.length_map, List.length_cons, List.length_nil]
        simp only [sourceLiteralQueryWork] at lift
        omega
      · simp only [ite_eq_right allowed, List.length_append, List.length_map, List.length_cons, List.length_nil]
        simp only [sourceLiteralQueryWork] at lift
        omega

theorem sourceCollectIncomingProgram_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head node : V) (visited sources : List V) :
    (sourceCollectIncomingProgram I headers overlay proper head node visited sources).2.length ≤
      1 + (44 + 25 * jungleDepth I.jungle I.vertices) *
        (sourceCollectIncomingProgram I headers overlay proper head node visited sources).1.1.length := by
  induction sources with
  | nil => simp [sourceCollectIncomingProgram]
  | cons source rest ih =>
    have slot := sourceCollectIncomingSlot_work I registered headers overlay proper head node visited source
    by_cases passed : (sourceCollectIncomingSlot I headers overlay proper head node visited source).passed = true
    · simp only [sourceCollectIncomingProgram, ite_eq_left passed, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [sourceCollectIncomingProgram, ite_eq_right passed, List.length_cons, List.length_nil]
      omega

end LNF.Reducible
