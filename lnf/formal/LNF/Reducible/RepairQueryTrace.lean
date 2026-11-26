module

public import LNF.Reducible.RepairAttemptWork
public import LNF.Reducible.LocalCollection

public section

/-! One ACCOUNTING row for every actual query occurrence, including
seedless empty bodies and the last failed collector prefix. Rows do not
write overlays. Successful bodies are actual validated structural closures;
failed rows retain partial pop accounting, not a silently substituted final
structural body. The source candidate sequence is never deduplicated. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def repairQueryTrace (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) : (candidates : List V) → (overlay : Overlay V) →
      ProperEffective I.jungle headers overlay → List (Option V × List V) × Option (Overlay V)
  | [], overlay, _ => ([], some overlay)
  | head :: rest, overlay, proper =>
    if I.vertices.any (repairSeeds I headers overlay proper head) then
      let collection := dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)
      let popped := (collectAttemptTrace collection).1
      match collected : collectValidate collection with
      | none => ([(some head, popped)], none)
      | some body =>
        let tail := repairQueryTrace I registered headers rest (writeBody overlay head body)
          (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
        ((some head, popped) :: tail.1, tail.2)
    else
      let tail := repairQueryTrace I registered headers rest overlay proper
      ((some head, []) :: tail.1, tail.2)

/-- An actual seedless visit has an EMPTY body row and continues with the
literal same overlay. That row is accounting, not a committed capture. -/
theorem repairQueryTrace_seedless (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seedless : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    repairQueryTrace I registered headers (head :: rest) overlay proper =
      ((some head, []) :: (repairQueryTrace I registered headers rest overlay proper).1,
        (repairQueryTrace I registered headers rest overlay proper).2) := by
  rw [repairQueryTrace, if_neg seedless]

/-- A passed query row is its ACTUAL validated body, which existing
collected_body_exact characterizes structurally by PredClosure. No frozen
per-header body is reused at other occurrences of the same raw header. -/
theorem repairQueryTrace_collected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true) (body : List V)
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    let nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
    repairQueryTrace I registered headers (head :: rest) overlay proper =
      ((some head, body) :: (repairQueryTrace I registered headers rest (writeBody overlay head body) nextProper).1,
        (repairQueryTrace I registered headers rest (writeBody overlay head body) nextProper).2) := by
  dsimp only
  rw [repairQueryTrace]
  simp only [if_pos seeded]
  split
  · rename_i failed
    rw [collected] at failed
    contradiction
  · rename_i other otherCollected
    have same := Option.some.inj (otherCollected.symm.trans collected)
    subst other
    rw [collectAttemptTrace_success_pops _ collected]

/-- Rejection preserves the last query's actual partial body row and
stops before every remaining candidate. It commits no body write. -/
theorem repairQueryTrace_rejected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
    (rejected : collectValidate (repairCollection I headers overlay proper head) = none) :
    repairQueryTrace I registered headers (head :: rest) overlay proper =
      ([(some head, (collectAttemptTrace (repairCollection I headers overlay proper head)).1)], none) := by
  rw [repairQueryTrace]
  simp only [if_pos seeded]
  split
  · rfl
  · rename_i body collected
    rw [rejected] at collected
    contradiction

private theorem attempt_trace_seedless (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seedless : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    repairAttemptTrace I registered headers (head :: rest) overlay proper =
      (head :: (repairAttemptTrace I registered headers rest overlay proper).1,
        (repairAttemptTrace I registered headers rest overlay proper).2.1,
        (repairAttemptTrace I registered headers rest overlay proper).2.2) := by
  rw [repairAttemptTrace, if_neg seedless]

private theorem attempt_trace_rejected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
    (rejected : collectValidate (repairCollection I headers overlay proper head) = none) :
    repairAttemptTrace I registered headers (head :: rest) overlay proper =
      ([head], [(some head, (collectAttemptTrace (repairCollection I headers overlay proper head)).1)], none) := by
  rw [repairAttemptTrace]
  simp only [if_pos seeded]
  split
  · rfl
  · rename_i body collected
    rw [rejected] at collected
    contradiction

private theorem attempt_trace_collected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true) (body : List V)
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    let nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
    repairAttemptTrace I registered headers (head :: rest) overlay proper =
      (head :: (repairAttemptTrace I registered headers rest (writeBody overlay head body) nextProper).1,
        (some head, body) :: (repairAttemptTrace I registered headers rest (writeBody overlay head body) nextProper).2.1,
        (repairAttemptTrace I registered headers rest (writeBody overlay head body) nextProper).2.2) := by
  dsimp only
  rw [repairAttemptTrace]
  simp only [if_pos seeded]
  split
  · rename_i failed
    rw [collected] at failed
    contradiction
  · rename_i other otherCollected
    have same := Option.some.inj (otherCollected.symm.trans collected)
    subst other
    rw [collectAttemptTrace_success_pops _ collected]

private theorem query_trace_bridge (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairQueryTrace I registered headers candidates overlay proper).2 =
      (repairAttemptTrace I registered headers candidates overlay proper).2.2 ∧
    realRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 =
      (repairAttemptTrace I registered headers candidates overlay proper).1 ∧
    (∀ node, memberRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 node =
      memberRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1 node) ∧
    (∀ weight : V → Nat, closureRecordWork weight (repairQueryTrace I registered headers candidates overlay proper).1 =
      closureRecordWork weight (repairAttemptTrace I registered headers candidates overlay proper).2.1) ∧
    (repairQueryTrace I registered headers candidates overlay proper).1.length =
      (repairAttemptTrace I registered headers candidates overlay proper).1.length := by
  induction candidates generalizing overlay with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairQueryTrace_rejected I registered headers head rest overlay proper seeded collected,
          attempt_trace_rejected I registered headers head rest overlay proper seeded collected]
        exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩
      | some body =>
        rw [repairQueryTrace_collected I registered headers head rest overlay proper seeded body collected,
          attempt_trace_collected I registered headers head rest overlay proper seeded body collected]
        let nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        obtain ⟨result, heads, members, work, count⟩ := ih (writeBody overlay head body) nextProper
        refine ⟨result, ?_, ?_, ?_, ?_⟩
        · exact congrArg (List.cons head) heads
        · intro node
          by_cases included : node ∈ body
          · simpa only [memberRecordHeads, List.filterMap_cons, if_pos included] using congrArg (List.cons head) (members node)
          · simpa only [memberRecordHeads, List.filterMap_cons, if_neg included] using members node
        · intro weight
          exact congrArg (fun total => vertexWeightSum weight body + total) (work weight)
        · exact congrArg Nat.succ count
    · rw [repairQueryTrace_seedless I registered headers head rest overlay proper seeded,
        attempt_trace_seedless I registered headers head rest overlay proper seeded]
      obtain ⟨result, heads, members, work, count⟩ := ih overlay proper
      refine ⟨result, ?_, ?_, ?_, ?_⟩
      · exact congrArg (List.cons head) heads
      · intro node
        simpa only [memberRecordHeads, List.filterMap_cons, List.mem_nil_iff, if_false] using members node
      · intro weight
        simpa only [closureRecordWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.zero_add] using work weight
      · exact congrArg Nat.succ count

theorem repairQueryTrace_result (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairQueryTrace I registered headers candidates overlay proper).2 = repairStages I registered headers candidates overlay proper :=
  (query_trace_bridge I registered headers candidates overlay proper).1.trans
    (repairAttemptTrace_result I registered headers candidates overlay proper)

theorem repairQueryTrace_heads (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    realRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 =
      (repairAttemptTrace I registered headers candidates overlay proper).1 :=
  (query_trace_bridge I registered headers candidates overlay proper).2.1

theorem repairQueryTrace_member_heads (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (node : V) :
    memberRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 node =
      memberRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1 node :=
  (query_trace_bridge I registered headers candidates overlay proper).2.2.1 node

theorem repairQueryTrace_body_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (weight : V → Nat) :
    closureRecordWork weight (repairQueryTrace I registered headers candidates overlay proper).1 =
      closureRecordWork weight (repairAttemptTrace I registered headers candidates overlay proper).2.1 :=
  (query_trace_bridge I registered headers candidates overlay proper).2.2.2.1 weight

theorem repairQueryTrace_row_count (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairQueryTrace I registered headers candidates overlay proper).1.length =
      (repairAttemptTrace I registered headers candidates overlay proper).1.length :=
  (query_trace_bridge I registered headers candidates overlay proper).2.2.2.2

/-- Queried rows correspond to the EXACT leading candidate occurrences;
the unvisited suffix remains explicit on rejection. This is stronger than
set containment or Sublist and never removes a repeated raw header. -/
theorem repairQueryTrace_candidate_prefix (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    ∃ remaining, realRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 ++ remaining = candidates := by
  induction candidates generalizing overlay with
  | nil => exact ⟨[], rfl⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairQueryTrace_rejected I registered headers head rest overlay proper seeded collected]
        exact ⟨rest, rfl⟩
      | some body =>
        rw [repairQueryTrace_collected I registered headers head rest overlay proper seeded body collected]
        obtain ⟨remaining, exactPrefix⟩ := ih (writeBody overlay head body)
          (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
        refine ⟨remaining, ?_⟩
        simpa only [realRecordHeads, List.filterMap_cons, List.cons_append] using congrArg (List.cons head) exactPrefix
    · rw [repairQueryTrace_seedless I registered headers head rest overlay proper seeded]
      obtain ⟨remaining, exactPrefix⟩ := ih overlay proper
      refine ⟨remaining, ?_⟩
      simpa only [realRecordHeads, List.filterMap_cons, List.cons_append] using congrArg (List.cons head) exactPrefix

end LNF.Reducible
