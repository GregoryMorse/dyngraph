module

public import LNF.Reducible.RepairQueryTrace
public import LNF.Reducible.StructuralRepairBody

public section

/-! One graph-defined envelope per literal chronological query. Raw candidate
repetitions and seedless empty rows remain. The final rejected envelope may
exceed observed work; it is determined by frozen admissible graph closure.
Only successful original collectors write the SAME next overlay. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def repairStructuralTrace (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) : (candidates : List V) → (overlay : Overlay V) →
      ProperEffective I.jungle headers overlay → List (Option V × List V) × Option (Overlay V)
  | [], overlay, _ => ([], some overlay)
  | head :: rest, overlay, proper =>
    if I.vertices.any (repairSeeds I headers overlay proper head) then
      let envelope := repairStructuralBody I headers overlay proper head
      match collected : collectValidate (repairCollection I headers overlay proper head) with
      | none => ([(some head, envelope)], none)
      | some body =>
        let tail := repairStructuralTrace I registered headers rest (writeBody overlay head body)
          (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
        ((some head, envelope) :: tail.1, tail.2)
    else
      let tail := repairStructuralTrace I registered headers rest overlay proper
      ((some head, []) :: tail.1, tail.2)

theorem repairStructuralTrace_seedless (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seedless : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    repairStructuralTrace I registered headers (head :: rest) overlay proper =
      ((some head, []) :: (repairStructuralTrace I registered headers rest overlay proper).1,
        (repairStructuralTrace I registered headers rest overlay proper).2) := by
  rw [repairStructuralTrace, if_neg seedless]

theorem repairStructuralTrace_collected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true) (body : List V)
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    let nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
    repairStructuralTrace I registered headers (head :: rest) overlay proper =
      ((some head, body) :: (repairStructuralTrace I registered headers rest (writeBody overlay head body) nextProper).1,
        (repairStructuralTrace I registered headers rest (writeBody overlay head body) nextProper).2) := by
  dsimp only
  rw [repairStructuralTrace]
  simp only [if_pos seeded]
  split
  · rename_i failed
    rw [collected] at failed
    contradiction
  · rename_i other otherCollected
    have same := Option.some.inj (otherCollected.symm.trans collected)
    subst other
    rw [← repairStructuralBody_success I registered headers overlay proper head collected]

theorem repairStructuralTrace_rejected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
    (rejected : collectValidate (repairCollection I headers overlay proper head) = none) :
    repairStructuralTrace I registered headers (head :: rest) overlay proper =
      ([(some head, repairStructuralBody I headers overlay proper head)], none) := by
  rw [repairStructuralTrace]
  simp only [if_pos seeded]
  split
  · rfl
  · rename_i body collected
    rw [rejected] at collected
    contradiction

private theorem structural_attempt_trace_seedless (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seedless : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    repairAttemptTrace I registered headers (head :: rest) overlay proper =
      (head :: (repairAttemptTrace I registered headers rest overlay proper).1,
        (repairAttemptTrace I registered headers rest overlay proper).2.1,
        (repairAttemptTrace I registered headers rest overlay proper).2.2) := by
  rw [repairAttemptTrace, if_neg seedless]

private theorem structural_attempt_trace_rejected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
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

private theorem structural_attempt_trace_collected (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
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

private theorem structural_trace_bridge (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairStructuralTrace I registered headers candidates overlay proper).2 =
      (repairQueryTrace I registered headers candidates overlay proper).2 ∧
    realRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 =
      realRecordHeads (repairQueryTrace I registered headers candidates overlay proper).1 ∧
    (∀ node, (memberRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 node).Sublist
      (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1)) ∧
    (∀ weight : V → Nat, closureRecordWork weight (repairQueryTrace I registered headers candidates overlay proper).1 ≤
      closureRecordWork weight (repairStructuralTrace I registered headers candidates overlay proper).1) ∧
    (repairStructuralTrace I registered headers candidates overlay proper).1.length =
      (repairQueryTrace I registered headers candidates overlay proper).1.length := by
  induction candidates generalizing overlay with
  | nil => exact ⟨rfl, rfl, fun _ => List.Sublist.refl [], fun _ => Nat.le_refl 0, rfl⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStructuralTrace_rejected I registered headers head rest overlay proper seeded collected,
          repairQueryTrace_rejected I registered headers head rest overlay proper seeded collected,
          structural_attempt_trace_rejected I registered headers head rest overlay proper seeded collected]
        refine ⟨rfl, rfl, ?_, ?_, rfl⟩
        · intro node
          by_cases included : node ∈ repairStructuralBody I headers overlay proper head
          · simp only [memberRecordHeads, realRecordHeads, List.filterMap_cons, List.filterMap_nil, if_pos included]
            exact List.Sublist.refl _
          · simp only [memberRecordHeads, realRecordHeads, List.filterMap_cons, List.filterMap_nil, if_neg included]
            exact List.nil_sublist _
        · intro weight
          simpa only [closureRecordWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using
            repairStructuralBody_weight_bound I registered headers overlay proper head weight
      | some body =>
        rw [repairStructuralTrace_collected I registered headers head rest overlay proper seeded body collected,
          repairQueryTrace_collected I registered headers head rest overlay proper seeded body collected,
          structural_attempt_trace_collected I registered headers head rest overlay proper seeded body collected]
        let nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        obtain ⟨result, heads, members, work, count⟩ := ih (writeBody overlay head body) nextProper
        refine ⟨result, ?_, ?_, ?_, ?_⟩
        · exact congrArg (List.cons head) heads
        · intro node
          by_cases included : node ∈ body
          · simpa only [memberRecordHeads, realRecordHeads, List.filterMap_cons, if_pos included] using
              List.Sublist.cons_cons head (members node)
          · simpa only [memberRecordHeads, realRecordHeads, List.filterMap_cons, if_neg included] using
              List.Sublist.cons head (members node)
        · intro weight
          exact Nat.add_le_add_left (work weight) (vertexWeightSum weight body)
        · exact congrArg Nat.succ count
    · rw [repairStructuralTrace_seedless I registered headers head rest overlay proper seeded,
        repairQueryTrace_seedless I registered headers head rest overlay proper seeded,
        structural_attempt_trace_seedless I registered headers head rest overlay proper seeded]
      obtain ⟨result, heads, members, work, count⟩ := ih overlay proper
      refine ⟨result, ?_, ?_, ?_, ?_⟩
      · exact congrArg (List.cons head) heads
      · intro node
        simpa only [memberRecordHeads, List.filterMap_cons, List.mem_nil_iff, if_false] using members node
      · intro weight
        simpa only [closureRecordWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.zero_add] using work weight
      · exact congrArg Nat.succ count

theorem repairStructuralTrace_result (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairStructuralTrace I registered headers candidates overlay proper).2 = repairStages I registered headers candidates overlay proper :=
  (structural_trace_bridge I registered headers candidates overlay proper).1.trans
    (repairQueryTrace_result I registered headers candidates overlay proper)

theorem repairStructuralTrace_heads (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    realRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 =
      (repairAttemptTrace I registered headers candidates overlay proper).1 :=
  (structural_trace_bridge I registered headers candidates overlay proper).2.1.trans
    (repairQueryTrace_heads I registered headers candidates overlay proper)

theorem repairStructuralTrace_member_heads_sublist (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (node : V) :
    (memberRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 node).Sublist
      (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1) :=
  (structural_trace_bridge I registered headers candidates overlay proper).2.2.1 node

theorem repairStructuralTrace_body_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (weight : V → Nat) :
    closureRecordWork weight (repairQueryTrace I registered headers candidates overlay proper).1 ≤
      closureRecordWork weight (repairStructuralTrace I registered headers candidates overlay proper).1 :=
  (structural_trace_bridge I registered headers candidates overlay proper).2.2.2.1 weight

theorem repairStructuralTrace_attempt_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (weight : V → Nat) :
    closureRecordWork weight (repairAttemptTrace I registered headers candidates overlay proper).2.1 ≤
      closureRecordWork weight (repairStructuralTrace I registered headers candidates overlay proper).1 := by
  rw [← repairQueryTrace_body_work I registered headers candidates overlay proper weight]
  exact repairStructuralTrace_body_work I registered headers candidates overlay proper weight

theorem repairStructuralTrace_row_count (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairStructuralTrace I registered headers candidates overlay proper).1.length =
      (repairAttemptTrace I registered headers candidates overlay proper).1.length :=
  (structural_trace_bridge I registered headers candidates overlay proper).2.2.2.2.trans
    (repairQueryTrace_row_count I registered headers candidates overlay proper)

theorem repairStructuralTrace_candidate_prefix (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    ∃ remaining, realRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 ++ remaining = candidates := by
  rw [(structural_trace_bridge I registered headers candidates overlay proper).2.1]
  exact repairQueryTrace_candidate_prefix I registered headers candidates overlay proper

/-- Every row is a graph closure at a real before-overlay, including
seedless empty rows and the rejected final query. -/
theorem repairStructuralTrace_row_graph (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (body : List V)
    (recorded : (some head, body) ∈ (repairStructuralTrace I registered headers candidates overlay proper).1) :
    ∃ before, ∃ beforeProper : ProperEffective I.jungle headers before,
      body = repairStructuralBody I headers before beforeProper head := by
  induction candidates generalizing overlay with
  | nil => exact False.elim (List.not_mem_nil recorded)
  | cons queried rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper queried) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper queried) with
      | none =>
        rw [repairStructuralTrace_rejected I registered headers queried rest overlay proper seeded collected] at recorded
        have first := List.mem_singleton.mp recorded
        have heads := Option.some.inj (congrArg Prod.fst first)
        have bodies := congrArg Prod.snd first
        subst head
        exact ⟨overlay, proper, bodies⟩
      | some captured =>
        rw [repairStructuralTrace_collected I registered headers queried rest overlay proper seeded captured collected] at recorded
        rcases List.mem_cons.mp recorded with first | later
        · have heads := Option.some.inj (congrArg Prod.fst first)
          have bodies := congrArg Prod.snd first
          subst head
          exact ⟨overlay, proper, bodies.trans (repairStructuralBody_success I registered headers overlay proper queried collected)⟩
        · exact ih (writeBody overlay queried captured)
            (dynamic_collect_preserves_proper I registered headers overlay proper queried collected) later
    · rw [repairStructuralTrace_seedless I registered headers queried rest overlay proper seeded] at recorded
      rcases List.mem_cons.mp recorded with first | later
      · have heads := Option.some.inj (congrArg Prod.fst first)
        have bodies := congrArg Prod.snd first
        subst head
        exact ⟨overlay, proper, bodies.trans (repairStructuralBody_seedless I registered headers overlay proper queried seeded).symm⟩
      · exact ih overlay proper later

theorem repairStructuralTrace_body_facts (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (body : List V)
    (recorded : (some head, body) ∈ (repairStructuralTrace I registered headers candidates overlay proper).1) :
    body.Nodup ∧ ∀ node, node ∈ body → I.jungle.Anc head node ∧ head ≠ node := by
  obtain ⟨before, beforeProper, same⟩ := repairStructuralTrace_row_graph I registered headers candidates overlay proper head body recorded
  rw [same]
  exact ⟨(structuralCollectBody_finite (repairCollection I headers before beforeProper head)).1,
    repairStructuralBody_proper_descendants I registered headers before beforeProper head⟩

end LNF.Reducible
