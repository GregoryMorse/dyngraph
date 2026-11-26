module

public import LNF.Reducible.CollectAttemptTrace
public import LNF.Reducible.RepairBodyWork

public section

/-! Instrumentation of the literal candidate loop. Queries include seedless
visits. Attempts retain completed bodies and the last failed popped prefix.
They are accounting records, not committed overlay records on failure. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def repairAttemptTrace (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) : (candidates : List V) → (overlay : Overlay V) →
      ProperEffective I.jungle headers overlay →
        List V × List (Option V × List V) × Option (Overlay V)
  | [], overlay, _ => ([], [], some overlay)
  | head :: rest, overlay, proper =>
    if I.vertices.any (repairSeeds I headers overlay proper head) then
      let collection := dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)
      let popped := (collectAttemptTrace collection).1
      match collected : collectValidate collection with
      | none => ([head], [(some head, popped)], none)
      | some body =>
        let tail := repairAttemptTrace I registered headers rest (writeBody overlay head body)
          (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
        (head :: tail.1, (some head, popped) :: tail.2.1, tail.2.2)
    else
      let tail := repairAttemptTrace I registered headers rest overlay proper
      (head :: tail.1, tail.2.1, tail.2.2)

theorem repairAttemptTrace_result (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairAttemptTrace I registered headers candidates overlay proper).2.2 =
      repairStages I registered headers candidates overlay proper := by
  induction candidates generalizing overlay with
  | nil => rfl
  | cons head rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · simp only [if_pos seeded]
      split
      · rename_i failed
        exact (repairStages_rejected I registered headers head rest overlay proper seeded failed).symm
      · rename_i body collected
        rw [repairStages_collected I registered headers head rest overlay proper seeded body collected]
        exact ih _ _
    · simp only [if_neg seeded]
      simpa only [repairStages, if_neg seeded] using ih overlay proper

/-- The actual queried sequence stops at rejection and keeps inter-phase repeats. -/
theorem repairAttemptTrace_queries_sublist (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (repairAttemptTrace I registered headers candidates overlay proper).1.Sublist candidates := by
  induction candidates generalizing overlay with
  | nil => exact List.Sublist.refl []
  | cons head rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · simp only [if_pos seeded]
      split
      · exact List.Sublist.cons_cons head (List.nil_sublist rest)
      · exact List.Sublist.cons_cons head (ih _ _)
    · simp only [if_neg seeded]
      exact List.Sublist.cons_cons head (ih overlay proper)

theorem repairAttemptTrace_heads_sublist_queries (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Sublist
      (repairAttemptTrace I registered headers candidates overlay proper).1 := by
  induction candidates generalizing overlay with
  | nil => exact List.Sublist.refl []
  | cons head rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · simp only [if_pos seeded]
      split
      · exact List.Sublist.refl [head]
      · simpa only [realRecordHeads, List.filterMap_cons] using List.Sublist.cons_cons head (ih _ _)
    · simp only [if_neg seeded]
      exact List.Sublist.cons head (ih overlay proper)

theorem dynamicCollectAttemptTrace_body_facts (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) :
    let collection := dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)
    (collectAttemptTrace collection).1.Nodup ∧
      ∀ node, node ∈ (collectAttemptTrace collection).1 → I.jungle.Anc head node ∧ head ≠ node := by
  dsimp only
  refine ⟨(collectAttemptTrace_single_pop _).1, ?_⟩
  intro node included
  have allowed := collectAttemptTrace_pops_allowed _ registered node included
  have excluded := collectAttemptTrace_pops_exclude_head _
    (repairSeeds_excludes_head I headers overlay proper head) node included
  have interval : intervalAncestor I.jungle head node := of_decide_eq_true allowed
  exact ⟨(ancestor_iff_interval I.jungle head node).mpr interval, Ne.symm excluded⟩

theorem repairAttemptTrace_body_facts (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∀ head body, (some head, body) ∈ (repairAttemptTrace I registered headers candidates overlay proper).2.1 →
      body.Nodup ∧ ∀ node, node ∈ body → I.jungle.Anc head node ∧ head ≠ node := by
  induction candidates generalizing overlay with
  | nil => intro head body recorded; exact False.elim (List.not_mem_nil recorded)
  | cons queried rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper queried) = true
    · simp only [if_pos seeded]
      split
      · intro head body recorded
        have same := List.mem_singleton.mp recorded
        have first : head = queried := Option.some.inj (congrArg Prod.fst same)
        have second : body = _ := congrArg Prod.snd same
        subst head
        rw [second]
        exact dynamicCollectAttemptTrace_body_facts I registered headers overlay proper queried
      · intro head body recorded
        rcases List.mem_cons.mp recorded with same | later
        · have first : head = queried := Option.some.inj (congrArg Prod.fst same)
          have second : body = _ := congrArg Prod.snd same
          subst head
          rw [second]
          exact dynamicCollectAttemptTrace_body_facts I registered headers overlay proper queried
        · exact ih _ _ head body later
    · simp only [if_neg seeded]
      exact ih overlay proper

/-- On success the accounting bodies are exactly the committed new records.
On rejection the last accounting body is a partial attempt, never a write. -/
theorem repairAttemptTrace_success_records (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    overlay.records ++ (repairAttemptTrace I registered headers candidates overlay proper).2.1 = result.records := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact List.append_nil _
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have continued : repairStages I registered headers rest (writeBody overlay head body)
            (dynamic_collect_preserves_proper I registered headers overlay proper head collected) = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        have tail := ih _ _ continued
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
          simpa only [body_write_record, List.append_assoc, List.singleton_append] using tail
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      rw [repairAttemptTrace]
      simpa only [if_neg seeded] using ih overlay proper continued

end LNF.Reducible
