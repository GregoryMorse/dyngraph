module

public import LNF.Reducible.CaptureOnce

public section

/-! Literal attempt traces compose at an ACTUAL successful first phase.
Distinct candidate lists give distinct phase attempt headings; successful
NONE-only initial records bind those phase facts to the actual output.
These helpers retain candidate chronology and do not coalesce repetitions. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- Every attempted heading is an actual supplied candidate occurrence. -/
theorem repairAttemptTrace_heads_sublist_candidates (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Sublist candidates :=
  (repairAttemptTrace_heads_sublist_queries I registered headers candidates overlay proper).trans
    (repairAttemptTrace_queries_sublist I registered headers candidates overlay proper)

theorem repairAttemptTrace_heads_nodup_of_candidates_nodup (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (unique : candidates.Nodup) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Nodup :=
  unique.sublist (repairAttemptTrace_heads_sublist_candidates I registered headers candidates overlay proper)

/-- Phase instrumentation composes with the SAME actual repairStages
intermediate overlay. The second phase may fail; its last prefix is kept. -/
theorem repairAttemptTrace_append_records (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    {middle : Overlay V} (middleProper : ProperEffective I.jungle headers middle)
    (executed : repairStages I registered headers first overlay proper = some middle) :
    (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1 =
      (repairAttemptTrace I registered headers first overlay proper).2.1 ++
        (repairAttemptTrace I registered headers second middle middleProper).2.1 := by
  induction first generalizing overlay with
  | nil =>
    have same : overlay = middle := Option.some.inj executed
    subst middle
    rfl
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at executed
        contradiction
      | some body =>
        have continued : repairStages I registered headers rest (writeBody overlay head body)
            (dynamic_collect_preserves_proper I registered headers overlay proper head collected) = some middle := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at executed
        have tail := ih _ (dynamic_collect_preserves_proper I registered headers overlay proper head collected) continued
        rw [List.cons_append, repairAttemptTrace]
        simp only [if_pos seeded]
        split
        · rename_i failed
          rw [collected] at failed
          contradiction
        · rename_i other otherCollected
          have same := Option.some.inj (otherCollected.symm.trans collected)
          subst other
          rw [repairAttemptTrace]
          simp only [if_pos seeded]
          split
          · rename_i failed
            rw [collected] at failed
            contradiction
          · rename_i last lastCollected
            have same := Option.some.inj (lastCollected.symm.trans collected)
            subst last
            simpa only [List.cons_append] using congrArg (List.cons _) tail
    · have continued : repairStages I registered headers rest overlay proper = some middle := by
        simpa only [repairStages, if_neg seeded] using executed
      rw [List.cons_append, repairAttemptTrace]
      simp only [if_neg seeded]
      rw [repairAttemptTrace]
      simp only [if_neg seeded]
      exact ih overlay proper continued

/-- Initial clearing contributes no real headings, so completed phase
headings are EXACTLY the chronological attempt headings, not a body map. -/
theorem repairStages_lift_only_real_heads (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    realRecordHeads result.records = realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1 := by
  have bridge := congrArg realRecordHeads (repairAttemptTrace_success_records I registered headers candidates overlay proper success)
  rw [realRecordHeads_append, realRecordHeads_lift_only overlay.records liftOnly, List.nil_append] at bridge
  exact bridge.symm

theorem repairStages_lift_only_heads_nodup_of_candidates_nodup (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (unique : candidates.Nodup) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    (realRecordHeads result.records).Nodup := by
  rw [repairStages_lift_only_real_heads I registered headers candidates overlay proper liftOnly success]
  exact repairAttemptTrace_heads_nodup_of_candidates_nodup I registered headers candidates unique overlay proper

theorem repairStages_lift_only_real_heads_sublist (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    (realRecordHeads result.records).Sublist candidates := by
  rw [repairStages_lift_only_real_heads I registered headers candidates overlay proper liftOnly success]
  exact repairAttemptTrace_heads_sublist_candidates I registered headers candidates overlay proper

/-- Rejection in the first phase prevents EVERY second-phase query and
preserves the actual failed-prefix accounting records exactly. -/
theorem repairAttemptTrace_append_rejected_records (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (rejected : repairStages I registered headers first overlay proper = none) :
    (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1 =
      (repairAttemptTrace I registered headers first overlay proper).2.1 := by
  induction first generalizing overlay with
  | nil => simp only [repairStages] at rejected; contradiction
  | cons head rest ih =>
    rw [List.cons_append, repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · simp only [if_pos seeded]
      split
      · rename_i failed
        rw [repairAttemptTrace]
        simp only [if_pos seeded]
        split
        · rfl
        · rename_i body collected
          rw [failed] at collected
          contradiction
      · rename_i body collected
        have continued : repairStages I registered headers rest (writeBody overlay head body)
            (dynamic_collect_preserves_proper I registered headers overlay proper head collected) = none := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at rejected
        have tail := ih _ (dynamic_collect_preserves_proper I registered headers overlay proper head collected) continued
        rw [repairAttemptTrace]
        simp only [if_pos seeded]
        split
        · rename_i failed
          rw [collected] at failed
          contradiction
        · rename_i other otherCollected
          have same := Option.some.inj (otherCollected.symm.trans collected)
          subst other
          exact congrArg (List.cons _) tail
    · have continued : repairStages I registered headers rest overlay proper = none := by
        simpa only [repairStages, if_neg seeded] using rejected
      simp only [if_neg seeded]
      rw [repairAttemptTrace]
      simp only [if_neg seeded]
      exact ih overlay proper continued

theorem repairAttemptTrace_rejected_first_heads_nodup (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (unique : first.Nodup) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (rejected : repairStages I registered headers first overlay proper = none) :
    (realRecordHeads (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1).Nodup := by
  rw [repairAttemptTrace_append_rejected_records I registered headers first second overlay proper rejected]
  exact repairAttemptTrace_heads_nodup_of_candidates_nodup I registered headers first unique overlay proper

end LNF.Reducible
