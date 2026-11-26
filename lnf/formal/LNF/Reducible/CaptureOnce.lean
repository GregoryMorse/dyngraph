module

public import LNF.Reducible.RepairAttemptTrace
public import LNF.Reducible.InsertionRepeatedBackNoOp

public section

/-! Successful captures preserve own-back saturation at every previously
recorded header under the real nonback boundary. Consequently the literal
attempt trace has distinct headings, even across repeated candidate queries
and even when its last collector fails. No current forest oracle is used. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def RecordedBackMembers (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) : Prop :=
  ∀ head, head ∈ realRecordHeads overlay.records → ∀ source,
    I.edge source head = true → staticBack I source head = true →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head source

theorem recordedBackMembers_lift_only (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) :
    RecordedBackMembers I headers overlay := by
  intro head recorded
  rw [realRecordHeads_lift_only overlay.records liftOnly] at recorded
  exact False.elim (List.not_mem_nil recorded)

theorem repair_collect_recorded_back_members (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (covered : RecordedBackMembers I headers overlay) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    RecordedBackMembers I headers (writeBody overlay head body) := by
  intro outer recorded source edge back
  rw [realRecordHeads_writeBody] at recorded
  rcases List.mem_append.mp recorded with previous | newest
  · exact repair_collect_members_mono I valid registered headers overlay proper entries head collected
      outer source (covered outer previous source edge back)
  · have same := List.mem_singleton.mp newest
    subst outer
    exact repair_collect_back_members I registered headers overlay proper head collected source edge back

theorem repair_seeded_head_fresh (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (covered : RecordedBackMembers I headers overlay) (head : V)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true) :
    head ∉ realRecordHeads overlay.records := by
  intro recorded
  exact repairSeeds_empty_of_back_members I headers overlay proper head (covered head recorded) seeded

omit [DecidableEq V] in
private theorem append_fresh_head (heads : List V) (unique : heads.Nodup) (head : V)
    (fresh : head ∉ heads) : (heads ++ [head]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨unique, by simp, ?_⟩
  intro first member second singleton same
  have equal := List.mem_singleton.mp singleton
  have firstEq : first = head := same.trans equal
  exact fresh (firstEq ▸ member)

/-- Previously committed headings and all actual attempted headings are
jointly distinct. A final rejected prefix is still charged as an attempt. -/
theorem repairAttemptTrace_record_heads_nodup (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (covered : RecordedBackMembers I headers overlay)
    (unique : (realRecordHeads overlay.records).Nodup) :
    (realRecordHeads overlay.records ++
      realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Nodup := by
  induction candidates generalizing overlay with
  | nil => simpa only [repairAttemptTrace, realRecordHeads, List.filterMap_nil, List.append_nil] using unique
  | cons head rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · have fresh := repair_seeded_head_fresh I headers overlay proper covered head seeded
      have nextUnique := append_fresh_head _ unique head fresh
      simp only [if_pos seeded]
      split
      · simpa only [realRecordHeads, List.filterMap_cons, List.filterMap_nil] using nextUnique
      · rename_i body collected
        have nextEntries := repair_collect_nonback_entries I valid registered headers overlay proper entries head collected
        have nextCovered := repair_collect_recorded_back_members I valid registered headers overlay proper entries covered head collected
        have nextHeads : (realRecordHeads (writeBody overlay head body).records).Nodup := by
          rw [realRecordHeads_writeBody]
          exact nextUnique
        have tail := ih _ (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
          nextEntries nextCovered nextHeads
        rw [realRecordHeads_writeBody, List.append_assoc] at tail
        simpa only [List.singleton_append, realRecordHeads, List.filterMap_cons] using tail
    · simp only [if_neg seeded]
      exact ih overlay proper entries covered unique

/-- The source clearing pass has only NONE records. Under its derived
boundary, arbitrary candidate repetitions cannot repeat a body attempt. -/
theorem repairAttemptTrace_lift_only_heads_nodup (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) :
    (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Nodup := by
  have empty := realRecordHeads_lift_only overlay.records liftOnly
  have unique : (realRecordHeads overlay.records).Nodup := by rw [empty]; exact List.nodup_nil
  have joint := repairAttemptTrace_record_heads_nodup I valid registered headers candidates overlay proper
    entries (recordedBackMembers_lift_only I headers overlay liftOnly) unique
  simpa only [empty, List.nil_append] using joint

end LNF.Reducible
