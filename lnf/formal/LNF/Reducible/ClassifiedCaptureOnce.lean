module

public import LNF.Reducible.AttemptComposition
import LNF.Reducible.InsertionClassifiedWalk

public section

/-! The classified insertion source walk preserves recorded own-back
coverage after every actual completed collector. This proves global
attempt-heading uniqueness for ANY remaining walk order/repetitions,
including a final rejected prefix. Real BEFORE invariants are explicit;
operation callers must derive them, not hand in a wanted result forest. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual local capture retention propagates old recorded back coverage;
its own coverage is supplied by the literal validated collector branch. -/
theorem repair_collect_recorded_back_members_of_retention (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (covered : RecordedBackMembers I headers overlay) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (retained : ∀ outer node, TransitiveMembers (effectiveHeaders headers overlay.heads) outer node →
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer node) :
    RecordedBackMembers I headers (writeBody overlay head body) := by
  intro outer recorded source edge back
  rw [realRecordHeads_writeBody] at recorded
  rcases List.mem_append.mp recorded with old | latest
  · exact retained outer source (covered outer old source edge back)
  · have same := List.mem_singleton.mp latest
    subst outer
    exact repair_collect_back_members I registered headers overlay proper head collected source edge back

theorem insertion_classified_attempt_record_heads_nodup (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    (baseline : Overlay V)
    (baselineBack :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let recompute := recomputeCandidates current.jungle old.vertices moved affected
      ∀ h, h ∈ recompute → ∀ a, current.edge a h = true → staticBack current a h = true →
        TransitiveMembers (effectiveHeaders state.headers baseline.heads) h a)
    (candidates : List V) (sourceAncestors : ∀ head, head ∈ candidates → current.jungle.Anc head source)
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedBaseline : ∀ outer v, TransitiveMembers (effectiveHeaders state.headers baseline.heads) outer v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (covered : RecordedBackMembers current state.headers overlay)
    (unique : (realRecordHeads overlay.records).Nodup) :
    (realRecordHeads overlay.records ++
      realRecordHeads (repairAttemptTrace current registered state.headers candidates overlay proper).2.1).Nodup := by
  induction candidates generalizing overlay with
  | nil => simpa only [repairAttemptTrace, realRecordHeads, List.filterMap_nil, List.append_nil] using unique
  | cons head rest ih =>
    rw [repairAttemptTrace]
    by_cases seeded : current.vertices.any (repairSeeds current state.headers overlay proper head) = true
    · have fresh := repair_seeded_head_fresh current state.headers overlay proper covered head seeded
      have nextHeads : (realRecordHeads overlay.records ++ [head]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨unique, by simp, ?_⟩
        intro first member second singleton same
        have equal := same.trans (List.mem_singleton.mp singleton)
        exact fresh (equal ▸ member)
      simp only [if_pos seeded]
      split
      · simpa only [realRecordHeads, List.filterMap_cons, List.filterMap_nil] using nextHeads
      · rename_i body collected
        let nextProper := dynamic_collect_preserves_proper current registered state.headers overlay proper head collected
        have stepped : repairStages current registered state.headers [head] overlay proper = some (writeBody overlay head body) := by
          rw [repairStages_collected current registered state.headers head [] overlay proper seeded body collected]
          rfl
        obtain ⟨nextEntries, kept, nextReturned, nextMoved⟩ := insertion_walk_classified_step_entries_members old current
          oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single headed
          baseline baselineBack overlay proper returned entries movedLower retainedBaseline retainedInitial head
          (sourceAncestors head (List.mem_cons_self ..)) stepped
        have nextCovered := repair_collect_recorded_back_members_of_retention current registered state.headers overlay proper
          covered head collected kept
        have nextUnique : (realRecordHeads (writeBody overlay head body).records).Nodup := by
          rw [realRecordHeads_writeBody]
          exact nextHeads
        have tail := ih (sourceAncestors := fun query included => sourceAncestors query (List.mem_cons_of_mem head included))
          (overlay := writeBody overlay head body) (proper := nextProper) (returned := nextReturned) (entries := nextEntries)
          (movedLower := nextMoved)
          (retainedBaseline := fun outer node member => kept outer node (retainedBaseline outer node member))
          (retainedInitial := fun outer node member => kept outer node (retainedInitial outer node member)) nextCovered nextUnique
        rw [realRecordHeads_writeBody, List.append_assoc] at tail
        simpa only [List.singleton_append, realRecordHeads, List.filterMap_cons] using tail
    · simp only [if_neg seeded]
      exact ih (sourceAncestors := fun query included => sourceAncestors query (List.mem_cons_of_mem head included))
        (overlay := overlay) (proper := proper) (returned := returned) (entries := entries) (movedLower := movedLower)
        (retainedBaseline := retainedBaseline) (retainedInitial := retainedInitial) covered unique

end LNF.Reducible
