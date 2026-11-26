module

public import LNF.Reducible.InsertionAdoptedWalk

public section

/-!
The whole actual recomputation phase preserves source completeness in the
no-source-loop case. The actual shared walk is derived to start at source;
its real lifted seed guard is empty there, so that stage is a literal no-op.
Full earlier/enclosing-family reconstruction and caller invariants remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Source is absent from the ACTUAL recomputation candidate list in the
no-source-loop case. Both moved and affected alternatives are derived false. -/
theorem insertion_no_source_loop_source_not_recomputed (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (source target : V)
    (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) :
    source ∉ recomputeCandidates current.jungle old.vertices moved
      (affectedSet old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) := by
  intro included
  rcases (recomputeCandidates_mem current.jungle old.vertices moved _ oldRegistered source).mp included with movedSource | affectedSource
  · exact (insertion_no_source_loop_return_outside current valid moved source target adopted subtree noSourceLoop
      (v := source) Reach.refl) movedSource
  · exact (insertion_no_source_loop_source_unaffected old current oldValid valid oldRegistered oldUnique state forest
      moved source target adopted subtree parents single noSourceLoop) affectedSource

/-- Every remaining RECOMPUTATION candidate is STRICTLY earlier than
source in this case. The actual later prefix contains all larger ranks;
source's absence and rank injectivity exclude the equality case. The later
shared-walk phase is not asserted to continue this decreasing list. -/
theorem insertion_no_source_loop_recompute_suffix_earlier (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (source target : V)
    (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    ∀ head, head ∈ recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) →
      current.jungle.pre (some head) < current.jungle.pre (some source) := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  intro head included
  have bound := decreasing_rank_dropWhile_bound current.jungle source recompute
    (recomputeCandidates_order current.jungle old.vertices moved affected oldUnique) head included
  have selected : head ∈ recompute := by
    have embedded := List.mem_append_right
      (recompute.takeWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))) included
    rw [List.takeWhile_append_dropWhile] at embedded
    exact embedded
  have outside := insertion_no_source_loop_source_not_recomputed old current oldValid valid oldRegistered oldUnique
    state forest moved source target adopted subtree parents single noSourceLoop
  have distinct : current.jungle.pre (some head) ≠ current.jungle.pre (some source) := by
    intro equal
    have same := Option.some.inj (current.jungle.pre_injective _ _ equal)
    exact outside (same ▸ selected)
  omega

/-- ANY actual successful whole rehangStages execution in the
no-source-loop case derives the ENTIRE recomputation run and the literal
source-first shared walk. Source and all later natural families stay complete
at that actual phase boundary. Every real source seed is already headed, so
the source stage leaves the whole overlay and following Option program
unchanged; the actual tail success is derived from whole success.
No current HU/oracle, prepared map or component success is input. -/
theorem insertion_no_source_loop_rehangStages_recompute_source_noop (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (source target : V)
    (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    let walkTail := freshAncestors current.jungle (current.jungle.parent source) [source]
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      reattachmentCandidates current.jungle old.vertices moved = source :: walkTail ∧
      repairStages current registered state.headers (source :: walkTail) prepared preparedProper = some result ∧
      repairStages current registered state.headers walkTail prepared preparedProper = some result ∧
      (∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers prepared.heads) source ∧
      repairStages current registered state.headers [source] prepared preparedProper = some prepared := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let remaining := recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))
  let walks := reattachmentCandidates current.jungle old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  let walkTail := freshAncestors current.jungle (current.jungle.parent source) [source]
  have certificate := insertion_no_source_loop_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop success
  dsimp only at certificate
  obtain ⟨middle, middleProper, executed, continued, sourceExact, laterExact, _, _⟩ := certificate
  have remainingRun : repairStages current registered state.headers (remaining ++ walks) middle middleProper = some result := continued
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    remaining walks middle middleProper remainingRun
  have combined : repairStages current registered state.headers (first ++ remaining) initial proper = some prepared := by
    rw [repairStages_append_some current registered state.headers first remaining initial proper executed]
    exact recomputed
  have recomputeRun : repairStages current registered state.headers recompute initial proper = some prepared := by
    have partition : first ++ remaining = recompute := by
      change recompute.takeWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) ++
        recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) = recompute
      rw [List.takeWhile_append_dropWhile]
    rw [partition] at combined
    exact combined
  have earlier := insertion_no_source_loop_recompute_suffix_earlier old current oldValid valid oldRegistered oldUnique
    state forest moved source target adopted subtree parents single noSourceLoop
  dsimp only at earlier
  have sourceFrame := repairStages_later_family_frame current registered state.headers source remaining middle middleProper earlier recomputed
  have finalSource : ∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) source v ↔ NaturalMembers current source v :=
    fun v => (sourceFrame v).symm.trans (sourceExact v)
  have finalLater : LaterFamiliesExact current (effectiveHeaders state.headers prepared.heads) source := by
    intro inner v afterSource
    have frame := repairStages_later_family_frame current registered state.headers inner remaining middle middleProper
      (fun head included => Nat.lt_trans (earlier head included) afterSource) recomputed
    exact (frame v).symm.trans (laterExact inner v afterSource)
  have walkShape := insertion_reattachment_candidates_source_first current.jungle old.vertices moved oldRegistered oldUnique
    source target adopted subtree
  have sourceRun : repairStages current registered state.headers (source :: walkTail) prepared preparedProper = some result := by
    rw [← walkShape]
    exact walked
  have lower := fun v natural => (finalSource v).mpr natural
  have skipped := repairStages_complete_family_noop current registered state.headers prepared preparedProper source lower walkTail
  have tailRun := sourceRun
  rw [skipped] at tailRun
  have singletonRun : repairStages current registered state.headers [source] prepared preparedProper = some prepared :=
    repairStages_complete_family_noop current registered state.headers prepared preparedProper source lower []
  exact ⟨prepared, preparedProper, recomputeRun, walkShape, sourceRun, tailRun, finalSource, finalLater, singletonRun⟩

/-- The ACTUAL returned repair payload derives the same complete
recomputation phase, source-first walk and literal skipped source stage.
The real phase runs and prepared state remain outputs of whole success. -/
theorem insertion_no_source_loop_rehangRepair_recompute_source_noop (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (source target : V)
    (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    let walkTail := freshAncestors current.jungle (current.jungle.parent source) [source]
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      reattachmentCandidates current.jungle old.vertices moved = source :: walkTail ∧
      repairStages current registered state.headers (source :: walkTail) prepared preparedProper = some result.overlay ∧
      repairStages current registered state.headers walkTail prepared preparedProper = some result.overlay ∧
      (∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers prepared.heads) source ∧
      repairStages current registered state.headers [source] prepared preparedProper = some prepared := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_no_source_loop_rehangStages_recompute_source_noop old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop executed

end LNF.Reducible
