module

public import LNF.Reducible.InsertionRepeatedBackNoOp
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionAdoptedWalk
import LNF.Reducible.InsertionAncestorWalkBase
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
The actual post-source state retains every recomputation back source.
All initial repeated recomputation queries in the literal ancestor rest
therefore leave the whole overlay unchanged. The residual walk-only queries
remain a separate correctness obligation; no global phase ordering is assumed.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual source success preserves ALL prepared members, hence EVERY
recomputation back source, along with the global unchanged-edge entry boundary
and ALL computed-clearing retention. Every real intermediate run/map is
derived from whole first-repair success; there is no supplied saturation or
entry/output certificate and no current HU or no-source-loop premise. -/
theorem insertion_rehangRepair_after_source_recompute_back_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
        repairStages current registered state.headers recompute initial proper = some prepared ∧
        repairStages current registered state.headers [source] prepared preparedProper = some middle ∧
        repairStages current registered state.headers rest middle middleProper = some result.overlay ∧
        NonbackEntriesExcept current (effectiveHeaders state.headers middle.heads) source target ∧
        (∀ outer v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) ∧
        (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) ∧
        (∀ head, head ∈ recompute → ∀ raw, current.edge raw head = true → staticBack current raw head = true →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) head raw) := by
  dsimp only
  have certificate := insertion_rehangRepair_recompute_entries_origins_without_hu old current oldValid valid oldRegistered
    oldUnique registered state forest moved source target adopted subtree parents single success
  dsimp only at certificate
  obtain ⟨prepared, _, recomputed, _, entries, retained, recomputeBacks, _, _, _⟩ := certificate
  have sourceBase := insertion_rehangRepair_walk_base_after_source old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only at sourceBase
  obtain ⟨preparedFromBase, preparedProper, middle, middleProper, baseRecomputed, sourced, continued, _, _⟩ := sourceBase
  have same : preparedFromBase = prepared := Option.some.inj (baseRecomputed.symm.trans recomputed)
  subst preparedFromBase
  have step := insertion_headed_clearing_source_step_entry_members old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single notOldAncestor headed success state.headers
    prepared preparedProper entries sourced
  exact ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, continued, step.1, step.2,
    fun outer v member => step.2 outer v (retained outer v member),
    fun head included raw edge back => step.2 head raw (recomputeBacks head raw included edge back)⟩

/-- The WHOLE initial repeated-query prefix of the ACTUAL strict-ancestor
rest returns EXACTLY the same post-source overlay. The real residual run,
global unchanged-edge entries and ALL clearing retention are derived at
that boundary. This handles any number of initial repeat queries without
a whole-family-completeness, output-map or stage certificate. Later new
walk queries and later interleaved repeats remain separate obligations. -/
theorem insertion_rehangRepair_repeat_prefix_boundary (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
    let repeated := rest.takeWhile (fun h => decide (h ∈ recompute))
    let residual := rest.dropWhile (fun h => decide (h ∈ recompute))
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
        repairStages current registered state.headers recompute initial proper = some prepared ∧
        repairStages current registered state.headers [source] prepared preparedProper = some middle ∧
        repairStages current registered state.headers repeated middle middleProper = some middle ∧
        repairStages current registered state.headers residual middle middleProper = some result.overlay ∧
        NonbackEntriesExcept current (effectiveHeaders state.headers middle.heads) source target ∧
        (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) ∧
        (∀ head, head ∈ recompute → ∀ raw, current.edge raw head = true → staticBack current raw head = true →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) head raw) := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
  let repeated := rest.takeWhile (fun h => decide (h ∈ recompute))
  let residual := rest.dropWhile (fun h => decide (h ∈ recompute))
  have certificate := insertion_rehangRepair_after_source_recompute_back_members old current oldValid valid oldRegistered
    oldUnique registered state forest moved source target adopted subtree parents single notOldAncestor headed success
  dsimp only at certificate
  obtain ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, continued, entries, _, retained, backs⟩ := certificate
  have covered : ∀ head, head ∈ repeated → head ∈ recompute := by
    intro head included
    have selected := (List.all_eq_true.mp (List.all_takeWhile (l := rest) (p := fun h => decide (h ∈ recompute)))) head included
    exact of_decide_eq_true selected
  have noop : repairStages current registered state.headers repeated middle middleProper = some middle :=
    repairStages_all_back_members_noop current registered state.headers middle middleProper repeated
      (fun head included => backs head (covered head included))
  have partition : repeated ++ residual = rest := List.takeWhile_append_dropWhile
  have residualRun : repairStages current registered state.headers residual middle middleProper = some result.overlay := by
    have total : repairStages current registered state.headers (repeated ++ residual) middle middleProper = some result.overlay := by
      rw [partition]
      exact continued
    rw [repairStages_append_some current registered state.headers repeated residual middle middleProper noop] at total
    exact total
  exact ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, noop, residualRun, entries, retained, backs⟩

/-- A surviving ACTUAL clearing target header forces a STRICT source
ancestor OUTSIDE recomputation in the real residual walk. Its unaffected
clearing origin excludes A, parent ranks exclude M, and actual accepted
source-target natural exclusion prevents it from being source. Thus the
complementary case's residual is NECESSARILY nonempty: treating the whole
walk as repeated recomputation queries would be an invalid completion route.
No current HU or supplied residual/wanted-map certificate is used. -/
theorem insertion_headed_clearing_forces_walk_only_residual (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
    let residual := rest.dropWhile (fun h => decide (h ∈ recompute))
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∃ outer, effectiveHeaders state.headers initial.heads target = some outer ∧
      outer ∈ residual ∧ outer ∉ recompute := by
  dsimp only at headed ⊢
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
  let repeated := rest.takeWhile (fun h => decide (h ∈ recompute))
  let residual := rest.dropWhile (fun h => decide (h ∈ recompute))
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have noSourceNatural := insertion_headed_clearing_source_target_not_natural old current oldValid valid oldRegistered
    oldUnique registered state forest moved source target adopted subtree parents single notOldAncestor headed success
  obtain ⟨outer, link⟩ := headed
  have member : TransitiveMembers (effectiveHeaders state.headers initial.heads) outer target :=
    TransitiveMembers.direct link
  have returned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  dsimp only at returned
  have natural := transitive_members_natural_of_links current _ returned member
  have outerSource := real_tree_proper_ancestor_parent current.jungle adopted natural.2.1 (Ne.symm natural.1)
  have different : outer ≠ source := by
    intro same
    exact noSourceNatural (same ▸ natural)
  have outsideMoved := insertion_bounded_query_outside_moved current.jungle moved source target outer adopted subtree
    ((ancestor_iff_interval current.jungle outer source).mp outerSource).1
  have origin := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
    region parents outer target).mp member
  have outsideRecompute : outer ∉ recompute := by
    intro included
    rcases (recomputeCandidates_mem current.jungle old.vertices moved affected oldRegistered outer).mp included with movedOuter | affectedOuter
    · exact outsideMoved movedOuter
    · exact origin.1 affectedOuter
  have walksEq : reattachmentCandidates current.jungle old.vertices moved = source :: rest := by
    rw [reattachmentCandidates, insertion_reattachment_parents_single current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree]
    simp only [sharedAncestorWalks, List.append_nil]
    exact freshAncestors_step current.jungle source [] (by simp)
  have inWalk := (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
    source target adopted subtree outer).mpr outerSource
  rw [walksEq] at inWalk
  have inRest : outer ∈ rest := (List.mem_cons.mp inWalk).resolve_left different
  have partition : repeated ++ residual = rest := List.takeWhile_append_dropWhile
  have inPartition : outer ∈ repeated ++ residual := by rw [partition]; exact inRest
  have inResidual : outer ∈ residual := by
    rcases List.mem_append.mp inPartition with inRepeated | remaining
    · have selected := (List.all_eq_true.mp (List.all_takeWhile (l := rest) (p := fun h => decide (h ∈ recompute)))) outer inRepeated
      exact False.elim (outsideRecompute (of_decide_eq_true selected))
    · exact remaining
  exact ⟨outer, link, inResidual, outsideRecompute⟩

end LNF.Reducible
