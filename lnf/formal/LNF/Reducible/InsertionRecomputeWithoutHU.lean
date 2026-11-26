module

public import LNF.Reducible.InsertionDescendingOrigins
import LNF.Reducible.InsertionRecomputeEntries
import LNF.Reducible.InsertionAncestorWalkBase
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Bind the simultaneous decreasing-origin induction to the ACTUAL computed
recomputation. Whole first-repair success supplies every real component run.
Old-origin early-prefix frames and later-family frames derive the induction
base from primitive old R1 and current D1/D2/TREE/single insertion, without HU.
The separately restarting shared walk remains an explicit continuation.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- ALL accepting TREE cases derive complete unchanged-edge entries,
ALL initial-member retention, every recomputation back source, actual current
returns, real initial/processed provenance and EXACT moved families at the
ENTIRE actual recomputation output, WITHOUT current HU, a current oracle,
source-loop restrictions or supplied intermediate/output certificates.
The actual early-prefix OLD-origin frame supplies initial provenance;
actual later-family frames rewind already proved protected final families
to derive M lower coverage before the decreasing suffix. The real shared
walk continuation is output, not asserted globally correct here. -/
theorem insertion_rehangRepair_recompute_entries_origins_without_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let remaining := recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))
    let walks := reattachmentCandidates current.jungle old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      repairStages current registered state.headers walks prepared preparedProper = some result.overlay ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers prepared.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) outer v) ∧
      (∀ head a, head ∈ recompute → current.edge a head = true → staticBack current a head = true →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) head a) ∧
      OldReturnLinks current current state.headers prepared ∧
      RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
        (effectiveHeaders state.headers prepared.heads) (current.jungle.pre (some source) + 1) remaining.reverse ∧
      (∀ h, h ∈ moved → ∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) h v ↔
        NaturalMembers current h v) := by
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
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    region parents success
  have prefixFrame := insertion_rehangStages_prefix_earlier_frame old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single executed
  dsimp only at prefixFrame
  obtain ⟨middle, middleProper, prefixRun, suffixRun, _, earlierFrame⟩ := prefixFrame
  have boundary := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single executed
  dsimp only [InsertionPrefixCertificate] at boundary
  obtain ⟨entryMiddle, _, entryRun, _, entries, kept, _, _⟩ := boundary
  have sameMiddle : entryMiddle = middle := Option.some.inj (entryRun.symm.trans prefixRun)
  subst entryMiddle
  have continuation : repairStages current registered state.headers (remaining ++ walks) middle middleProper = some overlay := suffixRun
  have ordering := recomputeCandidates_order current.jungle old.vertices moved affected oldUnique
  have tailOrdering : remaining.Pairwise (fun a b => current.jungle.pre (some b) < current.jungle.pre (some a)) :=
    ordering.sublist (List.dropWhile_sublist _)
  have bounded : ∀ head, head ∈ remaining → current.jungle.pre (some head) ≤ current.jungle.pre (some source) := by
    intro head included
    exact decreasing_rank_dropWhile_bound current.jungle source recompute ordering head included
  have futureBound : ∀ head, head ∈ remaining ++ walks →
      current.jungle.pre (some head) ≤ current.jungle.pre (some source) := by
    intro head included
    rcases List.mem_append.mp included with inRemaining | inWalk
    · exact bounded head inRemaining
    · have headSource := (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
        source target adopted subtree head).mp inWalk
      exact ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have finalFamilies := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  rw [same] at finalFamilies
  have movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers middle.heads) h v := by
    intro h movedH v natural
    have targetLater := current.jungle.parent_strict target
    rw [adopted] at targetLater
    have movedLater := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
    have notAncestor : ¬ current.jungle.Anc h source := by
      intro reverse
      have above := ((ancestor_iff_interval current.jungle h source).mp reverse).1
      omega
    have earlier : ∀ query, query ∈ remaining ++ walks →
        current.jungle.pre (some query) < current.jungle.pre (some h) := by
      intro query included
      have before := futureBound query included
      omega
    have frame := repairStages_later_family_frame current registered state.headers h (remaining ++ walks) middle middleProper
      earlier continuation v
    exact frame.mpr ((finalFamilies h (Or.inr notAncestor) v).mpr natural)
  have origins : RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
      (effectiveHeaders state.headers middle.heads) (current.jungle.pre (some source) + 1) [] := by
    intro outer v bound member
    exact Or.inl ((earlierFrame outer v (Nat.le_of_lt_succ bound)).mpr member)
  have initialReturns := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  have middleReturns := deletion_repairStages_old_return_links current current valid registered state.headers first initial proper
    initialReturns (fun _ _ edge => edge) prefixRun
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    remaining walks middle middleProper continuation
  have emptyOutside : ∀ previous, previous ∈ ([] : List V) → previous ∉ moved := by simp
  have emptyLater : ∀ head, head ∈ remaining → ∀ previous, previous ∈ ([] : List V) →
      current.jungle.pre (some head) < current.jungle.pre (some previous) := by simp
  obtain ⟨preparedEntries, retained, preparedOrigins, preparedReturns, preparedMoved⟩ :=
    repairStages_descending_origins_without_hu old current oldValid valid oldRegistered oldUnique registered state forest
      moved source target adopted subtree parents (single_insertion_edge_superset old current source target single)
      remaining tailOrdering bounded [] middle middleProper middleReturns entries movedLower kept origins emptyOutside emptyLater recomputed
  have combined : repairStages current registered state.headers (first ++ remaining) initial proper = some prepared := by
    rw [repairStages_append_some current registered state.headers first remaining initial proper prefixRun]
    exact recomputed
  have partition : first ++ remaining = recompute := by
    change recompute.takeWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) ++
      recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) = recompute
    rw [List.takeWhile_append_dropWhile]
  rw [partition] at combined
  have backMembers := repairStages_decreasing_back_members current registered state.headers recompute initial proper ordering combined
  refine ⟨prepared, preparedProper, combined, ?_, preparedEntries,
    fun outer v member => retained outer v (kept outer v member), backMembers, preparedReturns, ?_, ?_⟩
  · rw [same]
    exact walked
  · simpa only [List.append_nil] using preparedOrigins
  · intro h movedH v
    exact ⟨fun member => transitive_members_natural_of_links current _ preparedReturns member, preparedMoved h movedH v⟩

/-- In the accepted computed-headed/OLD-nonancestor case, the ACTUAL
source restart now DERIVES its arriving entry boundary from the complete
NoHU recomputation theorem. Whole success supplies real recompute/source/rest
runs; source natural-family disjointness supplies its anchors. FULL
unchanged-edge entries and ALL computed-clearing members hold immediately
after that actual source singleton. No before/output certificate, current
HU or source-no-loop premise is supplied. Strict-ancestor rest remains open. -/
theorem insertion_rehangRepair_after_source_entries_without_hu (old current : CollapseInputs V)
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
        (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) := by
  dsimp only
  have certificate := insertion_rehangRepair_recompute_entries_origins_without_hu old current oldValid valid oldRegistered
    oldUnique registered state forest moved source target adopted subtree parents single success
  dsimp only at certificate
  obtain ⟨prepared, _, recomputed, _, entries, retained, _, _, _, _⟩ := certificate
  have sourceBase := insertion_rehangRepair_walk_base_after_source old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only at sourceBase
  obtain ⟨preparedFromBase, preparedProper, middle, middleProper, baseRecomputed, sourced, continued, _, _⟩ := sourceBase
  have same : preparedFromBase = prepared := Option.some.inj (baseRecomputed.symm.trans recomputed)
  subst preparedFromBase
  have step := insertion_headed_clearing_source_step_entry_members old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single notOldAncestor headed success state.headers
    prepared preparedProper entries sourced
  exact ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, continued, step.1,
    fun outer v member => step.2 outer v (retained outer v member)⟩

end LNF.Reducible
