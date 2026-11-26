module

public import LNF.Reducible.InsertionRecomputeWithoutHU
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-! Starting walk invariants from ACTUAL successful recomputation ALONE.
The early source-rank prefix derives later back coverage and moved natural
lower families by real unchanged-edge path closure. The bounded decreasing
suffix then derives the remaining entry/retention/return/origin invariants.
No accepted whole first repair, current HU or final-family rewind is used. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The SAME actual early prefix derives complete moved lower families
from its entries and later back coverage, independently of any future
source/recomputation/walk success. It also derives real old origins. -/
theorem insertion_early_run_invariants (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ middle, repairStages current registered state.headers first initial proper = some middle →
      NonbackEntriesExcept current (effectiveHeaders state.headers middle.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) ∧
      (∀ a head, current.edge a head = true → staticBack current a head = true →
        current.jungle.pre (some source) < current.jungle.pre (some head) →
          TransitiveMembers (effectiveHeaders state.headers middle.heads) head a) ∧
      OldReturnLinks current current state.headers middle ∧
      (∀ head, head ∈ moved → ∀ v, NaturalMembers current head v →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) head v) ∧
      RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
        (effectiveHeaders state.headers middle.heads) (current.jungle.pre (some source) + 1) [] := by
  dsimp only
  intro middle executed
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have initialEntries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state forest
    moved region parents source target single
  have safe := insertionRepairPrefix_safe old.jungle current.jungle state.headers strict state.types old.vertices moved
    oldRegistered oldUnique source
  have stage := repairStages_entry_members_except current valid source target registered state.headers first initial proper
    initialEntries safe executed
  have backs := insertion_prefix_back_members_after_source old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single middle executed
  have initialReturns := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  have middleReturns := deletion_repairStages_old_return_links current current valid registered state.headers first initial proper
    initialReturns (fun _ _ edge => edge) executed
  have initialOrigins : EarlierFamiliesOldOrigin current state state.headers initial source affected := by
    intro outer v _ member
    exact (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved region parents
      outer v).mp member
  have later : ∀ head, head ∈ first → current.jungle.pre (some source) < current.jungle.pre (some head) := by
    intro head included
    exact ((insertionRepairPrefix_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered oldUnique source head).mp included).2
  have oldOrigins := repairStages_earlier_old_origin old current oldValid valid oldRegistered oldUnique registered state forest
    state.headers first initial proper source target affected single initialOrigins initialReturns later executed
  refine ⟨stage.1, stage.2, backs, middleReturns, ?_, ?_⟩
  · intro head movedHead v natural
    have targetLater := current.jungle.parent_strict target
    rw [adopted] at targetLater
    have movedLater := ((ancestor_iff_interval current.jungle target head).mp ((subtree head).mp movedHead)).1
    have headLater : current.jungle.pre (some source) < current.jungle.pre (some head) := by omega
    exact ranked_entries_except_natural_lower current _ source target stage.1 backs headLater natural
  · intro outer v bounded member
    exact Or.inl ((maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
      region parents outer v).mpr (oldOrigins outer v (Nat.le_of_lt_succ bounded) member))

/-- The literal successful recomputation output supplies every BEFORE
walk invariant. Its subsequent source walk may REJECT; no whole-repair
acceptance, current HU, wanted moved family or whole-walk certificate
is supplied. All intermediates are obtained from the actual phase run. -/
theorem insertion_recompute_run_invariants (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let remaining := recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ prepared, repairStages current registered state.headers recompute initial proper = some prepared →
      ProperEffective current.jungle state.headers prepared ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers prepared.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) outer v) ∧
      (∀ head a, head ∈ recompute → current.edge a head = true → staticBack current a head = true →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) head a) ∧
      OldReturnLinks current current state.headers prepared ∧
      RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
        (effectiveHeaders state.headers prepared.heads) (current.jungle.pre (some source) + 1) remaining.reverse ∧
      (∀ head, head ∈ moved → ∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) head v ↔
        NaturalMembers current head v) := by
  dsimp only
  intro prepared executed
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let remaining := recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have partition : first ++ remaining = recompute := by
    change recompute.takeWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) ++
      recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) = recompute
    exact List.takeWhile_append_dropWhile
  have splitRun : repairStages current registered state.headers (first ++ remaining) initial proper = some prepared := by
    rw [partition]
    exact executed
  obtain ⟨middle, middleProper, prefixRun, remainderRun⟩ := repairStages_split_success current registered state.headers
    first remaining initial proper splitRun
  have early := insertion_early_run_invariants old current oldValid valid oldRegistered oldUnique registered state forest
    moved source target adopted subtree parents single middle prefixRun
  obtain ⟨entries, kept, _, middleReturns, movedLower, origins⟩ := early
  have ordering := recomputeCandidates_order current.jungle old.vertices moved affected oldUnique
  have tailOrdering : remaining.Pairwise (fun a b => current.jungle.pre (some b) < current.jungle.pre (some a)) :=
    ordering.sublist (List.dropWhile_sublist _)
  have bounded : ∀ head, head ∈ remaining → current.jungle.pre (some head) ≤ current.jungle.pre (some source) := by
    intro head included
    exact decreasing_rank_dropWhile_bound current.jungle source recompute ordering head included
  have emptyOutside : ∀ previous, previous ∈ ([] : List V) → previous ∉ moved := by simp
  have emptyLater : ∀ head, head ∈ remaining → ∀ previous, previous ∈ ([] : List V) →
      current.jungle.pre (some head) < current.jungle.pre (some previous) := by simp
  obtain ⟨preparedEntries, retained, preparedOrigins, preparedReturns, preparedMoved⟩ :=
    repairStages_descending_origins_without_hu old current oldValid valid oldRegistered oldUnique registered state forest
      moved source target adopted subtree parents (single_insertion_edge_superset old current source target single)
      remaining tailOrdering bounded [] middle middleProper middleReturns entries movedLower kept origins emptyOutside emptyLater remainderRun
  have preparedProper := (cleared_repairStages_overlay_invariant old current oldRegistered oldUnique registered state forest
    moved affected recompute region parents prepared executed).1
  have backMembers := repairStages_decreasing_back_members current registered state.headers recompute initial proper ordering executed
  refine ⟨preparedProper, preparedEntries, fun outer v member => retained outer v (kept outer v member), backMembers,
    preparedReturns, ?_, ?_⟩
  · simpa only [List.append_nil] using preparedOrigins
  · intro head movedHead v
    exact ⟨fun member => transitive_members_natural_of_links current _ preparedReturns member, preparedMoved head movedHead v⟩

end LNF.Reducible
