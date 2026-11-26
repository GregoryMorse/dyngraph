module

public import LNF.Reducible.InsertionFixedQueryOrigins

public section

/-!
Every unchanged-edge entry, every inherited clearing family and every
recomputation candidate's current back sources survive the ENTIRE actual
recomputation phase. Derived frozen anchors are carried through all
strictly decreasing candidates. The separate shared walk remains explicit.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Primitive old R1/D1, current D1/D2/TREE/single insertion and HU derive
EVERY unchanged-edge entry and inherited clearing family after the ENTIRE
actual recomputation, and every processed current back source. Whole success
derives the real prefix/recompute/shared-walk runs. Frozen-query provenance
derives all subsequent capture anchors, not just the first suffix's.
The shared walk's later output is not claimed to have these global bounds. -/
theorem insertion_rehangStages_recompute_entries_back (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let walks := reattachmentCandidates current.jungle old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      repairStages current registered state.headers walks prepared preparedProper = some result ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers prepared.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) outer v) ∧
      (∀ head a, head ∈ recompute → current.edge a head = true → staticBack current a head = true →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) head a) := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let remaining := recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h)))
  let walks := reattachmentCandidates current.jungle old.vertices moved
  have certificate := insertion_rehangStages_prefix_capture_anchor old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu success
  dsimp only at certificate
  obtain ⟨middle, middleProper, executed, continued, rawAnchors⟩ := certificate
  have boundary := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at boundary
  obtain ⟨entryMiddle, _, entryExecuted, _, entries, kept, prefixBack, _⟩ := boundary
  have same : entryMiddle = middle := Option.some.inj (entryExecuted.symm.trans executed)
  subst entryMiddle
  have remainderRun : repairStages current registered state.headers (remaining ++ walks) middle middleProper = some result := continued
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    remaining walks middle middleProper remainderRun
  have ordering := recomputeCandidates_order current.jungle old.vertices moved affected oldUnique
  have tailOrdering : remaining.Pairwise (fun a b => current.jungle.pre (some b) < current.jungle.pre (some a)) :=
    ordering.sublist (List.dropWhile_sublist _)
  have bounded : ∀ head, head ∈ remaining → current.jungle.pre (some head) < current.jungle.pre (some source) + 1 := by
    intro head included
    exact Nat.lt_succ_of_le (decreasing_rank_dropWhile_bound current.jungle source recompute ordering head included)
  have anchors : FrozenNaturalAnchors current state.headers middle middleProper (current.jungle.pre (some source) + 1) := by
    intro head outer key bound before _ natural member
    exact rawAnchors head outer key (Nat.le_of_lt_succ bound) before member natural
  have stage := repairStages_descending_entry_members_except current valid source target registered state.headers remaining
    middle middleProper _ entries anchors tailOrdering bounded recomputed
  have processed := repairStages_descending_back_members_except current valid source target registered state.headers remaining
    middle middleProper _ entries anchors tailOrdering bounded recomputed
  have combined : repairStages current registered state.headers (first ++ remaining)
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected)
      (clearing_proper old.jungle current.jungle state.headers strict
        (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
        old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents) = some prepared := by
    rw [repairStages_append_some current registered state.headers first remaining _ _ executed]
    exact recomputed
  have partition : first ++ remaining = recompute := by
    change recompute.takeWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) ++
      recompute.dropWhile (fun h => decide (current.jungle.pre (some source) < current.jungle.pre (some h))) = recompute
    rw [List.takeWhile_append_dropWhile]
  rw [partition] at combined
  refine ⟨prepared, preparedProper, combined, walked, stage.1,
    fun outer v member => stage.2 outer v (kept outer v member), ?_⟩
  intro head a included edge back
  change head ∈ recompute at included
  rw [← partition] at included
  rcases List.mem_append.mp included with early | later
  · have afterSource := ((insertionRepairPrefix_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered oldUnique source head).mp early).2
    exact stage.2 head a (prefixBack a head edge back afterSource)
  · exact processed head a later edge back

/-- The literal returned repair payload DERIVES the same complete
recomputation certificate from its actual stage execution. The real shared
walk continuation and computed prepared map are outputs, not assumptions. -/
theorem insertion_rehangRepair_recompute_entries_back (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let walks := reattachmentCandidates current.jungle old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      repairStages current registered state.headers walks prepared preparedProper = some result.overlay ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers prepared.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) outer v) ∧
      (∀ head a, head ∈ recompute → current.edge a head = true → staticBack current a head = true →
        TransitiveMembers (effectiveHeaders state.headers prepared.heads) head a) := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_recompute_entries_back old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu executed

end LNF.Reducible
