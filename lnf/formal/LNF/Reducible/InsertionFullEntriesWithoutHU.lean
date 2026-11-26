module

import LNF.Reducible.InsertionClassifiedWalk
import LNF.Reducible.InsertionClearingEntryCases
public import LNF.Reducible.InsertionGlobalBackSources
import LNF.Reducible.InsertionAdoptedWalk
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Complete abstract adopting-insertion forest preservation without a current
HU or entry certificate premise. The literal computed first repair supplies
its own entry invariant in all target-header and old-ancestry cases.
Physical update drivers, guards, client verdicts and costs remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The ACTUAL complementary headed/non-old-source-ancestor first repair
preserves every computed-clearing member and derives GLOBAL unchanged-edge
entries without current HU. Real recompute/source/rest runs derive all
starting invariants. The classified walk handles all repeats and captures;
current return links and protected moved families come from independent
literal stage proofs, not a desired whole-walk output certificate. -/
theorem insertion_rehangRepair_headed_nonold_entries_members_without_hu (old current : CollapseInputs V)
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
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    NonbackEntriesExcept current (effectiveHeaders state.headers result.overlay.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) outer v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have boundary := insertion_rehangRepair_after_source_recompute_back_members old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single notOldAncestor headed success
  dsimp only at boundary
  obtain ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, continued, entries, _, retained, backs⟩ := boundary
  have walksEq : reattachmentCandidates current.jungle old.vertices moved = source :: rest := by
    rw [reattachmentCandidates, insertion_reattachment_parents_single current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree]
    simp only [sharedAncestorWalks, List.append_nil]
    exact freshAncestors_step current.jungle source [] (by simp)
  have sourceAncestors : ∀ head, head ∈ rest → current.jungle.Anc head source := by
    intro head included
    apply (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree head).mp
    rw [walksEq]
    exact List.mem_cons_of_mem source included
  have initialReturned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  dsimp only at initialReturned
  have preparedReturned := deletion_repairStages_old_return_links current current valid registered state.headers recompute
    initial proper initialReturned (fun _ _ edge => edge) recomputed
  have middleReturned := deletion_repairStages_old_return_links current current valid registered state.headers [source]
    prepared preparedProper preparedReturned (fun _ _ edge => edge) sourced
  have finalFamilies := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  have movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers middle.heads) h v := by
    intro h movedH v natural
    have targetAfter := current.jungle.parent_strict target
    rw [adopted] at targetAfter
    have movedAfter := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
    have nonancestor : ¬ current.jungle.Anc h source := by
      intro above
      have bound := ((ancestor_iff_interval current.jungle h source).mp above).1
      omega
    have earlier : ∀ query, query ∈ rest → current.jungle.pre (some query) < current.jungle.pre (some h) := by
      intro query included
      have bound := ((ancestor_iff_interval current.jungle query source).mp (sourceAncestors query included)).1
      omega
    exact (repairStages_later_family_frame current registered state.headers h rest middle middleProper earlier continued v).mpr
      ((finalFamilies h (Or.inr nonancestor) v).mpr natural)
  have walked := insertion_walk_classified_sequence_entries_members old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single headed middle backs rest sourceAncestors middle middleProper
    middleReturned entries movedLower (fun _ _ member => member) retained continued
  exact ⟨walked.1, fun outer v member => walked.2.1 outer v (retained outer v member)⟩

/-- EVERY accepting ACTUAL adopting first repair derives GLOBAL unchanged-
edge entries and retains EVERY computed-clearing member from primitive old
R1, old/current validity, D2 and the single inserted ordinary tree edge.
The computed target header and OLD source ancestry are decided internally.
There is no current HU, selected intermediate map, per-capture anchor,
whole-walk output invariant or entry/back certificate premise. -/
theorem insertion_rehangRepair_entries_members_without_hu (old current : CollapseInputs V)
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
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    NonbackEntriesExcept current (effectiveHeaders state.headers result.overlay.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) outer v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have fromFull : NonbackEntries current (effectiveHeaders state.headers initial.heads) →
      NonbackEntriesExcept current (effectiveHeaders state.headers result.overlay.heads) source target ∧
        ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) outer v := by
    intro initialEntries
    have preserved := rehangRepair_full_entry_members_from_clearing old current valid oldRegistered oldUnique registered state
      forest moved region parents initialEntries success
    dsimp only at preserved
    exact ⟨fun outer a b edge nonback different member =>
      preserved.1 outer a b (erased_edge_current current source target a b edge) nonback different member, preserved.2⟩
  by_cases oldBelow : old.jungle.Anc source target
  · exact fromFull (insertion_clearing_nonback_entries_of_old_source_ancestor old current oldValid oldRegistered oldUnique state
      forest moved source target adopted subtree parents single oldBelow)
  · cases link : effectiveHeaders state.headers initial.heads target with
    | none =>
      have initialEntries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state forest
        moved region parents source target single
      dsimp only at initialEntries
      exact fromFull (nonbackEntries_of_erased_target_none current _ source target link initialEntries)
    | some outer =>
      exact insertion_rehangRepair_headed_nonold_entries_members_without_hu old current oldValid valid oldRegistered oldUnique
        registered state forest moved source target adopted subtree parents single oldBelow ⟨outer, link⟩ success

/-- The ENTIRE literal adopting-insertion forest composition derives
current HU and full ordered committed R1/R2/R3, types and both counters
from the primitive old maintained invariant in ALL accepting cases.
Both actual first-repair entry and back invariants are derived internally.
No current HU, source-no-loop, target-root/header/old-ancestry restriction,
wanted output map, natural-family oracle or repair certificate is input.
Physical driver/guard/DFS/backend refinement and costs are separate. -/
theorem adoptingInsertionForestStages_invariant_without_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  apply adoptingInsertionForestStages_entry_certified_invariant old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target adopted subtree parents single _ success
  intro repaired repairRun
  exact (insertion_rehangRepair_entries_members_without_hu old current oldValid valid oldRegistered oldUnique registered state
    oldInvariant.1 moved source target adopted subtree parents single repairRun).1

end LNF.Reducible
