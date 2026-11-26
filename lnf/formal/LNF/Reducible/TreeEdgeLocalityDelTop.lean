module

import LNF.Reducible.TreeEdgeLocality
import LNF.Reducible.ChainLocalityDeletion
public import LNF.Reducible.DeletionTreeFrame

public section

/-! L14 (paper claim `red:prop:local`): the sharp locality of the whole tree-edge **deletion** action,
`executeSourceDeletionRepairedTree` (rehang repair and commit, then the forward commit or the
repair-aware separated continuation).

`chooseDeletionHeaderRepairAware_on_chain`: the selected header of the post-repair selector is a
header-ancestor (inclusive) of the source or of the target.  `separated_locality` gives the sharp
locality of the separated continuation (old header on an endpoint chain; types change only at a
chain header).  `deletion_tree_locality_top` composes it with `deletion_tree_locality`. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem chooseDeletionHeaderRepairAware_on_chain (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target : V) (repairedTree backCross : Bool)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeaderRepairAware J headers strict source target repairedTree backCross =
      some (head, remaining)) :
    Reach (HeaderEdge headers) head source ∨ Reach (HeaderEdge headers) head target := by
  unfold chooseDeletionHeaderRepairAware at selected
  by_cases both : repairedTree = true ∧ backCross = true
  · rw [if_pos both] at selected
    cases found : nearestCommonHeader J headers strict source target with
    | none => simp [found] at selected
    | some h =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, _⟩ := selected
      exact Or.inl (nearestCommonHeader_found J headers strict source target _ found).1
  · rw [if_neg both] at selected
    exact chooseDeletionHeader_on_chain J headers strict source target backCross head remaining selected

theorem earlyGuards_separated (J : Jungle V) (state : MaintainedState V) (source target : V)
    (wasForward : Bool) (different : source ≠ target) {updated : MaintainedState V}
    (executed : executeDeletionPostRepairEarlyGuards J state source target wasForward = some updated) :
    updated = state := by
  unfold executeDeletionPostRepairEarlyGuards at executed
  rw [if_neg different] at executed
  split at executed
  · exact (Option.some.inj executed).symm
  · split at executed
    · exact (Option.some.inj executed).symm
    · simp at executed

/-- **Sharp locality of the repair-aware separated continuation.** -/
theorem separated_locality (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (state : MaintainedState V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (source target : V) (wasForward : Bool)
    (separated : source ≠ target ∧ ¬ I.jungle.Anc source target ∧ ¬ I.jungle.Anc target source) :
    let final := executeSourceDeletionMaintainedRepairAwareSeparated I valid registered state proper source target
      wasForward separated
    (∀ h, ¬ Reach (HeaderEdge state.headers) h source → ¬ Reach (HeaderEdge state.headers) h target →
        final.types h = state.types h) ∧
      ∀ v, final.headers v ≠ state.headers v → ∃ head, state.headers v = some head ∧
        (Reach (HeaderEdge state.headers) head source ∨ Reach (HeaderEdge state.headers) head target) := by
  dsimp only
  unfold executeSourceDeletionMaintainedRepairAwareSeparated
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  cases guardCase : executeDeletionPostRepairEarlyGuards I.jungle state source target wasForward with
  | some updated =>
    dsimp only
    rw [earlyGuards_separated I.jungle state source target wasForward separated.1 guardCase]
    exact ⟨fun _ _ _ => rfl, fun v c => absurd rfl c⟩
  | none =>
    dsimp only
    split
    · exact ⟨fun _ _ _ => rfl, fun v c => absurd rfl c⟩
    · rename_i head remaining selected
      have chain := chooseDeletionHeaderRepairAware_on_chain _ _ _ _ _ _ _ _ _ selected
      refine ⟨fun h hs ht => ?_, fun v c => ?_⟩
      · have ne : h ≠ head := fun e => by
          subst e
          rcases chain with c | c
          · exact hs c
          · exact ht c
        exact (executeSourceDeletionMaintainedFixedNormal_frame I valid registered head state remaining proper
          (chooseDeletionHeaderRepairAware_separated_guard I.jungle state.headers strict
            (fun v p link => (proper v p link).1) source target head remaining separated selected).2.2).1 h ne
      · exact ⟨head, executeSourceDeletionMaintainedFixedNormal_header_head I valid registered head state remaining
          proper _ v c, chain⟩

/-- **Tree-edge deletion locality, whole action.** -/
theorem deletion_tree_locality_top (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (oldTree : old.jungle.realTreeEdge source target)
    (targetMoved : target ∈ moved)
    (subtree : ∀ v, v ∈ moved ↔ old.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (final : MaintainedState V)
    (executed : executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered
      sameRegistry state oldInvariant moved (Or.inl ⟨target, subtree⟩) parents source target oldTree targetMoved
      (fun v hv => (subtree v).mp hv) single = some final) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inl ⟨target, subtree⟩) parents = some repaired ∧
      let K := repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved
      let N := commitOverlay repaired.overlay repaired.demotions (fun h => current.edge h h) state
      (∀ h, h ∉ K → ¬ Reach (HeaderEdge N.headers) h source → ¬ Reach (HeaderEdge N.headers) h target →
          final.types h = state.types h) ∧
        ∀ v, final.headers v ≠ state.headers v →
          (∃ h, h ∈ K ∧ (TransitiveMembers state.headers h v ∨ TransitiveMembers N.headers h v)) ∨
            ∃ head, N.headers v = some head ∧
              (Reach (HeaderEdge N.headers) head source ∨ Reach (HeaderEdge N.headers) head target) := by
  unfold executeSourceDeletionRepairedTree at executed
  split at executed
  · contradiction
  · rename_i result success
    refine ⟨result, success, ?_⟩
    intro K N
    have base := deletion_tree_locality old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved source target oldTree subtree parents single result success
    have fin : executeSourceDeletionRepairedTreeContinuation (result := result) old current oldValid valid
        oldRegistered oldUnique registered sameRegistry state oldInvariant moved (Or.inl ⟨target, subtree⟩) parents
        source target oldTree targetMoved (fun v hv => (subtree v).mp hv) single success = final :=
      Option.some.inj executed
    rw [← fin]
    unfold executeSourceDeletionRepairedTreeContinuation
    dsimp only
    split
    · rename_i inside
      rw [executeSourceDeletionRepairedForward_eq old current oldValid valid oldRegistered oldUnique registered
        sameRegistry state oldInvariant moved _ parents source target oldTree targetMoved _ _ single success]
      exact ⟨fun h hk _ _ => base.1 h hk, fun v c => Or.inl (base.2 v c)⟩
    · rename_i outside
      have different : source ≠ target := by
        intro same
        subst target
        exact real_tree_irreflexive old.jungle source oldTree
      have notForward : ¬ current.jungle.Anc source target := fun ancestor =>
        outside ((ancestor_iff_interval current.jungle source target).mp ancestor)
      have notReverse := deletion_tree_target_not_above_source old.jungle current.jungle source target oldTree
        (fun v => v ∈ moved) (Or.inl ⟨target, subtree⟩) (fun v hv => (subtree v).mp hv) parents
      have sep := separated_locality current valid registered
        (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
        (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
          moved _ parents success (fun h => current.edge h h)).1 source target
        (decide (classify old.jungle source target = .forward)) ⟨different, notForward, notReverse⟩
      refine ⟨fun h hk hs ht => ?_, fun v c => ?_⟩
      · have t := sep.1 h hs ht
        exact t.trans (base.1 h hk)
      · by_cases same : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers v =
            state.headers v
        · obtain ⟨head, hv, chain⟩ := sep.2 v (by rw [← same] at c; exact c)
          exact Or.inr ⟨head, hv, chain⟩
        · exact Or.inl (base.2 v same)

end LNF.Reducible
