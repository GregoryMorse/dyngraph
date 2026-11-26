module

public import LNF.Reducible.InsertionFullEntriesWithoutHU
import LNF.Reducible.InsertionEntries
import LNF.Reducible.DeletionCompleteness
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders

public section

/-! The corrected clear-and-recompute lemma (lem:repair) for both update
directions. A rejection implies current non-reducibility, and a current
reducible graph is never rejected. On success over a reducible graph the
committed repair has R2 and the current types and counters, every omitted
candidate keeps its pre-operation family and type, and every family differs
from the current static forest only by returns through the updated edge: an
insertion can miss such members but never adds one, a deletion can retain
such members but never misses one. A deletion repair succeeds exactly on
reducible graphs. The literal candidate exactness of the original statement
is refuted by RepairStageReview.candidate_exactness_fails. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- lem:repair for an adopting insertion, whose repaired set is the new T(y). -/
theorem insertion_repair_lemma (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    (rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = none → ¬ HUreducible (collapseGraph current) none) ∧
    (HUreducible (collapseGraph current) none → ∃ result, rehangRepair old current oldRegistered oldUnique registered
        state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents = some result) ∧
    ∀ result, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = some result →
      (∀ h, h ∉ repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved →
        (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types h = state.types h ∧
        ∀ v, TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v ↔
          TransitiveMembers state.headers h v) ∧
      (HUreducible (collapseGraph current) none →
      ∃ oracle, collapse current = some oracle ∧
        DominanceNested current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) ∧
        TypesCountsExact current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
          oracle.bodies ∧
        (∀ h v, TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v →
          TransitiveMembers oracle.headers h v) ∧
        (∀ h v, TransitiveMembers oracle.headers h v →
          ¬ TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v →
          ¬ Reach (inside (fun a b => (withBackEdge current source target false).edge a b = true) (current.jungle.Anc h)) v h ∧
          Reach (inside (fun a b => (withBackEdge current source target false).edge a b = true) (current.jungle.Anc h)) v source ∧
            current.jungle.Anc h source ∧ current.jungle.Anc h target ∧ current.edge source target = true ∧
            Reach (inside (fun a b => (withBackEdge current source target false).edge a b = true) (current.jungle.Anc h)) target h)) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have different : source ≠ target := by
    have earlier := current.jungle.parent_strict target
    rw [adopted] at earlier
    intro equal
    rw [equal] at earlier
    omega
  have targetMoved := (subtree target).mpr (ancestor_refl current.jungle target)
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have superset := single_insertion_edge_superset old current source target single
  refine ⟨rehangRepair_rejection_not_hu old current valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents,
    rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents,
    fun result success => ⟨fun h omitted => ⟨?_, fun v => ?_⟩, fun reducible => ?_⟩⟩
  · exact rehangRepair_noncandidate_type_frame old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents h omitted success (fun h => current.edge h h)
  · have noAffected : h ∉ affectedSet old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved :=
      fun member => omitted ((repairCandidates_mem old.jungle current.jungle state.headers _ state.types old.vertices moved
        oldRegistered h).mpr (Or.inr (Or.inl member)))
    have final := insertion_rehangRepair_noncandidate_members_exact old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved source target adopted subtree parents single success h omitted v
    have clearing := insertion_noncandidate_clearing_members_exact old current oldValid oldRegistered oldUnique state
      oldInvariant.1 moved source target adopted subtree parents single h omitted
    dsimp only at clearing
    have cleared := maintained_clearing_members_exact old oldRegistered oldUnique state oldInvariant.1 current.jungle moved
      region parents h v
    dsimp only at cleared
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents
      success (fun h => current.edge h h)]
    rw [final, ← clearing v, cleared]
    exact ⟨fun member => member.2, fun member => ⟨noAffected, member⟩⟩
  · obtain ⟨repaired, executed, r2, oracle, oracleRun, r3⟩ := insertion_rehangRepair_r2_r3 old current oldValid valid
      oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target different
      targetMoved single reducible
    have same : repaired = result := Option.some.inj (executed.symm.trans success)
    subst repaired
    have headers := rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1 moved
      region parents success (fun h => current.edge h h)
    have entries := (insertion_rehangRepair_entries_members_without_hu old current oldValid valid oldRegistered oldUnique
      registered state oldInvariant.1 moved source target adopted subtree parents single success).1
    have back := insertion_rehangRepair_back_members old current oldValid valid oldRegistered oldUnique registered state
      oldInvariant.1 moved source target adopted subtree parents single success
    rw [← headers] at entries back
    refine ⟨oracle, oracleRun, r2, r3, fun h v member => ?_, fun h v member missing => ?_⟩
    · exact insertion_rehangRepair_member_captured old current oldValid valid oldRegistered oldUnique registered unique
        state oldInvariant.1 moved region parents superset success (fun h => current.edge h h) oracleRun member
    · have natural := (collapse_members_iff_natural current valid registered unique oracleRun h v).mp member
      exact ⟨fun walk => missing (entries_except_natural_lower current _ source target entries back
          ⟨natural.1, natural.2.1, walk⟩),
        entries_except_missing_new_edge_boundaries current _ source target entries back natural missing⟩

/-- lem:repair for a tree-edge deletion, whose repaired set is the old T(y). -/
theorem deletion_repair_lemma (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (oldTree : old.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ old.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) :
    (rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inl ⟨target, subtree⟩) parents = none ↔ ¬ HUreducible (collapseGraph current) none) ∧
    ∀ result, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inl ⟨target, subtree⟩) parents = some result →
      (∀ h, h ∉ repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved →
        (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types h = state.types h ∧
        ∀ v, TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v ↔
          TransitiveMembers state.headers h v) ∧
      ∃ oracle, collapse current = some oracle ∧
        DominanceNested current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) ∧
        TypesCountsExact current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
          oracle.bodies ∧
        (∀ h v, TransitiveMembers oracle.headers h v →
          TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v) ∧
        (∀ h v, TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers h v →
          ¬ TransitiveMembers oracle.headers h v →
          ¬ Reach (inside (fun a b => current.edge a b = true) (current.jungle.Anc h)) v h ∧
          Reach (inside (fun a b => old.edge a b = true) (current.jungle.Anc h)) v source ∧
            inside (fun a b => old.edge a b = true) (current.jungle.Anc h) source target ∧
            Reach (inside (fun a b => old.edge a b = true) (current.jungle.Anc h)) target h) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have different : source ≠ target := by
    intro same
    subst target
    exact real_tree_irreflexive old.jungle source oldTree
  have targetMoved := (subtree target).mpr (ancestor_refl old.jungle target)
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inl ⟨target, subtree⟩
  have subset := single_deletion_edge_subset old current source target single
  refine ⟨deletion_rehangRepair_rejection_iff_not_hu old current oldValid valid oldRegistered oldUnique registered state
      oldInvariant.1 moved region parents subset, fun result success => ⟨fun h omitted => ⟨?_, fun v => ?_⟩, ?_⟩⟩
  · exact rehangRepair_noncandidate_type_frame old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents h omitted success (fun h => current.edge h h)
  · exact deletion_rehangRepair_noncandidate_family old current oldValid valid oldRegistered oldUnique registered state
      oldInvariant.1 subset moved region parents h omitted success (fun h => current.edge h h) v
  · have reducible := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state
      oldInvariant.1 moved region parents subset success
    obtain ⟨repaired, executed, r2, oracle, oracleRun, r3⟩ := deletion_rehangRepair_r2_r3 old current oldValid valid
      oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target different
      targetMoved single reducible
    have same : repaired = result := Option.some.inj (executed.symm.trans success)
    subst repaired
    refine ⟨oracle, oracleRun, r2, r3, fun h v member => ?_, fun h v member extra => ?_⟩
    · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state
        oldInvariant.1 moved region parents subset success (fun h => current.edge h h) oracleRun member
    · have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
        state oldInvariant.1 moved region parents subset success (fun h => current.edge h h) member
      exact ⟨fun walk => extra (natural_members_captured current registered unique oracleRun
          ⟨natural.1, natural.2.1, walk⟩),
        deletion_rehangRepair_extra_uses_deleted_edge old current oldValid valid oldRegistered oldUnique registered unique
          state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) oracleRun member extra⟩

end LNF.Reducible
