module

import LNF.Reducible.DeletionReadyContinuation
import LNF.Reducible.DeletionBypass
public import LNF.Reducible.DeletionNonTreeDriver

public section

/-! Successful repaired deletion dispatch where y is immediately headed by x.
Repair geometry supplies the surviving tree bypass. Current entry/back
facts and exact source-family returns derive the pending target's readiness;
the actual continuation is executed and preserves the committed arrays.
Other repaired dispatch branches, rollback/backend refinement and costs remain. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Proper header links exclude the earlier reverse-parent branch. -/
theorem deletionTreeHead_no_reverse_parent (J : Jungle V) (headers : V → Option V)
    (proper : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v)
    (source target : V) (link : headers target = some source) : headers source ≠ some target := by
  intro reverse
  have forward := proper target source link
  have backward := proper source target reverse
  exact forward.2 (ancestor_antisymm forward.1 backward.1)

/-- This actual computed repair link supplies a surviving source-target
DFS path and hence complete current repair R1--R3, without a new oracle. -/
theorem deletion_rehangRepair_tree_head_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have forward := geometry.1 target source link
  exact deletion_rehangRepair_forward_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target forward.2 targetMoved forward.1 single success

/-- Old TREE classification, current forward geometry, RED source type and
proper links derive every preceding source dispatch test and the literal
(source,[target]) selector result. The old wasForward flag stays false. -/
theorem deletion_rehangRepair_tree_head_dispatch (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)
    decide (classify old.jungle source target = .forward) = false ∧
      sourceDeletionCross current.jungle source target = false ∧ committed.types source = .reducible ∧
      ¬ (committed.headers source = none ∧ (committed.types source = .nonheader ∨ committed.types source = .self)) ∧
      committed.headers source ≠ some target ∧
      chooseDeletionHeader current.jungle committed.headers geometry.2 source target false = some (source, [target]) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have ancestry := geometry.1 target source link
  have absent : current.edge source target = false := by rw [single]; simp
  have notTree : ¬ current.jungle.realTreeEdge source target := by
    intro tree
    have present := valid.realTree source target tree
    rw [absent] at present
    cases present
  have newClass := (classify_forward_ancestry current.jungle source target).mpr ⟨ancestry.2, ancestry.1, notTree⟩
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have invariant := deletion_rehangRepair_tree_head_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target targetMoved single success link
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have reducible := maintained_member_header_reducible current registered unique committed invariant.1 (TransitiveMembers.direct link)
  have reverse := deletionTreeHead_no_reverse_parent current.jungle committed.headers geometry.1 source target link
  refine ⟨?_, ?_, reducible, ?_, reverse, ?_⟩
  · simp [oldClass]
  · simp [sourceDeletionCross, newClass]
  · rintro ⟨_, wrong⟩
    rcases wrong with nonheader | self
    · rw [reducible] at nonheader; cases nonheader
    · rw [reducible] at self; cases self
  · change chooseDeletionHeader current.jungle committed.headers geometry.2 source target false = some (source, [target])
    have targetLink : committed.headers target = some source := link
    simp [chooseDeletionHeader, reverse, targetLink]

/-- The actual post-repair tree-head branch continuation uses the computed
source head and singleton target, with guards derived from committed links. -/
@[expose] def executeSourceDeletionRepairedTreeHead (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source) : MaintainedState V :=
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
    moved region parents success (fun h => current.edge h h)
  executeSourceDeletionMaintainedFixedNormal current valid registered source committed [target] geometry.1
    (by intro key member; simp only [List.mem_singleton] at member; subst key; exact link)

/-- All pending readiness, entry/back facts and map geometry follow from the
actual repair and deleted-edge data. BOTH shortcut outcomes are included. -/
theorem executeSourceDeletionRepairedTreeHead_eq (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source) :
    executeSourceDeletionRepairedTreeHead old current valid oldRegistered oldUnique registered state forest moved region parents
      source target success link = commitOverlay result.overlay result.demotions (fun h => current.edge h h) state := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
    moved region parents success (fun h => current.edge h h)
  have guarded : ∀ key, key ∈ [target] → committed.headers key = some source := by
    intro key member
    simp only [List.mem_singleton] at member
    subst key
    exact link
  have boundary := deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state forest
    moved region parents (single_deletion_edge_subset old current source target single) success
  have headers := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest
    moved region parents success (fun h => current.edge h h)
  have entries : FamilyEntries current committed.headers := by rw [headers]; exact boundary.1
  have backs : SaturatedBackMembers current committed.headers := by rw [headers]; exact boundary.2
  have natural : ∀ key, key ∈ [target] → NaturalMembers current source key := by
    intro key member
    exact (deletion_rehangRepair_source_members_iff old current oldValid valid oldRegistered oldUnique registered state forest
      moved region parents source target single success (fun h => current.edge h h) key).mp (TransitiveMembers.direct (guarded key member))
  unfold executeSourceDeletionRepairedTreeHead
  dsimp only
  exact executeSourceDeletionMaintainedFixedNormal_current_pending_eq current valid registered source committed [target] geometry.1
    guarded (by simp) entries backs natural

/-- Complete current R1--R3 after actual repair AND actual tree-head
continuation; no accepted new oracle or correct repaired forest is supplied. -/
theorem executeSourceDeletionRepairedTreeHead_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source) :
    let final := executeSourceDeletionRepairedTreeHead old current valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents source target success link
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  rw [executeSourceDeletionRepairedTreeHead_eq old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents source target single success link]
  have invariant := deletion_rehangRepair_tree_head_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target targetMoved single success link
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
