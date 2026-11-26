module

public import LNF.Reducible.InsertionEnclosingCommit

public section

/-!
The actual ordered commit of both adopted TREE-insertion forest phases:
stored header ranks, every maintained member's current natural return,
the updated-pair boundary, and direct target provenance. Primitive HU
derives an actual accepted run and this committed shape. Full family
completeness, type classification and physical client refinement remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The updated insertion pair's entry boundary holds for EVERY family
of the ACTUAL committed header map. Whole action success derives both
component executions and the full commit contract; no wanted map is input. -/
theorem adoptingInsertionForestStages_committed_pair_entries (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (selfEdge : V → Bool) :
    ∀ outer, source ≠ outer →
      TransitiveMembers (commitOverlay final.overlay final.demotions selfEdge state).headers outer target →
      TransitiveMembers (commitOverlay final.overlay final.demotions selfEdge state).headers outer source := by
  rw [adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    region parents source target success selfEdge]
  exact adoptingInsertionForestStages_updated_pair_entries old current oldRegistered oldUnique registered state forest
    moved region parents source target success

/-- Whole ACTUAL action success derives its first repair execution, and
the committed target header is precisely the first repair's effective
target read. The real extension and ordered commit preserve this value. -/
theorem adoptingInsertionForestStages_committed_target_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (selfEdge : V → Bool) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired ∧
      (commitOverlay final.overlay final.demotions selfEdge state).headers target =
        effectiveHeaders state.headers repaired.overlay.heads target := by
  rw [adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    region parents source target success selfEdge]
  exact adoptingInsertionForestStages_target_header_frame old current oldRegistered oldUnique registered state forest
    moved region parents source target success

/-- Any successful ACTUAL adopted TREE insertion, followed by its ACTUAL
ordered commit, has strictly earlier stored headers and CURRENT natural
returns for every maintained family member. Current HU and a completed
current oracle are NOT premises; the missing lower bound is separate. -/
theorem adoptingInsertionForestStages_committed_validated_shape (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) (selfEdge : V → Bool) :
    StrictHeaders current.jungle (commitOverlay final.overlay final.demotions selfEdge state).headers ∧
      (∀ head v, TransitiveMembers (commitOverlay final.overlay final.demotions selfEdge state).headers head v →
        NaturalMembers current head v) := by
  rw [adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents source target success selfEdge]
  have validated := adoptingInsertionForestStages_validated_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  refine ⟨properEffective_strict current.jungle state.headers final.overlay validated.1, ?_⟩
  intro head v member
  exact adoptingInsertionForestStages_validated_member_natural old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success member

/-- Primitive HU DERIVES the accepted two-phase action and its actual
committed forest shape: strict stored headers, natural upper bounds at
EVERY family and EVERY updated-pair entry boundary. Neither success,
component runs, a current oracle nor a desired committed map is supplied.
This is not a proof of the open complete-family/type/client obligations. -/
theorem adoptingInsertionForestStages_hu_committed_shape (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      StrictHeaders current.jungle (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers ∧
      (∀ head v, TransitiveMembers (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers head v →
        NaturalMembers current head v) ∧
      (∀ outer, source ≠ outer →
        TransitiveMembers (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers outer target →
        TransitiveMembers (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers outer source) := by
  obtain ⟨final, executed, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu
  have shape := adoptingInsertionForestStages_committed_validated_shape old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single executed (fun h => current.edge h h)
  exact ⟨final, executed, shape.1, shape.2,
    adoptingInsertionForestStages_committed_pair_entries old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target executed (fun h => current.edge h h)⟩

end LNF.Reducible
