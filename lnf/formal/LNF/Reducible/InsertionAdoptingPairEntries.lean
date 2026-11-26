module

public import LNF.Reducible.InsertionEnclosingValidation

public section

/-!
Updated-pair closure and validated current returns for the ACTUAL composed
two-phase insertion forest action. Whole Option success derives both real
component runs and the literal target-frame/payload update. No current HU
or oracle is needed for the successful-action boundary and return bounds.
Whole family lower bounds, commit/client/verdict/costs remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The ACTUAL composed action closes the updated source-to-target
predecessor boundary at EVERY output family. Whole success derives the
real repair and enclosing executions; neither run nor a wanted output
family is supplied. No current HU/accepted oracle premise is needed. -/
theorem adoptingInsertionForestStages_updated_pair_entries (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∀ outer, source ≠ outer → TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) outer target →
      TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) outer source := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved region parents source target success
  rw [same]
  exact insertionEnclosingStages_updated_pair_entries current registered state.headers repaired.overlay
    (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun)
    source target enclosingRun

/-- The real two-phase action DERIVES its actual first repair result and
preserves that result's direct target header through the enclosing phase.
The first-phase result/run and literal final target provenance are outputs. -/
theorem adoptingInsertionForestStages_target_header_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired ∧
      effectiveHeaders state.headers final.overlay.heads target = effectiveHeaders state.headers repaired.overlay.heads target := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved region parents source target success
  refine ⟨repaired, repairRun, ?_⟩
  rw [same]
  exact insertionEnclosingStages_target_header_frame current state.headers repaired.overlay
    (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun)
    source target enclosingRun

/-- ANY successful ACTUAL two-phase adopted TREE insertion has proper
current links and current inside returns, without a current HU premise.
The real target read/TREE/ordinary insertion derives the source seed return,
and PASSED actual validation derives every enclosing body return. -/
theorem adoptingInsertionForestStages_validated_links (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    ProperEffective current.jungle state.headers final.overlay ∧ OldReturnLinks current current state.headers final.overlay := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target success
  rw [same]
  exact insertion_rehangRepair_enclosing_validated_links old current oldValid valid oldRegistered oldUnique registered state forest
    moved source target adopted subtree parents single repairRun enclosingRun

/-- Every actual final inherited member has a CURRENT inside-subtree
return after BOTH accepting forest phases, without assuming current HU.
This is the full natural upper bound; family completeness remains separate. -/
theorem adoptingInsertionForestStages_validated_member_natural (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) {head v : V}
    (member : TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) head v) : NaturalMembers current head v := by
  have links := (adoptingInsertionForestStages_validated_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success).2
  exact transitive_members_natural_of_links current (effectiveHeaders state.headers final.overlay.heads) links member

/-- Primitive current HU DERIVES a real accepted two-phase action with
proper current return links and EVERY updated-pair predecessor boundary.
No accepted repair/extension/current oracle or completed map is an input;
the unchanged-edge and missing-family lower-bound obligations remain. -/
theorem adoptingInsertionForestStages_hu_updated_pair_entries (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      ProperEffective current.jungle state.headers final.overlay ∧
      OldReturnLinks current current state.headers final.overlay ∧
      (∀ outer, source ≠ outer → TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) outer target →
        TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) outer source) := by
  obtain ⟨final, executed, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu
  have validated := adoptingInsertionForestStages_validated_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single executed
  exact ⟨final, executed, validated.1, validated.2,
    adoptingInsertionForestStages_updated_pair_entries old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target executed⟩

end LNF.Reducible
