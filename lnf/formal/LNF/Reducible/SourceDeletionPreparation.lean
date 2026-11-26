module

public import LNF.Reducible.SourceFirstRehangWork
import LNF.Reducible.CaptureOnce
public import LNF.Reducible.RepairEntries

public section

/-! Deletion's actual constructed preparation derives the entry boundary
and NONE-only initial records. The resulting capture and structural work
bounds hold for ANY chosen candidate order, including partial rejection. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem deletion_sourcePreparationProgram_boundary (old current : CollapseInputs V) (oldValid : ValidInput old)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    NonbackEntries current (effectiveHeaders state.headers prepared.overlay.heads) ∧
      (∀ record, record ∈ prepared.overlay.records → record.1 = none) := by
  dsimp only
  rw [(sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2]
  exact ⟨deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion,
    clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _⟩

theorem deletion_sourcePreparationProgram_attempt_unique (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay) (candidates : List V),
      (realRecordHeads (repairAttemptTrace current registered state.headers candidates prepared.overlay proper).2.1).Nodup := by
  dsimp only
  intro proper candidates
  have boundary := deletion_sourcePreparationProgram_boundary old current oldValid oldRegistered oldUnique state forest moved
    region parents inclusion keys keyRepresentation
  dsimp only at boundary
  exact repairAttemptTrace_lift_only_heads_nodup current valid registered state.headers candidates _ proper boundary.1 boundary.2

theorem deletion_sourcePreparationProgram_structural_work (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay) (candidates : List V),
      (∀ node, bodyIncidence (repairStructuralTrace current registered state.headers candidates prepared.overlay proper).1 node ≤
        parentDepth current.jungle (some node)) ∧
      (∀ weight : V → Nat, closureRecordWork weight (repairStructuralTrace current registered state.headers candidates prepared.overlay proper).1 ≤
        vertexWeightSum weight current.vertices * jungleDepth current.jungle current.vertices) := by
  dsimp only
  intro proper candidates
  have unique := deletion_sourcePreparationProgram_attempt_unique old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion keys keyRepresentation proper candidates
  exact ⟨fun node => repairStructuralTrace_incidence_of_attempt_unique current registered state.headers candidates _ proper unique node,
    fun weight => repairStructuralTrace_weight_of_attempt_unique current registered state.headers candidates _ proper weight unique⟩

end LNF.Reducible
