module

public import LNF.Reducible.StructuralCollection
public import LNF.Reducible.LocalCollection
public import LNF.Reducible.RepairAttemptWork

public section

/-! The admissible structural closure at a frozen literal repair query.
It bounds accepted and rejected collector work and stays strictly below the
query header. Chronological whole-repair envelopes remain a separate job. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def repairStructuralBody (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) : List V :=
  structuralCollectBody (repairCollection I headers overlay proper head)

theorem repairStructuralBody_graph (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V) :
    key ∈ repairStructuralBody I headers overlay proper head ↔
      admissiblePredClosure (repairCollection I headers overlay proper head) key :=
  structuralCollectBody_exact _ registered key

theorem repairStructuralBody_proper_descendants (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V)
    (included : key ∈ repairStructuralBody I headers overlay proper head) :
    I.jungle.Anc head key ∧ head ≠ key := by
  have allowed := structuralCollectBody_allowed (repairCollection I headers overlay proper head)
    registered key included
  have different := structuralCollectBody_excludes_head (repairCollection I headers overlay proper head)
    registered (repairSeeds_excludes_head I headers overlay proper head) key included
  exact ⟨(repair_allowed_key_iff I headers overlay proper head key).mp allowed, Ne.symm different⟩

theorem repairStructuralBody_actual_pops_subset (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) :
    (collectAttemptTrace (repairCollection I headers overlay proper head)).1 ⊆
      repairStructuralBody I headers overlay proper head :=
  collectAttemptTrace_structural_subset _ registered

theorem repairStructuralBody_success (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) {body : List V}
    (success : collectValidate (repairCollection I headers overlay proper head) = some body) :
    body = repairStructuralBody I headers overlay proper head :=
  collectValidate_structural_body _ registered success

theorem repairStructuralBody_weight_bound (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (weight : V → Nat) :
    vertexWeightSum weight (collectAttemptTrace (repairCollection I headers overlay proper head)).1 ≤
      vertexWeightSum weight (repairStructuralBody I headers overlay proper head) :=
  collectAttemptTrace_structural_weight _ registered weight

theorem repairStructuralBody_pop_work_le_degree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) :
    (collectAttemptTrace (repairCollection I headers overlay proper head)).1.length ≤
      vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) := by
  have pops := collectAttemptTrace_structural_pops (repairCollection I headers overlay proper head) registered
  have bodyDegree : (repairStructuralBody I headers overlay proper head).length ≤
      vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) := by
    have bound := vertexWeightSum_mono (fun _ => 1) (inDegree I)
      (repairStructuralBody I headers overlay proper head) (by
        intro key included
        obtain ⟨ancestor, different⟩ :=
          repairStructuralBody_proper_descendants I registered headers overlay proper head key included
        exact proper_descendant_inDegree_positive I valid registered head key ancestor different)
    rw [vertexWeightSum_one] at bound
    exact bound
  exact Nat.le_trans pops bodyDegree

theorem repairStructuralBody_seedless (I : CollapseInputs V)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (seedless : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    repairStructuralBody I headers overlay proper head = [] := by
  unfold repairStructuralBody
  apply structuralCollectBody_seedless
  intro key
  change repairSeeds I headers overlay proper head key = false
  apply Bool.eq_false_iff.mpr
  intro seeded
  exact seedless (List.any_eq_true.mpr ⟨key, registered key, seeded⟩)

end LNF.Reducible
