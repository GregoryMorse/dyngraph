module

public import LNF.Reducible.InsertionReportedDriver
public import LNF.Reducible.DeletionReportedDriver

public section

/-! The paper's two maintenance theorems (thm:inc, thm:dec) for the modelled
update routines, stated at the D1--D3 backend contract. Reducibility of the
updated graph with respect to the repaired jungle is HU-reducibility of the
augmented collapse graph. Acceptance publishes the updated configuration with
R1--R3; rejection publishes the complete old configuration. A deletion is
rejected only on a reported tree edge. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- thm:inc, correctness of incremental maintenance. -/
theorem insert_correct (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (HUreducible (collapseGraph current) none →
      (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).accepted = true ∧
      (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot.input =
        current ∧
      MaintainedInvariant current
        (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot.loops ∧
      DominanceNested current
        (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot.loops ∧
      ∃ oracle, collapse current = some oracle ∧
        (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot.loops.headers =
          oracle.headers ∧
        TypesCountsExact current
          (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot.loops
          oracle.bodies) ∧
    (¬ HUreducible (collapseGraph current) none →
      (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).accepted = false ∧
      (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).snapshot = before) := by
  have verdict := insertReportedClient_accepted_iff before current oldValid valid oldRegistered oldUnique oldInvariant
    source target moved contract
  constructor
  · intro reducible
    have accepted := verdict.mpr reducible
    exact ⟨accepted, insertReportedClient_accepted_snapshot before current oldValid valid oldRegistered oldUnique oldInvariant
      source target moved contract accepted⟩
  · intro irreducible
    have rejected : (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved
        contract).accepted = false := by
      cases flag : (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved
          contract).accepted with
      | false => rfl
      | true => exact False.elim (irreducible (verdict.mp flag))
    exact ⟨rejected, insertReportedClient_rejected_snapshot before current oldRegistered oldUnique oldInvariant.1
      source target moved contract rejected⟩

/-- thm:dec, correctness of decremental maintenance, with rejection
confined to reported tree-edge deletions. -/
theorem delete_correct (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true) (moved : Option (List V))
    (contract : DeletionReportContract before.input current source target moved) :
    (HUreducible (collapseGraph current) none →
      (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved
        contract).accepted = true ∧
      (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved
        contract).snapshot.input = current ∧
      MaintainedInvariant current (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant
        source target edge moved contract).snapshot.loops ∧
      DominanceNested current (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant
        source target edge moved contract).snapshot.loops ∧
      ∃ oracle, collapse current = some oracle ∧
        (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved
          contract).snapshot.loops.headers = oracle.headers ∧
        TypesCountsExact current (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant
          source target edge moved contract).snapshot.loops oracle.bodies) ∧
    (¬ HUreducible (collapseGraph current) none →
      (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved
        contract).accepted = false ∧
      (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved
        contract).snapshot = before ∧
      ∃ nodes, moved = some nodes ∧ before.input.jungle.realTreeEdge source target) := by
  have verdict := removeReportedClient_accepted_iff before current oldValid valid oldRegistered oldUnique oldInvariant
    source target edge moved contract
  constructor
  · intro reducible
    have accepted := verdict.mpr reducible
    exact ⟨accepted, removeReportedClient_accepted_snapshot before current oldValid valid oldRegistered oldUnique oldInvariant
      source target edge moved contract accepted⟩
  · intro irreducible
    have rejected : (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target
        edge moved contract).accepted = false := by
      cases flag : (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target
          edge moved contract).accepted with
      | false => rfl
      | true => exact False.elim (irreducible (verdict.mp flag))
    have none := (executeSourceDeletionReported_none_iff before.input current oldValid valid oldRegistered oldUnique
      before.loops oldInvariant source target edge moved contract).mpr irreducible
    exact ⟨rejected, removeReportedClient_rejected_snapshot before current oldValid valid oldRegistered oldUnique oldInvariant
      source target edge moved contract rejected,
      executeSourceDeletionReported_none_reported_tree before.input current oldValid valid oldRegistered oldUnique before.loops
        oldInvariant source target edge moved contract none⟩

end LNF.Reducible
