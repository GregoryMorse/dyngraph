module

public import LNF.Reducible.InsertionEnclosingClosure
import LNF.Reducible.DeletionEnclosingLocality
import LNF.Reducible.InsertionComposedCounts
import LNF.Reducible.InsertionComposedTypes
import LNF.Reducible.InsertionEnclosingCommit
import LNF.Reducible.InsertionEnclosingValidation
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Conditional assembly of the ACTUAL adopting insertion's complete invariant.
The whole shared repair walk still has to establish the explicit entry/back
boundary certificates below. They are not hidden in a current oracle or
desired output-state assumption, and this file does NOT discharge that walk.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- From the EXPLICIT unresolved repair entry/back boundary, actual
whole two-phase success DERIVES current HU and the COMPLETE committed
maintained invariant in EVERY adopting TREE case. All component runs,
target-entry/natural validation facts, the current collapse oracle, every
canonical header/type and exact counters are derived internally.
This is conditional assembly, NOT a proof of the shared-walk boundary. -/
theorem adoptingInsertionForestStages_certified_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (repairBoundary : ∀ repaired,
      rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = some repaired →
      NonbackEntriesExcept current (effectiveHeaders state.headers repaired.overlay.heads) source target ∧
        SaturatedBackMembers current (effectiveHeaders state.headers repaired.overlay.heads))
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have different : source ≠ target := by
    have earlier := current.jungle.parent_strict target
    rw [adopted] at earlier
    intro equal
    rw [equal] at earlier
    omega
  have targetMoved := (subtree target).mpr (ancestor_refl current.jungle target)
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents source target success
  have boundary := repairBoundary repaired repairRun
  have proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state oldInvariant.1
    moved (Or.inr ⟨target, subtree⟩) parents repairRun
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique
    registered state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents
    (single_insertion_edge_superset old current source target single) repairRun
  have targetEntry := insertion_rehangRepair_target_entry_of_success old current oldValid valid oldRegistered oldUnique
    registered state oldInvariant.1 moved source target adopted subtree parents single repairRun
  have accepted := insertionEnclosingStages_current_acceptance current valid registered unique state.headers repaired.overlay
    proper source target returned targetEntry boundary.1 boundary.2 enclosingRun
  have families := insertionEnclosingStages_natural_exact current valid registered state.headers repaired.overlay
    proper source target returned targetEntry boundary.1 boundary.2 enclosingRun
  have afterLinks := insertionEnclosingStages_validated_links current valid registered state.headers repaired.overlay
    proper source target returned targetEntry enclosingRun
  obtain ⟨oracle, oracleRun, types⟩ := adoptingInsertionForestStages_oracle_types old current oldValid valid oldRegistered
    oldUnique registered sameRegistry state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents
    source target different targetMoved single accepted.2 success
  have actualStrict := properEffective_strict current.jungle state.headers after afterLinks.1
  have oracleStrict := collapse_header_strict current registered unique oracleRun
  have effectiveEquals : effectiveHeaders state.headers after.heads = oracle.headers := by
    funext vertex
    apply header_value_ext_of_members current.jungle _ _ actualStrict (fun v p link => oracleStrict p v link) vertex
    intro outer
    exact (families outer vertex).trans (collapse_members_iff_natural current valid registered unique oracleRun outer vertex).symm
  have realization := adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state
    oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents source target success (fun h => current.edge h h)
  have headers : (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
    rw [realization, same]
    exact effectiveEquals
  have exactCounts := adoptingInsertionForestStages_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry
    state oldInvariant.1 oldInvariant.2 moved (Or.inr ⟨target, subtree⟩) parents source target success (fun h => current.edge h h)
  exact ⟨accepted.2, ⟨oracle, oracleRun, headers, types⟩, exactCounts⟩

end LNF.Reducible
