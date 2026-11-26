module

public import LNF.Reducible.InsertionEnclosingAcceptance

public section

/-!
The actual adopting TREE branch's two forest phases, in source order:
whole rehangRepair, literal eff(target)/climb/guard enclosing extension,
then return the same demotion payload with the final overlay.
Preceding driver guards, commit/client behavior and full R1 remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The literal post-dispatch forest action. Each real NONE propagates;
the same repair demotions are retained while enclosing writes update only
its overlay. No current oracle, desired forest or accepted phase is input. -/
@[expose] def adoptingInsertionForestStages (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) :
    Option (RepairResult V) :=
  match repairRun : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents with
  | none => none
  | some repaired =>
    let proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun
    match insertionEnclosingStages current state.headers repaired.overlay proper source target with
    | none => none
    | some after => some { repaired with overlay := after }

/-- An actual first-phase rejection propagates before the enclosing phase. -/
theorem adoptingInsertionForestStages_none (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    (failed : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = none) :
    adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = none := by
  unfold adoptingInsertionForestStages
  split
  · rfl
  · rename_i repaired executed
    rw [failed] at executed
    contradiction

/-- Given a real repair outcome, the action is exactly the literal
enclosing Option mapped into that same repair payload. -/
theorem adoptingInsertionForestStages_some (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {repaired : RepairResult V}
    (executed : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired) :
    adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target =
      (insertionEnclosingStages current state.headers repaired.overlay
        (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents executed)
        source target).map (fun after => { repaired with overlay := after }) := by
  unfold adoptingInsertionForestStages
  split
  · rename_i failed
    rw [executed] at failed
    contradiction
  · rename_i actual found
    have same : actual = repaired := Option.some.inj (found.symm.trans executed)
    subst actual
    dsimp only
    cases insertionEnclosingStages current state.headers repaired.overlay
        (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents executed) source target <;> rfl

/-- Every actual successful action DERIVES BOTH real phase executions and
its exact payload update. Intermediate success and correct final maps
are not supplied; the returned demotions are the original repair's. -/
theorem adoptingInsertionForestStages_result (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∃ repaired, ∃ executed : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired,
      ∃ after, insertionEnclosingStages current state.headers repaired.overlay
        (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents executed)
        source target = some after ∧ final = { repaired with overlay := after } := by
  have first : ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired := by
    cases repairRun : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents with
    | none =>
      rw [adoptingInsertionForestStages_none old current oldRegistered oldUnique registered state forest moved region parents source target repairRun] at success
      contradiction
    | some repaired => exact ⟨repaired, rfl⟩
  obtain ⟨repaired, repairRun⟩ := first
  rw [adoptingInsertionForestStages_some old current oldRegistered oldUnique registered state forest moved region parents source target repairRun] at success
  have second : ∃ after, insertionEnclosingStages current state.headers repaired.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun) source target = some after := by
    cases enclosingRun : insertionEnclosingStages current state.headers repaired.overlay
        (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun) source target with
    | none =>
      have impossible : (none : Option (RepairResult V)) = some final := by
        simpa only [enclosingRun, Option.map_none] using success
      contradiction
    | some after => exact ⟨after, rfl⟩
  obtain ⟨after, enclosingRun⟩ := second
  have same : final = { repaired with overlay := after } := (Option.some.inj
    (by simpa only [enclosingRun, Option.map_some] using success)).symm
  exact ⟨repaired, repairRun, after, enclosingRun, same⟩

/-- Primitive current HU yields an ACTUAL accepted complete two-phase
forest action in every target-read and guard branch, with proper final
links and current returns. Neither accepted repair/extension nor a
desired current map or static oracle is a premise. -/
theorem adoptingInsertionForestStages_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      ProperEffective current.jungle state.headers final.overlay ∧ OldReturnLinks current current state.headers final.overlay := by
  obtain ⟨repaired, repairRun⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents hu
  obtain ⟨after, enclosingRun, afterProper, afterReturns⟩ := insertion_rehangRepair_enclosing_hu_accepts old current oldValid valid
    oldRegistered oldUnique registered state forest moved source target adopted subtree parents single hu repairRun
  refine ⟨{ repaired with overlay := after }, ?_, afterProper, afterReturns⟩
  have executed := adoptingInsertionForestStages_some old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents source target repairRun
  rw [enclosingRun] at executed
  exact executed

/-- Every actual rejection of either post-dispatch forest phase proves
non-HU current input. This is not yet the full driver's verdict theorem. -/
theorem adoptingInsertionForestStages_rejection_not_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (rejected : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = none) : ¬ HUreducible (collapseGraph current) none := by
  intro hu
  obtain ⟨final, accepted, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu
  rw [rejected] at accepted
  contradiction

/-- Every actual final inherited family member has a current real return
after BOTH forest phases. The missing-member/whole R1 direction, commit
types/counts, preceding guards and full caller remain separate. -/
theorem adoptingInsertionForestStages_member_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) {head v : V}
    (member : TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) head v) : NaturalMembers current head v := by
  obtain ⟨actual, executed, _, returned⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu
  have same : actual = final := Option.some.inj (executed.symm.trans success)
  subst actual
  exact transitive_members_natural_of_links current _ returned member

end LNF.Reducible
