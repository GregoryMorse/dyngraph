module

public import LNF.Reducible.InsertionSourceLoopCompleteness

public section

/-!
Whole post-dispatch insertion forest-phase membership in the source-loop case.
The ACTUAL repair reconstructs EVERY current natural family, and the literal
enclosing phase is derived to skip. Full preceding caller/types/counts remain.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- BOTH actual post-dispatch forest phases have EXACT current natural
families at EVERY header in the source-loop case. The enclosing no-op and
payload identity are derived from real phase execution, not supplied. -/
theorem insertion_source_loop_adopting_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target = some result) (selfEdge : V → Bool) :
    ∀ head v, (TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v ↔
      NaturalMembers current head v) := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target success
  have skipped := insertion_rehangRepair_source_extension_skipped old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible repairRun sourceLoop
  dsimp only at skipped
  have overlaySame : repaired.overlay = after := Option.some.inj (skipped.symm.trans enclosingRun)
  subst after
  have identity : { repaired with overlay := repaired.overlay } = repaired := by cases repaired; rfl
  rw [identity] at same
  rw [same]
  exact insertion_source_loop_rehangRepair_members_exact old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible sourceLoop repairRun selfEdge

/-- Primitive current HU and source-loop geometry DERIVE the actual
accepted two-phase action and EVERY complete committed natural family.
No accepted current collapse, successful callee or completed map is an input. -/
theorem insertion_source_loop_adopting_hu_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) :
    ∃ result, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target = some result ∧
      ∀ head v, (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
        NaturalMembers current head v) := by
  obtain ⟨result, repairRun, _⟩ := insertion_source_loop_hu_repair_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible sourceLoop
  have actionRun : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some result := by
    rw [adoptingInsertionForestStages_some old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target repairRun]
    have skipped := insertion_rehangRepair_source_extension_skipped old current oldValid valid oldRegistered oldUnique
      registered state forest moved source target adopted subtree parents single reducible repairRun sourceLoop
    dsimp only at skipped
    rw [skipped]
    change some { result with overlay := result.overlay } = some result
    cases result
    rfl
  exact ⟨result, actionRun, insertion_source_loop_adopting_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible sourceLoop actionRun
    (fun h => current.edge h h)⟩

end LNF.Reducible
