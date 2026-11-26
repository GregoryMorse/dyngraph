module

public import LNF.Reducible.InsertionSourceRestartDisjoint

public section

/-!
The source restart is separated from the decreasing recomputation phase.
A query whose natural family avoids the omitted target subtree preserves
unchanged-edge entries and every arriving member. The accepted headed-target,
old-nonancestor case DERIVES this exclusion for source. The arriving entry
boundary remains explicit, pending the preceding recomputation induction.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual singleton repair preserves all unchanged-edge entries and ALL
arriving members if its current natural keys avoid the omitted target subtree.
Current tree entry closure derives every capture anchor from that endpoint
exclusion. No current HU, global candidate order or supplied anchor is needed.
The arriving unchanged-edge entry invariant remains an explicit hypothesis. -/
theorem repair_step_entries_except_of_natural_outside_target (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) source target)
    (outside : ∀ v, NaturalMembers I head v → ¬ I.jungle.Anc target v)
    {result : Overlay V} (success : repairStages I registered headers [head] overlay proper = some result) :
    NonbackEntriesExcept I (effectiveHeaders headers result.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  apply repair_step_entry_members_except_of_anchor I valid source target registered headers overlay proper head entries _ success
  intro outer key earlier natural member
  exact nonback_tree_anchor_except_key_outside I valid source target _ entries outer head key earlier
    natural.2.1 (outside key natural) member

/-- The accepted headed-target, OLD-nonancestor case DERIVES the source
restart's required endpoint exclusion from actual whole first-repair success.
Hence its literal source singleton preserves EVERY arriving unchanged-edge
entry and EVERY arriving member, even for a source loop outside M. The BEFORE
entry boundary is explicit; this does not assert the recomputation boundary
or the subsequent strict-ancestor induction has already been discharged. -/
theorem insertion_headed_clearing_source_step_entry_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {repaired : RepairResult V}
    (wholeSuccess : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some repaired)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders headers overlay.heads) source target)
    {result : Overlay V}
    (success : repairStages current registered headers [source] overlay proper = some result) :
    NonbackEntriesExcept current (effectiveHeaders headers result.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  have disjoint := insertion_headed_clearing_source_natural_moved_disjoint old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single notOldAncestor headed wholeSuccess
  apply repair_step_entries_except_of_natural_outside_target current valid source target registered headers overlay proper
    source entries _ success
  intro key natural movedBelow
  exact disjoint key ((subtree key).mpr movedBelow) natural

end LNF.Reducible
