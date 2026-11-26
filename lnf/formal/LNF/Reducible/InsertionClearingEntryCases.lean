module

public import LNF.Reducible.InsertionLocalOldAnchors
import LNF.Reducible.Noop
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Initial full-current entries for actual adopting insertion clearing cases.
A target unheaded by computed clearing makes the updated entry vacuous.
Old source-to-target ancestry instead derives that entry from the old tree
return and actual clearing equivalence. Full entries then survive the
ENTIRE actual first repair without current HU, for any order and repeats.
The general headed-target/nonancestor case remains a separate obligation.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The inserted pair cannot enter ANY family through an unheaded target.
Every other current nonback edge uses the unchanged-edge certificate. -/
theorem nonbackEntries_of_erased_target_none (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (free : headers target = none)
    (entries : NonbackEntriesExcept I headers source target) : NonbackEntries I headers := by
  intro outer a b edge nonback different member
  by_cases updated : a = source ∧ b = target
  · rcases updated with ⟨sameSource, sameTarget⟩
    subst a
    subst b
    exact False.elim (header_none_no_members headers target free outer member)
  · have erased : (withBackEdge I source target false).edge a b = true := by
      change (if a = source ∧ b = target then false else I.edge a b) = true
      rw [if_neg updated]
      exact edge
    exact entries outer a b erased nonback different member

/-- Primitive OLD source ancestry derives FULL current entries at the
literal computed clearing. Current target membership puts its outer above
the actual adopted source; D2 transports that outside ancestry into OLD.
The old tree source-to-target return then captures source in the old outer
family, and exact clearing retains it. No current HU or oracle is input. -/
theorem insertion_clearing_nonback_entries_of_old_source_ancestor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (oldBelow : old.jungle.Anc source target) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    NonbackEntries current (effectiveHeaders state.headers initial.heads) := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have entries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state forest
    moved region parents source target single
  have returned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  dsimp only at entries returned
  have sourceOutside : source ∉ moved := by
    intro movedSource
    have reverse := ((ancestor_iff_interval current.jungle target source).mp ((subtree source).mp movedSource)).1
    have forward := current.jungle.parent_strict target
    rw [adopted] at forward
    omega
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  intro outer a b edge nonback different member
  by_cases updated : a = source ∧ b = target
  · rcases updated with ⟨sameSource, sameTarget⟩
    subst a
    subst b
    have currentNatural := transitive_members_natural_of_links current (effectiveHeaders state.headers initial.heads) returned member
    have currentSource := real_tree_proper_ancestor_parent current.jungle adopted currentNatural.2.1 (Ne.symm currentNatural.1)
    have oldSource := (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents
      outer source sourceOutside).mpr currentSource
    have origin := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
      region parents outer target).mp member
    have oracleMember : TransitiveMembers oracle.headers outer target := by rw [← oldHeaders]; exact origin.2
    have oldNatural := collapse_members_return old oldValid oldRegistered oldUnique oldRun oracleMember
    have tree := tree_path_inside (configurationOfInput old oldValid) oldSource oldBelow
    have naturalSource : NaturalMembers old outer source := ⟨different, oldSource, reach_trans tree oldNatural.2.2⟩
    have oldMember : TransitiveMembers state.headers outer source := by
      rw [oldHeaders]
      exact natural_members_captured old oldRegistered oldUnique oldRun naturalSource
    exact (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
      region parents outer source).mpr ⟨origin.1, oldMember⟩
  · have erased : (withBackEdge current source target false).edge a b = true := by
      change (if a = source ∧ b = target then false else current.edge a b) = true
      rw [if_neg updated]
      exact edge
    exact entries outer a b erased nonback different member

/-- FULL initial entries survive the ENTIRE literal first repair and
retain EVERY inherited initial member. The actual whole payload derives
its real combined candidate run and output overlay; orders and repeats
are unrestricted. This is an explicit BEFORE entry hypothesis, not an
assumption that the returned forest or any component run is correct. -/
theorem rehangRepair_full_entry_members_from_clearing (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (initialEntries :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      NonbackEntries current (effectiveHeaders state.headers initial.heads))
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    NonbackEntries current (effectiveHeaders state.headers result.overlay.heads) ∧
      ∀ head v, TransitiveMembers (effectiveHeaders state.headers initial.heads) head v →
        TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) head v := by
  dsimp only at initialEntries ⊢
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    region parents success
  rw [same]
  exact repairStages_entry_members current valid registered state.headers candidates initial proper initialEntries executed

/-- A primitive OLD real-root target is necessarily unheaded by old R1.
The ACTUAL computed clear/lift pass preserves that NONE at this target,
regardless of affected-set emptiness, scan selection or current topology.
An unheaded output map or current collapse oracle is not assumed. -/
theorem insertion_clearing_target_none_of_old_root (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (target : V)
    (oldRoot : old.jungle.parent target = none) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    effectiveHeaders state.headers initial.heads target = none := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  have oldFree : state.headers target = none := by
    cases link : state.headers target with
    | none => rfl
    | some parent =>
      have ancestry := (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry target parent link
      have smaller := strict target parent link
      cases ancestry with
      | refl => omega
      | tail _ tree =>
        change old.jungle.parent target = some _ at tree
        rw [oldRoot] at tree
        contradiction
  change effectiveHeaders state.headers
    (clearPass old.jungle current.jungle state.headers strict affected
      (clearingVertices old.vertices moved affected) emptyOverlay).heads target = none
  rw [clearPass_effective]
  by_cases scanned : target ∈ clearingVertices old.vertices moved affected
  · rw [if_pos scanned]
    unfold clearLift
    rw [oldFree, clearClimb_none]
  · rw [if_neg scanned]
    exact oldFree

end LNF.Reducible
