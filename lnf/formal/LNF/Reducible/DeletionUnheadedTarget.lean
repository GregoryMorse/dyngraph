module

public import LNF.Reducible.DeletionTreeGeometry
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.Parent

@[expose] public section

/-! Exact successful repaired TREE-deletion state when the target is
unheaded. The last-use contribution certificate forces every extra onto the
target's chain; D2 excludes extras headed by the target itself. This proves
R1--R3 for the source's literal back-cross/target-unheaded fast return,
deriving current acceptance and arrays from actual repair and primitive data. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- An unheaded target leaves no place for an extra repair family. A desired
current header map is not assumed: equality is derived from actual repair,
its current natural lower bound and the last deleted-edge certificate. -/
theorem deletion_rehangRepair_unheaded_target_headers (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (unheaded : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = none)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  classical
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have noBackward := deletion_tree_target_not_above_source old.jungle current.jungle source target oldTree
    (fun v => v ∈ moved) region oldSubtree parents
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) (collapse_header_strict current registered unique run)
  intro head v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
        state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
      have sourceBelow : current.jungle.Anc head source := boundary.1.2.1.1
      rw [same] at sourceBelow
      exact noBackward sourceBelow
    · obtain ⟨parent, link⟩ := transitive_members_has_parent committed.headers nested.2
      rw [unheaded] at link
      cases link
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

/-- Full current accepted forest, types and counters follow from the actual
unheaded-target guard, success and primitive old TREE/D2 deletion data. -/
theorem deletion_rehangRepair_unheaded_target_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (unheaded : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = none) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have different : source ≠ target := by
    intro same
    rw [← same] at oldTree
    exact real_tree_irreflexive old.jungle source oldTree
  refine ⟨⟨oracle, run, deletion_rehangRepair_unheaded_target_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree oldSubtree single success unheaded run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant.1
      moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success

/-- Literal source fast dispatch after repair and before normal header
selection: SELF, old wasForward/back-cross-unheaded, and source loop-free.
NONE indicates that the normal source continuation is still required. -/
def executeDeletionPostRepairEarlyGuards (J : Jungle V) (state : MaintainedState V)
    (source target : V) (wasForward : Bool) : Option (MaintainedState V) :=
  if source = target then some (maintainSelfEdge state source false)
  else if wasForward = true ∨ (sourceDeletionBackCross J source target = true ∧ state.headers target = none) then some state
  else if state.headers source = none ∧ (state.types source = .nonheader ∨ state.types source = .self) then some state
  else none

/-- The literal interval-gap and unheaded-target guards return all arrays
unchanged after the excluded self case, independently of later loop-free tests. -/
theorem executeDeletionPostRepairEarlyGuards_backcross_unheaded (J : Jungle V) (state : MaintainedState V)
    (source target : V) (different : source ≠ target) (wasForward : Bool)
    (gap : sourceDeletionBackCross J source target = true) (unheaded : state.headers target = none) :
    executeDeletionPostRepairEarlyGuards J state source target wasForward = some state := by
  simp [executeDeletionPostRepairEarlyGuards, different, gap, unheaded]

/-- Complete literal successful repaired-tree back-cross/unheaded fast
return, including old wasForward=false and current R1--R3. Current acceptance
and the committed whole map/type/count semantics are derived internally. -/
theorem deletion_rehangRepair_backcross_unheaded_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (unheaded : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = none)
    (gap : sourceDeletionBackCross current.jungle source target = true) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let wasForward := decide (classify old.jungle source target = .forward)
    wasForward = false ∧ executeDeletionPostRepairEarlyGuards current.jungle committed source target wasForward = some committed ∧
      MaintainedInvariant current committed ∧ DominanceNested current committed ∧
      ∃ oracle, collapse current = some oracle ∧ committed.headers = oracle.headers ∧ TypesCountsExact current committed oracle.bodies := by
  dsimp only
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have invariant := deletion_rehangRepair_unheaded_target_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success unheaded
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨by simp [oldClass], executeDeletionPostRepairEarlyGuards_backcross_unheaded current.jungle _ source target different _ gap unheaded,
    invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
