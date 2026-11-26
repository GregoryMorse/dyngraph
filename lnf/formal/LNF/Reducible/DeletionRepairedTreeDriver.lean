module

public import LNF.Reducible.DeletionSeparatedDriver
import LNF.Reducible.DeletionRepairedForward

public section

/-! Complete corrected reported-TREE deletion action: actual repair, commit,
all current geometric cases, cached-class early guards, selection, shortcut
and release. The hypothesis is primitive old TREE/D1/D2/single deletion;
current geometry, repair/caller outcomes and desired forests are not inputs.
Original source/checker/papers and earlier counterexamples remain unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The complete candidate successful reported-TREE continuation partitions on the CURRENT ancestor test. The forward branch runs its previously verified real source continuation; the other branch runs the new two-order separated driver. These cases exhaust D2 tree geometry, with no current branch outcome supplied. -/
@[expose] def executeSourceDeletionRepairedTreeContinuation (old current : CollapseInputs V)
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
 : MaintainedState V :=
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  if inside : current.jungle.pre (some source) ≤ current.jungle.pre (some target) ∧
      current.jungle.post (some target) ≤ current.jungle.post (some source) then
    executeSourceDeletionRepairedForward old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree ((ancestor_iff_interval current.jungle source target).mpr inside) single success
  else
    have different : source ≠ target := by
      intro same
      subst target
      exact real_tree_irreflexive old.jungle source oldTree
    have notForward : ¬ current.jungle.Anc source target := fun ancestor => inside ((ancestor_iff_interval current.jungle source target).mp ancestor)
    have notReverse := deletion_tree_target_not_above_source old.jungle current.jungle source target oldTree
      (fun v => v ∈ moved) region oldSubtree parents
    executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target
      (decide (classify old.jungle source target = .forward)) ⟨different, notForward, notReverse⟩

/-- EVERY actual successful reported-TREE continuation has all current R1--R3, independently of current ancestry and interval order. Both source continuations compute their actual guard/selector/shortcut/release branches. -/
theorem executeSourceDeletionRepairedTreeContinuation_correct (old current : CollapseInputs V)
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
 :
    let final := executeSourceDeletionRepairedTreeContinuation old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  unfold executeSourceDeletionRepairedTreeContinuation
  dsimp only
  split
  · rename_i inside
    exact executeSourceDeletionRepairedForward_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree ((ancestor_iff_interval current.jungle source target).mpr inside) single success
  · rename_i outside
    have different : source ≠ target := by
      intro same
      subst target
      exact real_tree_irreflexive old.jungle source oldTree
    have notForward : ¬ current.jungle.Anc source target := fun ancestor => outside ((ancestor_iff_interval current.jungle source target).mp ancestor)
    have notReverse := deletion_tree_target_not_above_source old.jungle current.jungle source target oldTree
      (fun v => v ∈ moved) region oldSubtree parents
    have separated := And.intro different (And.intro notForward notReverse)
    have correct := executeSourceDeletionMaintainedRepairAwareSeparated_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success separated
    have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
    exact ⟨correct, forest_exact_dominance_nested current registered unique _ correct.1,
      maintained_types_counts_exact current registered unique _ correct⟩

/-- Complete corrected reported-TREE repair/commit/continuation action. Actual repair rejection returns NONE before commit; every successful overlay is committed and both current-geometry cases execute real source loops. The authoritative paper and Python are not changed. -/
@[expose] def executeSourceDeletionRepairedTree (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
 : Option (MaintainedState V) :=
  match success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents with
  | none => none
  | some result => some (executeSourceDeletionRepairedTreeContinuation (result := result) old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success)

/-- The complete corrected reported-TREE action rejects exactly current augmented HU irreducibility, before LNF commit. This does not assert graph/DFS transaction rollback. -/
theorem executeSourceDeletionRepairedTree_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
 :
    executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single = none ↔ ¬ HUreducible (collapseGraph current) none := by
  unfold executeSourceDeletionRepairedTree
  split
  · rename_i failed
    constructor
    · intro _ reducible
      obtain ⟨_, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state oldInvariant.1
        moved region parents reducible
      rw [failed] at success
      contradiction
    · intro _
      rfl
  · rename_i _result success
    have reducible := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
    constructor
    · intro impossible
      contradiction
    · intro irreducible
      exact False.elim (irreducible reducible)

/-- Full current R1--R3 for ANY actual accepted corrected reported-TREE deletion. No successful repair, current branch, NCA, pending list, shortcut or desired current forest is supplied. -/
theorem executeSourceDeletionRepairedTree_some_r1_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {final : MaintainedState V} (returned : executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single = some final) :
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  unfold executeSourceDeletionRepairedTree at returned
  split at returned
  · contradiction
  · rename_i result success
    have same := Option.some.inj returned
    rw [←same]
    exact executeSourceDeletionRepairedTreeContinuation_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success

/-- Current HU reducibility derives an actual accepted complete TREE deletion and its maintained invariant under primitive D1/D2/single-deletion hypotheses, with no current geometry outcome or successful execution supplied. -/
theorem executeSourceDeletionRepairedTree_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ final, executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single = some final ∧ MaintainedInvariant current final := by
  cases returned : executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single with
  | none =>
    have irreducible := (executeSourceDeletionRepairedTree_none_iff old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single).mp returned
    exact False.elim (irreducible reducible)
  | some final =>
    exact ⟨final, rfl, (executeSourceDeletionRepairedTree_some_r1_r2_r3 old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single returned).1⟩

end LNF.Reducible
