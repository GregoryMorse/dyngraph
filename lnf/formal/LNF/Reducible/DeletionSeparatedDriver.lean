module

public import LNF.Reducible.DeletionSeparatedCompleteness
import LNF.Reducible.DeletionFixedDriver
import LNF.Reducible.DeletionUnheadedTarget

public section

/-! Full corrected reported-TREE repair/commit/caller for separated endpoints
in BOTH DFS interval orders. Literal current interval-gap early guards and
old saved classification still execute; the actual candidate selector is
proved to compute NCA in either order. No caller/repair/shortcut output is
supplied as a correctness premise. Original audited sources remain unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The existing total maintained continuation satisfies full current R1--R3 at the computed common header under BOTH actual first-shortcut outcomes. No shortcut outcome, completed run, nonempty scan or current forest is supplied. -/
theorem deletion_rehangRepair_separated_common_total_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
 :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    MaintainedInvariant current
      (executeSourceDeletionMaintainedFixedNormal current valid registered head committed [query source] geometry.1 guarded) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  classical
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  have shape := initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run current registered query head head initial shape
  by_cases stop : DeletionSweepShortcut current.jungle initial
  · have same := (deletionAscentRun_same_head_iff shape run).mpr stop
    rw [executeSourceDeletionMaintainedFixedNormal_same current valid registered head committed [query source] geometry.1 guarded same,
      executeSourceDeletionMaintainedFirstShortcut_eq current valid head committed [query source] geometry.1 guarded (by simp) stop]
    exact deletion_rehangRepair_separated_common_first_shortcut_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target single success targetMoved head found separated stop
  · rw [executeSourceDeletionMaintainedFixedNormal_different current valid registered head committed [query source] geometry.1 guarded stop]
    exact (deletion_rehangRepair_separated_common_maintained_normal_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target targetMoved single success head found separated stop).1

/-- Total candidate continuation for the reported-TREE separated-endpoint branch. It executes the actual cached-class early guards, the proposed repair-aware selector, and the EXISTING total source ascent/both release modes. The authoritative selector and Python remain unchanged. -/
@[expose] def executeSourceDeletionMaintainedRepairAwareSeparated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (state : MaintainedState V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (source target : V) (wasForward : Bool)
    (separated : source ≠ target ∧ ¬ I.jungle.Anc source target ∧ ¬ I.jungle.Anc target source) : MaintainedState V :=
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  match executeDeletionPostRepairEarlyGuards I.jungle state source target wasForward with
  | some updated => updated
  | none =>
    match selected : chooseDeletionHeaderRepairAware I.jungle state.headers strict source target true
        (sourceDeletionBackCross I.jungle source target) with
    | none => state
    | some (head, remaining) => executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper
        (chooseDeletionHeaderRepairAware_separated_guard I.jungle state.headers strict (fun v p link => (proper v p link).1)
          source target head remaining separated selected).2.2

/-- EVERY successful reported-TREE separated-endpoint continuation has full current R1--R3: old classification is computed, real early guards and corrected selection execute, NONE/SOME and BOTH shortcut/release outcomes are internal. No selected head, pending list, branch outcome, accepted current collapse or desired output forest is supplied. -/
theorem executeSourceDeletionMaintainedRepairAwareSeparated_correct (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let wasForward := decide (classify old.jungle source target = .forward)
    MaintainedInvariant current
      (executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target wasForward separated) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have flag : decide (classify old.jungle source target = .forward) = false := by simp [oldClass]
  have different := separated.1
  by_cases targetGuard : sourceDeletionBackCross current.jungle source target = true ∧ committed.headers target = none
  · have correct := deletion_rehangRepair_backcross_unheaded_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success targetGuard.2 targetGuard.1
    have returned : executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target
        (decide (classify old.jungle source target = .forward)) separated = committed := by
      simp [executeSourceDeletionMaintainedRepairAwareSeparated, flag, executeDeletionPostRepairEarlyGuards, different, targetGuard]
    rw [returned]
    exact correct.2.2.1
  · by_cases sourceGuard : committed.headers source = none ∧ (committed.types source = .nonheader ∨ committed.types source = .self)
    · have returned : executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target
          (decide (classify old.jungle source target = .forward)) separated = committed := by
        simp [executeSourceDeletionMaintainedRepairAwareSeparated, flag, executeDeletionPostRepairEarlyGuards, different, targetGuard, sourceGuard]
      rw [returned]
      exact deletion_rehangRepair_source_unheaded_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
        state oldInvariant moved region parents source target single success different targetMoved sourceGuard.1
    · have earlyNone : executeDeletionPostRepairEarlyGuards current.jungle committed source target
          (decide (classify old.jungle source target = .forward)) = none := by
        simp [executeDeletionPostRepairEarlyGuards, flag, different, targetGuard, sourceGuard]
      unfold executeSourceDeletionMaintainedRepairAwareSeparated
      dsimp only
      rw [earlyNone]
      dsimp only
      split
      · rename_i selected
        rw [chooseDeletionHeaderRepairAware_separated current.jungle _ _
          (fun v p link => (geometry.1 v p link).1) source target separated] at selected
        change (nearestCommonHeader current.jungle committed.headers geometry.2 source target).map
          (fun head => (head, [findLoopHead current.jungle committed.headers geometry.2 source head])) = none at selected
        have noCommon : nearestCommonHeader current.jungle committed.headers geometry.2 source target = none := by
          cases found : nearestCommonHeader current.jungle committed.headers geometry.2 source target with
          | none => rfl
          | some head => simp only [found, Option.map_some, Option.some_ne_none] at selected
        exact deletion_rehangRepair_common_none_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
          state oldInvariant moved region parents source target single success targetMoved noCommon
      · rename_i head remaining selected
        obtain ⟨found, pending, guarded⟩ := chooseDeletionHeaderRepairAware_separated_guard current.jungle committed.headers geometry.2
          (fun v p link => (geometry.1 v p link).1) source target head remaining separated selected
        subst remaining
        exact deletion_rehangRepair_separated_common_total_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
          state oldInvariant moved region parents source target targetMoved single success head found separated

/-- Explicit paper R1, R2 and semantic R3 for the SAME all-branches corrected TREE separated-endpoint post-repair caller. -/
theorem executeSourceDeletionMaintainedRepairAwareSeparated_r1_r2_r3 (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let wasForward := decide (classify old.jungle source target = .forward)
    let final := executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target wasForward separated
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  have correct := executeSourceDeletionMaintainedRepairAwareSeparated_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success separated
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨correct.1, forest_exact_dominance_nested current registered unique _ correct.1,
    maintained_types_counts_exact current registered unique _ correct⟩

/-- Actual total repair/commit/continuation action for the unapplied corrected reported-TREE separated-endpoint branch. Repair rejection returns NONE before commit; success commits its actual overlay and executes the cached-class candidate driver. No current oracle or selected branch is computed or supplied as a correctness assumption. -/
def executeSourceDeletionRepairedTreeSeparated (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source) : Option (MaintainedState V) :=
  match success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents with
  | none => none
  | some result =>
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
      moved region parents success (fun h => current.edge h h)
    some (executeSourceDeletionMaintainedRepairAwareSeparated current valid registered committed geometry.1 source target
      (decide (classify old.jungle source target = .forward)) separated)

/-- Exact rejection classification for the ACTUAL repair/commit/continuation action: NONE iff the current augmented graph fails HU reducibility. It follows the actual repair result and cannot commit on rejection. -/
theorem executeSourceDeletionRepairedTreeSeparated_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source) :
    executeSourceDeletionRepairedTreeSeparated old current valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents source target separated = none ↔ ¬ HUreducible (collapseGraph current) none := by
  unfold executeSourceDeletionRepairedTreeSeparated
  split
  · rename_i failed
    constructor
    · intro _ reducible
      obtain ⟨result, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state oldInvariant.1
        moved region parents reducible
      rw [failed] at success
      contradiction
    · intro _
      rfl
  · rename_i result success
    have reducible := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
    constructor
    · intro impossible
      contradiction
    · intro irreducible
      exact False.elim (irreducible reducible)

/-- ANY successful return of the actual corrected TREE separated-endpoint repair/commit/caller has full current R1--R3. The repair result, selector result and shortcut outcomes are internal, rather than inputs. -/
theorem executeSourceDeletionRepairedTreeSeparated_some_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {final : MaintainedState V}
    (returned : executeSourceDeletionRepairedTreeSeparated old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target separated = some final) :
    MaintainedInvariant current final := by
  unfold executeSourceDeletionRepairedTreeSeparated at returned
  split at returned
  · contradiction
  · rename_i result success
    have same := Option.some.inj returned
    rw [← same]
    exact executeSourceDeletionMaintainedRepairAwareSeparated_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success separated

/-- Full explicit paper R1--R3 for ANY actual accepted corrected TREE separated-endpoint deletion, including the repair/commit stage and all caller branches. -/
theorem executeSourceDeletionRepairedTreeSeparated_r1_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {final : MaintainedState V}
    (returned : executeSourceDeletionRepairedTreeSeparated old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target separated = some final) :
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  have correct := executeSourceDeletionRepairedTreeSeparated_some_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single separated returned
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨correct.1, forest_exact_dominance_nested current registered unique _ correct.1,
    maintained_types_counts_exact current registered unique _ correct⟩

/-- Primitive current HU reducibility derives an ACTUAL accepted execution and its full maintained invariant, without a supplied successful repair or caller result. -/
theorem executeSourceDeletionRepairedTreeSeparated_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ final, executeSourceDeletionRepairedTreeSeparated old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target separated = some final ∧ MaintainedInvariant current final := by
  cases returned : executeSourceDeletionRepairedTreeSeparated old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target separated with
  | none =>
    have irreducible := (executeSourceDeletionRepairedTreeSeparated_none_iff old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant moved region parents source target single separated).mp returned
    exact False.elim (irreducible reducible)
  | some final =>
    exact ⟨final, rfl, executeSourceDeletionRepairedTreeSeparated_some_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single separated returned⟩

end LNF.Reducible
