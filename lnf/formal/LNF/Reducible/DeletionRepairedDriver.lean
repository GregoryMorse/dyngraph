module

public import LNF.Reducible.DeletionRepairedCompleteness
import LNF.Reducible.DeletionFixedDriver
import LNF.Reducible.DeletionUnheadedTarget
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionSweepGroups

public section

/-! Integration of the unapplied repair-aware deletion continuation.
Successful repair determines all current types before source dissolution;
computed source decisions, not desired outputs, drive the executable. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- At ANY queried header the actual source initial dissolution is an identity after successful non-self repair. An empty scan and a repaired REDUCIBLE type are incompatible, by real current back sources; no nonempty scan or current forest is supplied. -/
theorem deletion_rehangRepair_dissolution_identity (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    applyDeletionDissolution current query head committed = committed := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have types := deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant.1 moved region parents source target different targetMoved single success oracleRun
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have scan := deletionInitialSweepSeeds_empty_iff current valid registered query head committed.headers geometry.1 geometry.2
    boundary.1 boundary.2 (fun _ => rfl)
  unfold applyDeletionDissolution applyDeletionDissolutionFromScan
  apply if_neg
  rintro ⟨empty, reducible⟩
  have oracleReducible : oracle.types head = .reducible := (types head).symm.trans reducible
  obtain ⟨vertex, edge, back⟩ := (collapse_reducible_type_iff_back current valid registered unique oracleRun head).mp oracleReducible
  have guard := (staticBack_iff current vertex head).mp back
  exact scan.mp empty vertex ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle head, edge⟩⟩

/-- Every actual normal continuation after successful repair preserves the entire repaired type array and retains exact counters, at ANY selected header. Header completeness is a separate obligation. -/
theorem deletion_rehangRepair_normal_types_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V) (remaining : List V)
    (guarded : ∀ key, key ∈ remaining → (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers key = some head)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
      let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
      ¬ DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] remaining)) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let final := executeSourceDeletionMaintainedNormal current registered head committed remaining geometry.1 guarded notStop
    final.types = committed.types ∧ CountsExact current.vertices final := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unchanged := deletion_rehangRepair_dissolution_identity old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target different targetMoved single success head
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have counts := rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1
    oldInvariant.2 moved region parents success
  exact ⟨(executeSourceDeletionMaintainedNormal_types current registered head committed remaining geometry.1 guarded notStop).trans
    (congrArg (fun value : MaintainedState V => value.types) unchanged),
    executeSourceDeletionMaintainedNormal_counts_exact current registered unique head committed remaining geometry.1 guarded notStop counts⟩

/-- The existing total maintained continuation satisfies full current R1--R3 at the computed common header under BOTH actual first-shortcut outcomes. No shortcut outcome, completed run, nonempty scan or current forest is supplied. -/
theorem deletion_rehangRepair_common_total_invariant (old current : CollapseInputs V)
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
    (gap : sourceDeletionBackCross current.jungle source target = true)
 :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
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
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  classical
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  have shape := initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run current registered query head head initial shape
  by_cases stop : DeletionSweepShortcut current.jungle initial
  · have same := (deletionAscentRun_same_head_iff shape run).mpr stop
    rw [executeSourceDeletionMaintainedFixedNormal_same current valid registered head committed [query source] geometry.1 guarded same,
      executeSourceDeletionMaintainedFirstShortcut_eq current valid head committed [query source] geometry.1 guarded (by simp) stop]
    exact deletion_rehangRepair_common_first_shortcut_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target single success targetMoved head found gap stop
  · rw [executeSourceDeletionMaintainedFixedNormal_different current valid registered head committed [query source] geometry.1 guarded stop]
    exact (deletion_rehangRepair_common_maintained_normal_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target targetMoved single success head found gap stop).1

/-- Total candidate continuation for the reported-TREE interval-gap branch. It executes the actual cached-class early guards, the proposed repair-aware selector, and the EXISTING total source ascent/both release modes. The authoritative selector and Python remain unchanged. -/
def executeSourceDeletionMaintainedRepairAwareGap (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (state : MaintainedState V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (source target : V) (wasForward : Bool)
    (gap : sourceDeletionBackCross I.jungle source target = true) : MaintainedState V :=
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  match executeDeletionPostRepairEarlyGuards I.jungle state source target wasForward with
  | some updated => updated
  | none =>
    match selected : chooseDeletionHeaderRepairAware I.jungle state.headers strict source target true
        (sourceDeletionBackCross I.jungle source target) with
    | none => state
    | some (head, remaining) => executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper
        (chooseDeletionHeaderRepairAware_guard I.jungle state.headers strict (fun v p link => (proper v p link).1)
          source target head remaining gap selected).2.2

/-- EVERY successful reported-TREE interval-gap continuation has full current R1--R3: old classification is computed, real early guards and corrected selection execute, NONE/SOME and BOTH shortcut/release outcomes are internal. No selected head, pending list, branch outcome, accepted current collapse or desired output forest is supplied. -/
theorem executeSourceDeletionMaintainedRepairAwareGap_correct (old current : CollapseInputs V)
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
    (gap : sourceDeletionBackCross current.jungle source target = true) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let wasForward := decide (classify old.jungle source target = .forward)
    MaintainedInvariant current
      (executeSourceDeletionMaintainedRepairAwareGap current valid registered committed geometry.1 source target wasForward gap) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have flag : decide (classify old.jungle source target = .forward) = false := by simp [oldClass]
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  by_cases unheadedTarget : committed.headers target = none
  · have correct := deletion_rehangRepair_backcross_unheaded_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success unheadedTarget gap
    have returned : executeSourceDeletionMaintainedRepairAwareGap current valid registered committed geometry.1 source target
        (decide (classify old.jungle source target = .forward)) gap = committed := by
      simp [executeSourceDeletionMaintainedRepairAwareGap, flag, executeDeletionPostRepairEarlyGuards, different, gap, unheadedTarget]
    rw [returned]
    exact correct.2.2.1
  · by_cases unheadedSource : committed.headers source = none ∧ (committed.types source = .nonheader ∨ committed.types source = .self)
    · have returned : executeSourceDeletionMaintainedRepairAwareGap current valid registered committed geometry.1 source target
          (decide (classify old.jungle source target = .forward)) gap = committed := by
        simp [executeSourceDeletionMaintainedRepairAwareGap, flag, executeDeletionPostRepairEarlyGuards, different, gap, unheadedTarget, unheadedSource]
      rw [returned]
      exact deletion_rehangRepair_source_unheaded_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
        state oldInvariant moved region parents source target single success different targetMoved unheadedSource.1
    · have earlyNone : executeDeletionPostRepairEarlyGuards current.jungle committed source target
          (decide (classify old.jungle source target = .forward)) = none := by
        simp [executeDeletionPostRepairEarlyGuards, flag, different, gap, unheadedTarget, unheadedSource]
      unfold executeSourceDeletionMaintainedRepairAwareGap
      dsimp only
      rw [earlyNone]
      dsimp only
      split
      · rename_i selected
        rw [gap, chooseDeletionHeaderRepairAware_backcross] at selected
        change (nearestCommonHeader current.jungle committed.headers geometry.2 source target).map
          (fun head => (head, [findLoopHead current.jungle committed.headers geometry.2 source head])) = none at selected
        have noCommon : nearestCommonHeader current.jungle committed.headers geometry.2 source target = none := by
          cases found : nearestCommonHeader current.jungle committed.headers geometry.2 source target with
          | none => rfl
          | some head => simp only [found, Option.map_some, Option.some_ne_none] at selected
        exact deletion_rehangRepair_common_none_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
          state oldInvariant moved region parents source target single success targetMoved noCommon
      · rename_i head remaining selected
        obtain ⟨found, pending, guarded⟩ := chooseDeletionHeaderRepairAware_guard current.jungle committed.headers geometry.2
          (fun v p link => (geometry.1 v p link).1) source target head remaining gap selected
        subst remaining
        exact deletion_rehangRepair_common_total_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
          state oldInvariant moved region parents source target targetMoved single success head found gap

/-- Explicit paper R1, R2 and semantic R3 for the SAME all-branches corrected TREE-gap post-repair caller. -/
theorem executeSourceDeletionMaintainedRepairAwareGap_r1_r2_r3 (old current : CollapseInputs V)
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
    (gap : sourceDeletionBackCross current.jungle source target = true) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let wasForward := decide (classify old.jungle source target = .forward)
    let final := executeSourceDeletionMaintainedRepairAwareGap current valid registered committed geometry.1 source target wasForward gap
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  have correct := executeSourceDeletionMaintainedRepairAwareGap_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success gap
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨correct.1, forest_exact_dominance_nested current registered unique _ correct.1,
    maintained_types_counts_exact current registered unique _ correct⟩

/-- Actual total repair/commit/continuation action for the unapplied corrected reported-TREE interval-gap branch. Repair rejection returns NONE before commit; success commits its actual overlay and executes the cached-class candidate driver. No current oracle or selected branch is computed or supplied as a correctness assumption. -/
def executeSourceDeletionRepairedTreeGap (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (gap : sourceDeletionBackCross current.jungle source target = true) : Option (MaintainedState V) :=
  match success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents with
  | none => none
  | some result =>
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
      moved region parents success (fun h => current.edge h h)
    some (executeSourceDeletionMaintainedRepairAwareGap current valid registered committed geometry.1 source target
      (decide (classify old.jungle source target = .forward)) gap)

/-- Exact rejection classification for the ACTUAL repair/commit/continuation action: NONE iff the current augmented graph fails HU reducibility. It follows the actual repair result and cannot commit on rejection. -/
theorem executeSourceDeletionRepairedTreeGap_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (gap : sourceDeletionBackCross current.jungle source target = true) :
    executeSourceDeletionRepairedTreeGap old current valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents source target gap = none ↔ ¬ HUreducible (collapseGraph current) none := by
  unfold executeSourceDeletionRepairedTreeGap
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

/-- ANY successful return of the actual corrected TREE-gap repair/commit/caller has full current R1--R3. The repair result, selector result and shortcut outcomes are internal, rather than inputs. -/
theorem executeSourceDeletionRepairedTreeGap_some_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    {final : MaintainedState V}
    (returned : executeSourceDeletionRepairedTreeGap old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target gap = some final) :
    MaintainedInvariant current final := by
  unfold executeSourceDeletionRepairedTreeGap at returned
  split at returned
  · contradiction
  · rename_i result success
    have same := Option.some.inj returned
    rw [← same]
    exact executeSourceDeletionMaintainedRepairAwareGap_correct old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success gap

/-- Full explicit paper R1--R3 for ANY actual accepted corrected TREE-gap deletion, including the repair/commit stage and all caller branches. -/
theorem executeSourceDeletionRepairedTreeGap_r1_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    {final : MaintainedState V}
    (returned : executeSourceDeletionRepairedTreeGap old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target gap = some final) :
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  have correct := executeSourceDeletionRepairedTreeGap_some_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single gap returned
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨correct.1, forest_exact_dominance_nested current registered unique _ correct.1,
    maintained_types_counts_exact current registered unique _ correct⟩

/-- Primitive current HU reducibility derives an ACTUAL accepted execution and its full maintained invariant, without a supplied successful repair or caller result. -/
theorem executeSourceDeletionRepairedTreeGap_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ final, executeSourceDeletionRepairedTreeGap old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target gap = some final ∧ MaintainedInvariant current final := by
  cases returned : executeSourceDeletionRepairedTreeGap old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents source target gap with
  | none =>
    have irreducible := (executeSourceDeletionRepairedTreeGap_none_iff old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant moved region parents source target single gap).mp returned
    exact False.elim (irreducible reducible)
  | some final =>
    exact ⟨final, rfl, executeSourceDeletionRepairedTreeGap_some_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single gap returned⟩

end LNF.Reducible
