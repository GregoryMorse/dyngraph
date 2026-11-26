module

public import LNF.Reducible.DeletionRootDriver
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionSweepGroups

public section

/-! Literal initial source dissolution: the real surviving-back scan,
REDUCIBLE test, SELF/NONHEADER fallback and local counter arithmetic. On a
fixed jungle, the computed common header contains the only possibly lost
back-edge target. Current comparison executions are derived by callers. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The body-sustaining deleted back edge targets the computed inclusive
nearest common header itself, not an arbitrary outer containing header. -/
theorem nearestCommonHeader_deleted_back_eq_target (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (edge : I.edge source target = true) (back : staticBack I source target = true)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head) : head = target := by
  have guard := (staticBack_iff I source target).mp back
  have natural : NaturalMembers I target source :=
    ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl I.jungle target, edge⟩⟩
  have common := transitive_members_reach (natural_members_captured I registered unique success natural)
  have above := nearestCommonHeader_nearest I.jungle state.headers strict source target head found common Reach.refl
  have below := (nearestCommonHeader_found I.jungle state.headers strict source target head found).2
  exact header_reach_antisymm I.jungle state.headers (fun p v link => strict v p link) below above

/-- The canonical non-reducible type is determined only by the self edge. -/
theorem collapse_nonreducible_seedless_type (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (head : V)
    (notReducible : state.types head ≠ .reducible) :
    state.types head = if I.edge head head then .self else .nonheader := by
  have empty : state.bodies head = [] := by
    by_cases empty : state.bodies head = []
    · exact empty
    · exact False.elim (notReducible ((collapse_type_invariant I registered unique success).reducibleExact head |>.mpr empty))
  rw [collapse_types_exact I registered unique success head, empty]
  rfl

/-- Current reducible types cannot be newly created by fixed-jungle deletion. -/
theorem fixedDeletion_reducible_type_old (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {old oracle : CollapseState V} (oldRun : collapse I = some old) (source target : V)
    (notTree : ¬ I.jungle.realTreeEdge source target)
    (oracleRun : collapse (withBackEdge I source target false) = some oracle) (head : V)
    (reducible : oracle.types head = .reducible) : old.types head = .reducible := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  obtain ⟨vertex, edge, back⟩ := (collapse_reducible_type_iff_back current currentValid registered unique oracleRun head).mp reducible
  exact (collapse_reducible_type_iff_back I valid registered unique oldRun head).mpr
    ⟨vertex, withEdge_remove_mono I source target vertex head edge, back⟩

/-- ALL other complete static types remain unchanged. The deleted edge's
back classification can affect only the computed NCA, even with nested groups. -/
theorem fixedDeletion_nonhead_oracle_type (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {old oracle : CollapseState V} (oldRun : collapse I = some old)
    (strict : StrictHeaders I.jungle old.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle old.headers strict source target = some head)
    (different : source ≠ target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (oracleRun : collapse (withBackEdge I source target false) = some oracle)
    (other : V) (notHead : other ≠ head) : old.types other = oracle.types other := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  by_cases reducible : old.types other = .reducible
  · obtain ⟨vertex, edge, back⟩ := (collapse_reducible_type_iff_back I valid registered unique oldRun other).mp reducible
    have notDeleted : ¬ (vertex = source ∧ other = target) := by
      rintro ⟨atSource, atTarget⟩
      have lostEdge : I.edge source target = true := by rw [← atSource, ← atTarget]; exact edge
      have lostBack : staticBack I source target = true := by rw [← atSource, ← atTarget]; exact back
      have same := nearestCommonHeader_deleted_back_eq_target I registered unique oldRun strict source target head lostEdge lostBack found
      exact notHead (atTarget.trans same.symm)
    have currentEdge : current.edge vertex other = true := by
      change (if vertex = source ∧ other = target then false else I.edge vertex other) = true
      rw [if_neg notDeleted]
      exact edge
    have now := (collapse_reducible_type_iff_back current currentValid registered unique oracleRun other).mpr ⟨vertex, currentEdge, back⟩
    exact reducible.trans now.symm
  · have now : oracle.types other ≠ .reducible := fun created => reducible
      (fixedDeletion_reducible_type_old I valid registered unique oldRun source target notTree oracleRun other created)
    have diagonal := single_deletion_diagonal I current source target different (by intro a b; rfl) other
    rw [collapse_nonreducible_seedless_type I registered unique oldRun other reducible,
      collapse_nonreducible_seedless_type current registered unique oracleRun other now, diagonal]

/-- The ACTUAL frozen initial scan's emptiness is exactly the canonical
current head's loss of REDUCIBLE status. No desired current groups are assumed. -/
theorem fixedDeletion_initial_scan_empty_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {old oracle : CollapseState V} (oldRun : collapse I = some old)
    (strict : StrictHeaders I.jungle old.headers) (source target head : V)
    (notTree : ¬ I.jungle.realTreeEdge source target)
    (oracleRun : collapse (withBackEdge I source target false) = some oracle) :
    deletionSweepSeeds (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle old.headers strict v head) head head old.headers [] = [] ↔
      oracle.types head ≠ .reducible := by
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle old.headers strict v head
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have proper := (collapse_stage_invariant I registered unique oldRun).links
  have boundary := fixedDeletion_entries_back I valid registered unique oldRun source target
  have scan := deletionInitialSweepSeeds_empty_iff current currentValid registered query head old.headers proper strict boundary.1 boundary.2 (fun _ => rfl)
  constructor
  · intro empty reducible
    obtain ⟨vertex, edge, back⟩ := (collapse_reducible_type_iff_back current currentValid registered unique oracleRun head).mp reducible
    have guard := (staticBack_iff current vertex head).mp back
    exact scan.mp empty vertex ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle head, edge⟩⟩
  · intro notReducible
    exact scan.mpr (fun vertex natural => notReducible
      ((collapse_reducible_type_iff_back current currentValid registered unique oracleRun head).mpr (natural_member_has_back current natural)))

/-- Apply the paper's initial demotion to the already computed real scan.
This permits the maintained caller to share exactly the scan used by ascent. -/
@[expose] def applyDeletionDissolutionFromScan (I : CollapseInputs V) (head : V) (state : MaintainedState V) (scan : List V) : MaintainedState V :=
  if scan = [] ∧ state.types head = .reducible then demoteHeader state head (I.edge head head) else state

/-- The source's single initial demotion and explicit counter updates.
The initial scan is computed from real edges and the supplied frozen helper. -/
@[expose] def applyDeletionDissolution (I : CollapseInputs V) (query : V → V) (head : V) (state : MaintainedState V) : MaintainedState V :=
  applyDeletionDissolutionFromScan I head state (deletionSweepSeeds I query head head state.headers [])

theorem applyDeletionDissolution_headers (I : CollapseInputs V) (query : V → V) (head : V) (state : MaintainedState V) :
    (applyDeletionDissolution I query head state).headers = state.headers := by
  unfold applyDeletionDissolution applyDeletionDissolutionFromScan
  split <;> rfl

theorem applyDeletionDissolution_other_type (I : CollapseInputs V) (query : V → V) (head : V) (state : MaintainedState V)
    (other : V) (different : other ≠ head) : (applyDeletionDissolution I query head state).types other = state.types other := by
  unfold applyDeletionDissolution applyDeletionDissolutionFromScan
  split
  · exact demoteHeader_type_frame state head other _ different
  · rfl

theorem applyDeletionDissolution_counts_exact (I : CollapseInputs V) (unique : I.vertices.Nodup)
    (query : V → V) (head : V) (state : MaintainedState V) (counts : CountsExact I.vertices state)
    (registered : head ∈ I.vertices) : CountsExact I.vertices (applyDeletionDissolution I query head state) := by
  unfold applyDeletionDissolution applyDeletionDissolutionFromScan
  split
  · rename_i demoted
    exact demoteHeader_counts_exact I.vertices unique state counts head registered _ demoted.2
  · exact counts

/-- A real initial dissolution has a positive old reducible count and
exactly the paper's arithmetic, including the retained-self increment. -/
theorem applyDeletionDissolution_demote_counts (I : CollapseInputs V) (query : V → V) (head : V) (state : MaintainedState V)
    (counts : CountsExact I.vertices state) (registered : head ∈ I.vertices)
    (empty : deletionSweepSeeds I query head head state.headers [] = []) (wasReducible : state.types head = .reducible) :
    0 < state.counts.reducibleCount ∧
      (applyDeletionDissolution I query head state).counts =
        ⟨state.counts.selfCount + (if I.edge head head then 1 else 0), state.counts.reducibleCount - 1⟩ := by
  exact ⟨reducible_count_positive I.vertices state counts head registered wasReducible,
    by rw [applyDeletionDissolution, applyDeletionDissolutionFromScan, if_pos ⟨empty, wasReducible⟩]; rfl⟩

/-- All source initial types after literal dissolution equal current collapse.
The proof computes the scan and derives its test; correctness is not an input. -/
theorem applyDeletionDissolution_fixed_oracle_types (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {old oracle : CollapseState V} (oldRun : collapse I = some old)
    (strict : StrictHeaders I.jungle old.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle old.headers strict source target = some head)
    (different : source ≠ target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (oracleRun : collapse (withBackEdge I source target false) = some oracle)
    (state : MaintainedState V) (headers : state.headers = old.headers) (types : state.types = old.types) :
    (applyDeletionDissolution (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle old.headers strict v head) head state).types = oracle.types := by
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle old.headers strict v head
  have scan := fixedDeletion_initial_scan_empty_iff I valid registered unique oldRun strict source target head notTree oracleRun
  funext other
  by_cases same : other = head
  · subst other
    by_cases empty : deletionSweepSeeds current query head head state.headers [] = []
    · have newNotReducible : oracle.types head ≠ .reducible := scan.mp (by simpa only [headers] using empty)
      have newType := collapse_nonreducible_seedless_type current registered unique oracleRun head newNotReducible
      by_cases oldReducible : state.types head = .reducible
      · rw [applyDeletionDissolution, applyDeletionDissolutionFromScan, if_pos ⟨empty, oldReducible⟩]
        change (setType state.types head (if current.edge head head then .self else .nonheader)) head = oracle.types head
        rw [setType_at, newType]
      · rw [applyDeletionDissolution, applyDeletionDissolutionFromScan, if_neg (fun test => oldReducible test.2)]
        have oldNotReducible : old.types head ≠ .reducible := by simpa only [types] using oldReducible
        have diagonal := single_deletion_diagonal I current source target different (by intro a b; rfl) head
        rw [types, collapse_nonreducible_seedless_type I registered unique oldRun head oldNotReducible, newType, diagonal]
    · have newReducible : oracle.types head = .reducible := by
        by_cases reducible : oracle.types head = .reducible
        · exact reducible
        · exact False.elim (empty (by simpa only [headers] using scan.mpr reducible))
      have oldReducible : state.types head = .reducible := (congrFun types head).trans
        (fixedDeletion_reducible_type_old I valid registered unique oldRun source target notTree oracleRun head newReducible)
      rw [applyDeletionDissolution, applyDeletionDissolutionFromScan, if_neg (fun test => empty test.1)]
      exact oldReducible.trans newReducible.symm
  · rw [applyDeletionDissolution_other_type current query head state other same, types]
    exact fixedDeletion_nonhead_oracle_type I valid registered unique oldRun strict source target head found different notTree oracleRun other same

end LNF.Reducible
