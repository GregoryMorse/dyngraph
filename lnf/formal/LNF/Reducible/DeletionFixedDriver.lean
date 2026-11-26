module

public import LNF.Reducible.DeletionSameHeadRelease

public section

/-! Total fixed-jungle non-forward non-tree deletion caller. The actual
optional selector, successful/failed first shortcut, shared initial scan,
ascent and literal release are all executed. Old maintained invariants and
primitive edge geometry derive every guard, current acceptance and R1--R3.
Tree repair, snapshot/backend refinement and paper cost charges remain. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Continuation when the first outer condition stops at h, before any pop.
The release still executes its literal predecessor loop. -/
@[expose] def executeSourceDeletionMaintainedFirstShortcut (I : CollapseInputs V) (valid : ValidInput I)
    (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) : MaintainedState V :=
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let demoted := applyDeletionDissolutionFromScan I head state initial.queue
  let release := executeDeletionReleaseSameHead I valid state.headers strict (fun v p link => (proper v p link).1) head []
    ⟨state.headers, remaining⟩ rfl ⟨proper, guarded, by intro key present; exact List.not_mem_nil⟩
  { demoted with headers := release.headers }

theorem executeSourceDeletionMaintainedFirstShortcut_eq (I : CollapseInputs V) (valid : ValidInput I)
    (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) (nonempty : remaining ≠ [])
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep I
      (fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head)
      head head state.headers [] remaining)) :
    executeSourceDeletionMaintainedFirstShortcut I valid head state remaining proper guarded = state := by
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  have shape : DeletionReleaseShape I.jungle head [] (⟨state.headers, remaining⟩ : DeletionReleaseState V) :=
    ⟨proper, guarded, by intro key present; exact List.not_mem_nil⟩
  obtain ⟨trace, run, empty, bound⟩ := executeDeletionReleaseSameHead_run I valid state.headers strict
    (fun v p link => (proper v p link).1) head [] ⟨state.headers, remaining⟩ rfl shape
  have retained := deletionReleaseRun_same_head_headers shape run
  have seedNonempty : initial.queue ≠ [] := by
    intro noSeeds
    cases pending : remaining with
    | nil => exact nonempty pending
    | cons key rest =>
        have present : key ∈ initial.remaining := by change key ∈ remaining; rw [pending]; exact List.mem_cons_self
        obtain ⟨seed, queued, _⟩ := stop key present
        rw [noSeeds] at queued
        exact List.not_mem_nil queued
  have demoted : applyDeletionDissolutionFromScan I head state initial.queue = state := by
    rw [applyDeletionDissolutionFromScan, if_neg (fun test => seedNonempty test.1)]
  change { (applyDeletionDissolutionFromScan I head state initial.queue) with headers :=
    (executeDeletionReleaseSameHead I valid state.headers strict (fun v p link => (proper v p link).1) head []
      ⟨state.headers, remaining⟩ rfl shape).headers } = state
  rw [demoted, retained]

theorem executeSourceDeletionMaintainedFirstShortcut_selected_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let currentValid := withEdge_remove_non_tree_valid I valid source target notTree
    let proper := maintainedDeletion_proper I registered unique state invariant.1
    let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionMaintainedFirstShortcut current currentValid head state remaining proper guarded
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  have proper := maintainedDeletion_proper I registered unique state invariant.1
  have guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
    edge crossGeometry outside head remaining selected
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle state.headers strict (fun v p link => (proper v p link).1)
    source target backCross outside head remaining selected
  have nonempty : remaining ≠ [] := by intro empty; rw [empty] at pending; cases pending
  rw [executeSourceDeletionMaintainedFirstShortcut_eq (withBackEdge I source target false)
    (withEdge_remove_non_tree_valid I valid source target notTree) head state remaining proper guarded nonempty stop]
  exact maintainedDeletion_selected_first_shortcut_invariant I valid registered unique state invariant strict source target backCross
    edge crossGeometry outside notTree head remaining selected stop

/-- One literal initial scan feeds dissolution and the actual ascent. The
computed destination selects the two proved release implementations; the
first shortcut is evaluated inside ascent, with no repeated initial probe. -/
@[expose] def executeSourceDeletionMaintainedFixedNormal (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) : MaintainedState V :=
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  let demoted := applyDeletionDissolutionFromScan I head state initial.queue
  let ascent := executeDeletionAscent I registered query head head initial shape
  let releaseShape := executeDeletionAscent_release_shape I registered query head head initial shape
  let release := if same : ascent.destination = some head then
      have retained : ascent.state = initial := by
        obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
        exact deletionAscentRun_same_head_state shape run same
      have frame : (deletionReleaseStateOfSweep ascent.state).headers = state.headers := by rw [retained]; rfl
      executeDeletionReleaseSameHead I valid state.headers strict (fun v p link => (proper v p link).1) head ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) frame releaseShape
    else executeDeletionRelease I registered query head ascent.destination ascent.state.body
      (executeDeletionAscent_release_destination I registered query head head initial shape) same
      (deletionReleaseStateOfSweep ascent.state) releaseShape
  { demoted with headers := release.headers }

theorem executeSourceDeletionMaintainedFixedNormal_same (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (same : let query := fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head
      let initial := initializeDeletionSweep I query head head state.headers [] remaining
      (executeDeletionAscent I registered query head head initial
        (initializeDeletionAscent_shape I query head state.headers remaining proper guarded)).destination = some head) :
    executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded =
      executeSourceDeletionMaintainedFirstShortcut I valid head state remaining proper guarded := by
  dsimp only at same
  unfold executeSourceDeletionMaintainedFixedNormal
  dsimp only
  rw [dif_pos same]
  unfold executeSourceDeletionMaintainedFirstShortcut
  dsimp only
  simp only [executeDeletionReleaseSameHead_headers]

theorem executeSourceDeletionMaintainedFixedNormal_different (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I
      (fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head)
      head head state.headers [] remaining)) :
    executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded =
      executeSourceDeletionMaintainedNormal I registered head state remaining proper guarded notStop := by
  let query := fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  have different := fun same => notStop ((deletionAscentRun_same_head_iff shape run).mp same)
  unfold executeSourceDeletionMaintainedFixedNormal executeSourceDeletionMaintainedNormal executeDeletionAscentRelease
  dsimp only
  rw [dif_neg different]

theorem executeSourceDeletionMaintainedFixedNormal_selected_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining)) :
    let current := withBackEdge I source target false
    let currentValid := withEdge_remove_non_tree_valid I valid source target notTree
    let proper := maintainedDeletion_proper I registered unique state invariant.1
    let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionMaintainedFixedNormal current currentValid registered head state remaining proper guarded
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  let current := withBackEdge I source target false
  let currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  let proper := maintainedDeletion_proper I registered unique state invariant.1
  let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
    edge crossGeometry outside head remaining selected
  let query := fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  let ascent := executeDeletionAscent current registered query head head initial shape
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run current registered query head head initial shape
  by_cases same : ascent.destination = some head
  · have stop : DeletionSweepShortcut I.jungle initial := (deletionAscentRun_same_head_iff shape run).mp same
    have equivalent := executeSourceDeletionMaintainedFixedNormal_same current currentValid registered head state remaining proper guarded same
    rw [equivalent]
    exact executeSourceDeletionMaintainedFirstShortcut_selected_correct I valid registered unique state invariant strict source target backCross
      edge crossGeometry outside notTree head remaining selected stop
  · have notStop : ¬ DeletionSweepShortcut I.jungle initial := fun stop => same ((deletionAscentRun_same_head_iff shape run).mpr stop)
    have equivalent := executeSourceDeletionMaintainedFixedNormal_different current currentValid registered head state remaining proper guarded notStop
    rw [equivalent]
    have correct := executeSourceDeletionMaintainedNormal_selected_invariant I valid registered unique state invariant strict source target backCross
      edge crossGeometry outside notTree head remaining selected notStop
    exact ⟨correct, forest_exact_dominance_nested current registered unique _ correct.1,
      maintained_types_counts_exact current registered unique _ correct⟩

/-- The actual optional header selector supplies the list and guards. NONE
returns unchanged arrays; SOME executes both first-shortcut possibilities. -/
@[expose] def executeSourceDeletionMaintainedFixed (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target) : MaintainedState V :=
  let current := withBackEdge I source target false
  let currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  let proper := maintainedDeletion_proper I registered unique state invariant.1
  match selected : chooseDeletionHeader I.jungle state.headers strict source target backCross with
  | none => state
  | some (head, remaining) => executeSourceDeletionMaintainedFixedNormal current currentValid registered head state remaining proper
      (maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
        edge crossGeometry outside head remaining selected)

theorem executeSourceDeletionMaintainedFixed_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target) :
    let final := executeSourceDeletionMaintainedFixed I valid registered unique state invariant strict source target backCross
      edge crossGeometry outside notTree
    MaintainedInvariant (withBackEdge I source target false) final ∧ DominanceNested (withBackEdge I source target false) final ∧
      ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧ final.headers = oracle.headers ∧
        TypesCountsExact (withBackEdge I source target false) final oracle.bodies := by
  dsimp only
  unfold executeSourceDeletionMaintainedFixed
  dsimp only
  split
  · rename_i selected
    obtain ⟨old, oldRun, headers, types⟩ := invariant.1
    have oldStrict : StrictHeaders I.jungle old.headers := by rw [← headers]; exact strict
    have oldSelected : chooseDeletionHeader I.jungle old.headers oldStrict source target backCross = none := by
      simpa only [headers] using selected
    have heads := chooseDeletionHeader_head_common I valid registered unique oldRun oldStrict source target backCross edge crossGeometry
    have oldNone : nearestCommonHeader I.jungle old.headers oldStrict source target = none := by rw [oldSelected] at heads; exact heads.symm
    have none : nearestCommonHeader I.jungle state.headers (maintained_strict_headers I registered unique state invariant.1) source target = none := by
      simpa only [headers] using oldNone
    have correct := common_header_none_remove_maintained_invariant I valid registered unique state invariant source target none notTree
    exact ⟨correct, forest_exact_dominance_nested (withBackEdge I source target false) registered unique _ correct.1,
      maintained_types_counts_exact (withBackEdge I source target false) registered unique _ correct⟩
  · rename_i selected
    exact executeSourceDeletionMaintainedFixedNormal_selected_correct I valid registered unique state invariant strict source target backCross
      edge crossGeometry outside notTree _ _ selected

end LNF.Reducible
