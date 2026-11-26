module

public import LNF.Reducible.DeletionNormalState
import LNF.Reducible.Deletion
import LNF.Reducible.DeletionSweepGroups

public section

/-! Sufficiency of the successful FIRST shortcut for the entire old forest,
not merely its pending representative. A proof-only completed first sweep
certifies that no old h-child is stale; the algorithm need not execute that
sweep. All old links, enclosing families, types and maintained counters are
therefore current-exact. Same-head release execution and cost remain distinct. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionFirstShortcut_direct_children_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
      [findLoopHead I.jungle state.headers strict source head])) :
    ∀ key, state.headers key = some head → NaturalMembers (withBackEdge I source target false) head key := by
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] [query source]
  have proper := (collapse_stage_invariant I registered unique success).links
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  obtain ⟨entries, backs⟩ := fixedDeletion_entries_back I valid registered unique success source target
  have sourceHeaded : state.headers (query source) = some head :=
    nearestCommonHeader_guard_of_outside I.jungle state.headers strict (fun v p link => (proper v p link).1) source target head outside found
  have guarded : ∀ key, key ∈ [query source] → state.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact sourceHeaded
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers [query source] proper guarded
  have seedNatural : ∀ key, key ∈ initial.queue → NaturalMembers current head key :=
    deletionSweepSeeds_natural current currentValid state.headers strict proper query head head []
      (ancestor_refl I.jungle head) (fun _ => rfl)
  have pendingNatural : NaturalMembers current head (query source) :=
    deletionSweepShortcut_natural current currentValid head head initial shape.sweep (ancestor_refl I.jungle head)
      (fun key present => Or.inl (guarded key present)) seedNatural stop (query source) (by simp [initial, initializeDeletionSweep])
  obtain ⟨n, run, empty⟩ := executeDeletionSweep_run current registered query head head
    (ancestor_refl I.jungle head) initial shape.sweep
  have pendingExact := deletionInitialSweepRun_remaining_exact current currentValid registered query head state.headers proper strict
    entries backs (fun _ => rfl) [query source] guarded run empty
  have noPending : ∀ key, key ∉ (executeDeletionSweep current registered query head head
      (ancestor_refl I.jungle head) initial shape.sweep).remaining := by
    intro key present
    have remaining := (pendingExact key).mp present
    have same := List.mem_singleton.mp remaining.1
    subst key
    exact remaining.2 pendingNatural
  have noReleased : ∀ key, ¬ DeletionReleaseClosure current query head
      (executeDeletionSweep current registered query head head (ancestor_refl I.jungle head) initial shape.sweep).body
      (deletionReleaseStateOfSweep (executeDeletionSweep current registered query head head (ancestor_refl I.jungle head) initial shape.sweep)) key := by
    intro key member
    apply closure_least (P := fun _ => False) (member := member)
    · intro seed pending
      exact noPending seed pending
    · intro candidate target expansion previous
      exact previous
  intro key headed
  by_cases natural : NaturalMembers current head key
  · exact natural
  · exact False.elim (noReleased key ((common_header_first_release_closure_exact I valid registered unique success strict
      source target head found outside notTree run empty key).mpr ⟨headed, natural⟩))

/-- The successful first shortcut preserves ALL old current-natural
families, including strict enclosing headers and every old h-member. -/
theorem deletionFirstShortcut_all_families_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
      [findLoopHead I.jungle state.headers strict source head])) :
    ∀ outer vertex, TransitiveMembers state.headers outer vertex ↔ NaturalMembers (withBackEdge I source target false) outer vertex := by
  let current := withBackEdge I source target false
  have commonChildren := deletionFirstShortcut_direct_children_natural I valid registered unique success strict source target head found outside notTree stop
  have links : ∀ vertex parent, state.headers vertex = some parent → NaturalMembers current parent vertex := by
    intro vertex parent link
    by_cases same : parent = head
    · subst parent
      exact commonChildren vertex link
    · exact common_header_nonhead_link_natural I valid registered unique success strict source target head found outside notTree link same
  obtain ⟨entries, backs⟩ := fixedDeletion_entries_back I valid registered unique success source target
  intro outer vertex
  refine ⟨?_, entries_natural_members_lower current state.headers entries backs⟩
  intro member
  induction member with
  | direct link => exact links _ _ link
  | @inner middle vertex prior last ih => exact natural_members_nested current ih (links vertex middle last)

/-- Current static collapse is accepted internally and has the unchanged
old headers/types and every unchanged body family after this shortcut. -/
theorem deletionFirstShortcut_oracle_fields (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
      [findLoopHead I.jungle state.headers strict source head])) :
    ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧ state.headers = oracle.headers ∧
      state.types = oracle.types ∧ ∀ outer vertex, vertex ∈ state.bodies outer ↔ vertex ∈ oracle.bodies outer := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨state, success⟩
  have currentHU := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr currentHU
  have families := deletionFirstShortcut_all_families_exact I valid registered unique success strict source target head found outside notTree stop
  have different : source ≠ target := by intro same; subst target; exact outside (ancestor_refl I.jungle source)
  refine ⟨oracle, oracleRun, ?_⟩
  exact collapse_path_frame I current valid currentValid registered unique registered unique success oracleRun
    (fun outer vertex => (collapse_members_iff_natural I valid registered unique success outer vertex).symm.trans (families outer vertex))
    (fun vertex => (withBackEdge_diagonal I source target false different vertex).symm)

/-- Full semantic maintained-state R1--R3 of the unchanged arrays after an
actual selected successful first shortcut. Same-head release termination
and its concrete cost are not asserted by this state sufficiency theorem. -/
theorem maintainedDeletion_selected_first_shortcut_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (stop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    MaintainedInvariant (withBackEdge I source target false) state ∧ DominanceNested (withBackEdge I source target false) state ∧
      ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧ state.headers = oracle.headers ∧
        TypesCountsExact (withBackEdge I source target false) state oracle.bodies := by
  obtain ⟨old, oldRun, headers, types⟩ := invariant.1
  have oldStrict : StrictHeaders I.jungle old.headers := by rw [← headers]; exact strict
  have oldSelected : chooseDeletionHeader I.jungle old.headers oldStrict source target backCross = some (head, remaining) := by
    simpa only [headers] using selected
  have heads := chooseDeletionHeader_head_common I valid registered unique oldRun oldStrict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle old.headers oldStrict source target = some head := by rw [oldSelected] at heads; exact heads.symm
  have proper := (collapse_stage_invariant I registered unique oldRun).links
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle old.headers oldStrict
    (fun v p link => (proper v p link).1) source target backCross outside head remaining oldSelected
  have oldStop : DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle old.headers oldStrict v head) head head old.headers []
      [findLoopHead I.jungle old.headers oldStrict source head]) := by
    simpa only [headers, ← pending] using stop
  obtain ⟨oracle, oracleRun, sameHeaders, sameTypes, sameBodies⟩ :=
    deletionFirstShortcut_oracle_fields I valid registered unique oldRun oldStrict source target head found outside notTree oldStop
  have correct : MaintainedInvariant (withBackEdge I source target false) state :=
    ⟨⟨oracle, oracleRun, headers.trans sameHeaders, types.trans sameTypes⟩, invariant.2⟩
  exact ⟨correct, forest_exact_dominance_nested (withBackEdge I source target false) registered unique state correct.1,
    maintained_types_counts_exact (withBackEdge I source target false) registered unique state correct⟩

end LNF.Reducible
